package scala.scalanative
package build

import java.nio.file.{Files, Path, Paths}

import scala.scalanative.build.IO.RichPath
import scala.scalanative.codegen.CompressedReferences

/** Helix, precise-stack, and statepoint compile/link flags and cache keys. */
private[scalanative] object HelixLLVMConfig {

  val stackFrameBundledRelDir: Path =
    Paths.get("gc", "shared", "stackslice")

  val stackFrameSources: Seq[String] = Seq(
    "ReferenceMap.c",
    "StackFrameSlice.c",
    "StackMapAdapter.c",
    "CfiCsrExtractor.c",
    "StackSliceDelimccOneshot.c",
    "StackSliceDelimccMultishot.c"
  )

  private def isTruthyEnv(value: String): Boolean = {
    val trimmed = value.trim
    trimmed == "1" || trimmed.equalsIgnoreCase("true")
  }

  /** Whether link-time NewPM pass plugin loading via lld is supported. */
  def usesLldLinker(config: Config): Boolean =
    config.linkingOptions.reverseIterator
      .find(_.startsWith("-fuse-ld="))
      .map(_.stripPrefix("-fuse-ld="))
      .exists { v =>
        !v.endsWith("/") && {
          val base = v.split('/').lastOption.getOrElse(v)
          base == "lld" ||
          base.startsWith("lld-") ||
          base == "ld.lld" ||
          base.startsWith("ld.lld-")
        }
      }

  def isLtoLinkPluginSupported(config: Config): Boolean =
    config.targetsLinux && usesLldLinker(config)

  /** Whether the statepoint plugin can describe the frames of the target to
   *  the runtime.
   *
   *  LLVM lowers statepoints only for a few 64-bit targets. For 32-bit targets
   *  the plugin keeps the references in stack slots and writes the tables of
   *  the slots itself, into ELF objects.
   */
  private def hasPreciseStackMaps(config: Config): Boolean = {
    import TargetTriple.Arch
    config.targetsX86_64 || config.targetsAarch64 || {
      config.targetsLinux &&
        (config.compilerConfig.configuredOrDetectedTriple.arch match {
          case Arch.x86 | Arch.arm | Arch.thumb | Arch.riscv32 => true
          case _                                               => false
        })
    }
  }

  def isHelixPostOptStatepointEnabled(
      config: Config,
      env: String => Option[String]
  ): Boolean = {
    val enabled =
      config.gc == GC.helix && env("GC_HELIX_POST_OPT_SP").exists(isTruthyEnv)
    if (!enabled) false
    else {
      if (!hasPreciseStackMaps(config)) {
        throw new BuildException(
          "GC_HELIX_POST_OPT_SP=1 is only supported on x86_64 and AArch64, " +
            "and on 32-bit x86, ARM and RISC-V with Linux. Leave it unset on " +
            "other targets: Helix then scans stacks conservatively."
        )
      }
      // The landing pads of C++ exceptions have no place for the references
      // that live across a throw.
      if (config.usingCppExceptions && !config.targetsWindows) {
        throw new BuildException(
          "GC_HELIX_POST_OPT_SP=1 does not support C++ exceptions " +
            "(-fcxx-exceptions). Leave it unset with them: Helix then scans " +
            "stacks conservatively."
        )
      }
      // The same holds for their funclets on Windows, and the runtime reads
      // the stack maps only on x86_64 there.
      if (config.targetsWindows &&
          (config.usingCppExceptions || !config.targetsX86_64)) {
        throw new BuildException(
          "GC_HELIX_POST_OPT_SP=1 on Windows is only supported on x86_64 MSVC " +
            "targets without C++ exceptions (-fcxx-exceptions). Leave it " +
            "unset otherwise: Helix then scans stacks conservatively."
        )
      }
      val lto = config.compilerConfig.lto
      if (lto != LTO.None && !isLtoLinkPluginSupported(config)) {
        throw new BuildException(
          s"GC_HELIX_POST_OPT_SP=1 with LTO=$lto requires Linux with lld " +
            "(-fuse-ld=lld) for link-time pass plugin loading " +
            "(-Wl,--load-pass-plugin=<path>). " +
            "Use LTO.none or configure -fuse-ld=lld on Linux."
        )
      }
      // Under LTO the plugin runs in the link. An archive is not linked here,
      // and at this level the linker runs no plugin on ThinLTO modules.
      if (lto != LTO.None &&
          (buildsArchive(config) || linksWithoutOptimizing(config))) {
        throw new BuildException(
          s"GC_HELIX_POST_OPT_SP=1 with LTO=$lto needs a link that optimizes: " +
            "it supports neither BuildTarget.libraryStatic nor linking " +
            "options that turn optimization off, such as -O0 or " +
            "-Wl,--lto-O0. Use LTO.none for those."
        )
      }
      // The key of the linker's cache knows neither the plugin nor its tuning.
      if (lto != LTO.None &&
          config.linkingOptions.exists(o =>
            o.contains("thinlto-cache-dir") || o.contains("plugin-opt=cache-dir")
          )) {
        throw new BuildException(
          s"GC_HELIX_POST_OPT_SP=1 with LTO=$lto does not support a ThinLTO " +
            "cache: it could bring back code of another version of the " +
            "statepoint plugin. Remove the cache from the linking options."
        )
      }
      true
    }
  }

  private def buildsArchive(config: Config): Boolean =
    config.compilerConfig.buildTarget == BuildTarget.LibraryStatic

  /** Every spelling that makes lld take level 0 for LTO. The -O0 of the linker
   *  itself, as in -Wl,-O0, is another setting.
   */
  private def linksWithoutOptimizing(config: Config): Boolean =
    config.linkingOptions.exists { option =>
      option == "-O0" ||
      Seq("lto-O0", "plugin-opt=O0", "plugin-opt,O0").exists(option.contains(_))
    }

  def isHelixPostOptStatepointEnabled(implicit config: Config): Boolean =
    isHelixPostOptStatepointEnabled(config, sys.env.get)

  def isHelixStackFrameEnabled(
      config: Config,
      env: String => Option[String]
  ): Boolean = {
    if (!env("GC_HELIX_STACKFRAME").exists(isTruthyEnv)) false
    else {
      if (config.gc != GC.helix) {
        throw new BuildException(
          s"GC_HELIX_STACKFRAME=1 requires GC.helix (got ${config.gc})"
        )
      }
      if (!isHelixPostOptStatepointEnabled(config, env)) {
        throw new BuildException(
          "GC_HELIX_STACKFRAME=1 requires Helix statepoints enabled " +
            "(GC_HELIX_POST_OPT_SP=1)"
        )
      }
      val supportedTarget =
        !config.targetsWindows &&
          !config.compilerConfig.is32BitPlatform &&
          (config.targetsX86_64 || config.targetsAarch64)
      if (!supportedTarget) {
        throw new BuildException(
          "GC_HELIX_STACKFRAME=1 is only supported on 64-bit Unix " +
            "x86_64/AArch64 targets"
        )
      }
      true
    }
  }

  def isHelixStackFrameEnabled(implicit config: Config): Boolean =
    isHelixStackFrameEnabled(config, sys.env.get)

  def stackFrameIncludeDirs(sfsDir: Path): Seq[Path] =
    Seq(sfsDir)

  def explicitStackFrameDir(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Option[Path] =
    env("SCALANATIVE_HELIX_STACKFRAME_DIR")
      .map(_.trim)
      .filter(_.nonEmpty)
      .map { explicit =>
        val p = Paths.get(explicit)
        val candidate =
          (if (p.isAbsolute) p else config.baseDir.resolve(p)).normalize()
        val missing = stackFrameSources.filterNot(rel =>
          Files.isRegularFile(candidate.resolve(rel))
        )
        if (missing.nonEmpty) {
          throw new BuildException(
            s"GC_HELIX_STACKFRAME=1 directory '$candidate' is missing " +
              "required source file(s): " +
              missing.mkString(", ") +
              ". Set SCALANATIVE_HELIX_STACKFRAME_DIR to a valid " +
              "stackslice directory."
          )
        }
        candidate
      }

  def stackFrameIncludeFlags(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] = {
    if (!isHelixStackFrameEnabled(config, env)) Nil
    else {
      explicitStackFrameDir(config, env).toSeq
        .flatMap(stackFrameIncludeDirs)
        .map(d => s"-I${d.abs}")
    }
  }

  def stackFrameCompileFlags(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] = {
    if (!isHelixStackFrameEnabled(config, env)) Nil
    else "-DSCALANATIVE_HELIX_STACKFRAME" +: stackFrameIncludeFlags(config, env)
  }

  private def pluginFileMetadata(
      pathOpt: Option[String]
  ): Option[(String, Long, Long)] =
    pathOpt.map { raw =>
      val p = Paths.get(raw)
      if (Files.isRegularFile(p))
        (raw, Files.size(p), Files.getLastModifiedTime(p).toMillis)
      else
        (raw, -1L, -1L)
    }

  /** Cache key capturing Helix statepoint, StackFrame, and plugin toggles. */
  def helixCompileCacheKey(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): (
      Boolean,
      Boolean,
      Option[String],
      Boolean,
      Option[(String, Long, Long)],
      Option[(String, Long, Long)],
      Seq[Option[String]]
  ) = {
    val postOpt = isHelixPostOptStatepointEnabled(config, env)
    val sf = isHelixStackFrameEnabled(config, env)
    val sfsDir =
      if (sf) explicitStackFrameDir(config, env).map(_.abs)
      else None
    val optimizer =
      config.gc == GC.helix && env("GC_HELIX_OPTIMIZER").exists(isTruthyEnv)
    val spPlugin =
      if (postOpt)
        pluginFileMetadata(
          if (HelixLlvmPlugin.usesProgram(config, env))
            HelixLlvmPlugin.programPath(env)
          else env("GC_HELIX_SP_PLUGIN").map(_.trim).filter(_.nonEmpty)
        )
      else None
    val optPlugin =
      if (config.gc == GC.helix)
        pluginFileMetadata(
          env("GC_HELIX_OPT_PLUGIN").map(_.trim).filter(_.nonEmpty)
        )
      else None
    // Switches that change generated code without changing any input file:
    // some are read by the code generator, the others by the statepoint
    // plugin while it compiles each module.
    val tuning =
      if (config.gc == GC.helix)
        // These also depend on how the program is linked.
        Some(isPositionDependent(config, env).toString) +:
          Some(usesImplicitNullChecks(config, env).toString) +:
          Some(usesZeroBasedRefs(config, env).toString) +:
          helixTuningEnvNames.map(env(_).map(_.trim))
      else Nil
    (postOpt, sf, sfsDir, optimizer, spPlugin, optPlugin, tuning)
  }

  private val helixTuningEnvNames = Seq(
    "GC_HELIX_INVARIANT_ARRAY_LENGTH",
    "GC_HELIX_LATE_COMPRESSED_REFS",
    "GC_HELIX_INLINE_POLLS",
    "GC_HELIX_INLINE_ALLOC",
    "GC_HELIX_PRUNE_ENTRY_POLLS",
    "GC_HELIX_REUSE_FROZEN_FIELDS",
    "GC_HELIX_LOOP_POLL_STRIDE",
    "GC_HELIX_LOOP_RAW_ADDRESSES",
    "GC_HELIX_IMPLICIT_NULL_CHECKS",
    "GC_HELIX_COMPACT_STACK_MAPS",
    "GC_HELIX_ZERO_BASED_REFS",
    "GC_HELIX_SP_PROGRAM",
    "HELIX_SP_LATE_CSE",
    "HELIX_SP_DECODE_FOLD",
    "HELIX_SP_FRESH_FOLD",
    "HELIX_SP_RANGE_CHECKS",
    "HELIX_SP_CHUNK_LATCH",
    "HELIX_SP_BARRIER_LOOPS",
    "HELIX_SP_SLOT_ROOTS"
  )

  /** Opt-in precise stack scanning toggle for Commix and Immix. */
  def isPreciseStackEnabled(
      config: Config,
      env: String => Option[String]
  ): Boolean = {
    if (!env("SCALANATIVE_PRECISE_STACK").exists(isTruthyEnv)) false
    else {
      if (config.gc != GC.commix && config.gc != GC.immix) {
        throw new BuildException(
          "SCALANATIVE_PRECISE_STACK=1 requires GC.commix or GC.immix " +
            s"(got ${config.gc})"
        )
      }
      val supportedTarget =
        !config.targetsWindows &&
          !config.compilerConfig.is32BitPlatform &&
          (config.targetsX86_64 || config.targetsAarch64)
      if (!supportedTarget) {
        throw new BuildException(
          "SCALANATIVE_PRECISE_STACK=1 is only supported on 64-bit Unix " +
            "x86_64/AArch64 targets"
        )
      }
      val lto = config.compilerConfig.lto
      if (lto != LTO.None && !isLtoLinkPluginSupported(config)) {
        throw new BuildException(
          s"SCALANATIVE_PRECISE_STACK=1 with LTO=$lto requires Linux with " +
            "lld (-fuse-ld=lld) for link-time pass plugin loading " +
            "(-Wl,--load-pass-plugin=<path>). " +
            "Use LTO.none or configure -fuse-ld=lld on Linux."
        )
      }
      true
    }
  }

  def isPreciseStackEnabled(implicit config: Config): Boolean =
    isPreciseStackEnabled(config, sys.env.get)

  def preciseStackCompileFlags(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] = {
    if (isPreciseStackEnabled(config, env)) Seq("-DSCALANATIVE_PRECISE_STACK")
    else Nil
  }

  /** GC-agnostic flag: load the post-opt LLVM statepoint pass plugin to emit
   *  real `.llvm_stackmaps` (for Helix post-opt statepoints or Commix/Immix
   *  `SCALANATIVE_PRECISE_STACK=1`). Helix-only barrier and compressed-ref
   *  flags remain strictly gated on `GC.helix`.
   */
  def isLlvmStatepointStackMapEnabled(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Boolean =
    isHelixPostOptStatepointEnabled(config, env) ||
      isPreciseStackEnabled(config, env)

  /** Cache key for SCALANATIVE_PRECISE_STACK toggle and plugin path. */
  def preciseStackCompileCacheKey(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): (Boolean, Option[String]) = {
    val enabled = isPreciseStackEnabled(config, env)
    val spPlugin =
      if (enabled) env("GC_HELIX_SP_PLUGIN").map(_.trim).filter(_.nonEmpty)
      else None
    (enabled, spPlugin)
  }

  /** LLVM option that stops the x86 backend from passing stack arguments with
   *  `push` instructions.
   */
  private[build] val noX86CallFrameOpt = "-no-x86-call-frame-opt"

  /** Whether Helix statepoint frames need reserved call frames.
   *
   *  A function whose calls push their stack arguments has no reserved call
   *  frame: the stack pointer at such a call site is lower than the fixed
   *  frame, and LLVM records the GC slots of that function relative to the
   *  frame pointer. The Helix stack walker locates a caller frame from the
   *  callee's stack pointer and stack size, so it resolves those slots at the
   *  wrong addresses. With reserved call frames every fixed-size frame records
   *  its slots relative to the stack pointer.
   */
  def needsReservedCallFrames(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Boolean =
    (config.targetsX86_64 ||
      config.compilerConfig.configuredOrDetectedTriple.arch ==
        TargetTriple.Arch.x86) &&
      isHelixPostOptStatepointEnabled(config, env)

  /** LLVM option that lets an access that faults on a null reference take the
   *  place of the null check before it.
   */
  private[build] val implicitNullChecksOpt = "-enable-implicit-null-checks"

  /** Whether the hardware does the null checks of accesses near address 0.
   *
   *  The statepoint plugin marks the checks, LLVM removes those that it can
   *  and lists the accesses in a section, and the signal handler of the runtime
   *  continues at the code that throws the exception. This needs
   *
   *    - a 64-bit target,
   *    - an application: a library leaves the signal handlers to its host, and
   *      the addresses in the section need a position dependent executable,
   *    - code generation outside of the linker, where the option is passed,
   *    - a link that removes no unused sections: the list refers to all code
   *      with such an access, thus the linker would keep that code,
   *    - no sanitizer, whose handlers would take the fault for a bug.
   *
   *  `GC_HELIX_IMPLICIT_NULL_CHECKS=0` keeps every check in the code. The
   *  default is on for Linux; `1` turns it on for macOS as well.
   */
  def usesImplicitNullChecks(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Boolean = {
    val setting = env("GC_HELIX_IMPLICIT_NULL_CHECKS").map(_.trim)
    val wanted =
      if (setting.exists(isTruthyEnv)) config.targetsLinux || config.targetsMac
      else setting.forall(_.isEmpty) && config.targetsLinux
    val compilerConfig = config.compilerConfig
    wanted &&
      !compilerConfig.is32BitPlatform &&
      isHelixPostOptStatepointEnabled(config, env) &&
      compilerConfig.buildTarget == BuildTarget.Application &&
      compilerConfig.lto == LTO.None &&
      !usesSanitizer(config) &&
      !config.linkingOptions.exists(losesFaultMaps)
  }

  /** Whether compressed references are zero-based: the address of an object,
   *  shifted, for static objects as well as for those in the heap.
   *
   *  Reading one is then a shift, with no base to load and add, no range to
   *  tell static objects by, and no test for null. The runtime reserves the
   *  heap at a low address for it, see `codegen.CompressedReferences`. That
   *  needs an executable whose own sections are below the heap, which is one
   *  that is linked with `-no-pie`, and an address space without a sanitizer's
   *  shadow memory in that place.
   *
   *  `GC_HELIX_ZERO_BASED_REFS=0` keeps the bases.
   */
  def usesZeroBasedRefs(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Boolean = {
    val compilerConfig = config.compilerConfig
    def heapIsInReach(shift: Int): Boolean =
      GarbageCollectorConfig.Settings
        .resolve(compilerConfig, env)
        .values
        .maxHeapSize
        .forall(_.bytes <= CompressedReferences.maxZeroBasedHeapBytes(shift))
    env("GC_HELIX_ZERO_BASED_REFS").map(_.trim).forall { v =>
      v.isEmpty || isTruthyEnv(v)
    } &&
      isPositionDependent(config, env) &&
      CompressedReferences.shiftFor(compilerConfig, env).exists(heapIsInReach)
  }

  /** Whether the program is linked with `-no-pie`, see `extraLinkFlags`, and
   *  neither the user nor a sanitizer needs it to run at any address.
   */
  private def isPositionDependent(
      config: Config,
      env: String => Option[String]
  ): Boolean =
    config.targetsLinux &&
      isHelixPostOptStatepointEnabled(config, env) &&
      config.compilerConfig.buildTarget == BuildTarget.Application &&
      !usesSanitizer(config) &&
      !config.linkingOptions.exists(isPieOption)

  /** Generates code for the address the program is linked at, as many builds
   *  of clang assume by default that it may be another one. 32-bit x86 then
   *  keeps a register for finding its own data in nearly every function.
   *  On 64-bit targets, data of shared libraries is still found through a
   *  table, since a library may protect it from being copied to the program.
   */
  def positionDependentCodeOptions(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] =
    if (isPositionDependent(config, env))
      Seq("-fno-pie", "-fno-direct-access-external-data")
    else Nil

  private def usesSanitizer(config: Config): Boolean =
    config.compilerConfig.sanitizer.nonEmpty ||
      (config.compileOptions ++ config.linkingOptions)
        .exists(_.startsWith("-fsanitize="))

  // LLVM lists the accesses with absolute addresses in a section that is not
  // writable, which older linkers leave unrelocated in a position independent
  // executable.
  private def losesFaultMaps(linkingOption: String): Boolean =
    linkingOption.contains("gc-sections") ||
      linkingOption.contains("dead_strip") || isPieOption(linkingOption)

  private def isPieOption(linkingOption: String): Boolean =
    linkingOption == "-pie" || linkingOption == "-static-pie" ||
      linkingOption.startsWith("-Wl,") &&
        linkingOption.split(',').exists { o =>
          o == "-pie" || o == "--pie" || o == "--pic-executable"
        }

  /** Pass-plugin and code generation flags for LLVM IR compilation when stack
   *  maps are enabled.
   */
  def irLangOptions(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] = {
    if (config.compilerConfig.lto != LTO.None) Nil
    else {
      val pluginFlags =
        if (HelixLlvmPlugin.usesProgram(config, env))
          Seq("-Xclang", "-disable-llvm-passes")
        else if (isLlvmStatepointStackMapEnabled(config, env))
          HelixLlvmPlugin.passPluginFlags(config, env)
        else Nil
      pluginFlags ++ statepointCodegenOptions(config, env)
    }
  }

  /** The options of LLVM's code generator that statepoints need. */
  def statepointCodegenOptions(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] = {
    val callFrameFlags =
      if (needsReservedCallFrames(config, env))
        Seq("-mllvm", noX86CallFrameOpt)
      else Nil
    val nullCheckFlags =
      if (usesImplicitNullChecks(config, env))
        Seq("-mllvm", implicitNullChecksOpt)
      else Nil
    callFrameFlags ++ nullCheckFlags
  }

  /** Preprocessor defines appended to C flags for Helix and precise stack. */
  def cLangOptions(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] = {
    val postOpt = isHelixPostOptStatepointEnabled(config, env)
    val sfDefine =
      if (isHelixStackFrameEnabled(config, env))
        Seq("-DSCALANATIVE_HELIX_STACKFRAME")
      else Nil
    val spFlags =
      if (postOpt)
        Seq(
          "-DSCALANATIVE_HELIX_STATEPOINT",
          "-DSCALANATIVE_HELIX_POST_OPT_SP"
        )
      else Nil
    val nullCheckDefine =
      if (usesImplicitNullChecks(config, env))
        Seq("-DSCALANATIVE_IMPLICIT_NULL_CHECKS")
      else Nil
    val zeroBaseDefine =
      if (usesZeroBasedRefs(config, env))
        Seq(s"-D${CompressedReferences.CZeroBaseDefine}")
      else Nil
    spFlags ++ sfDefine ++ nullCheckDefine ++ zeroBaseDefine ++
      preciseStackCompileFlags(config, env)
  }

  /** Extra platform link flags for `.llvm_stackmaps` and LTO pass plugins. */
  def extraLinkFlags(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] = {
    val postOpt = isHelixPostOptStatepointEnabled(config, env)
    val preciseStack = isPreciseStackEnabled(config, env)
    val stackMapEnabled = postOpt || preciseStack
    val noPieFlags =
      if (
        config.targetsLinux &&
        config.compilerConfig.buildTarget == BuildTarget.Application &&
        stackMapEnabled
      ) {
        // The stack maps of the Helix statepoint plugin refer to each other
        // by distances and keep what they describe, whatever the options. The
        // rest is about those in the format of LLVM, for the other targets and
        // collectors.
        // Note: `.llvm_stackmaps` is referenced by runtime stackmap lookup;
        // if user linkingOptions enable `--gc-sections`, ensure GNU/lld
        // keeps `.llvm_stackmaps` (macOS ld64 does not use `--gc-sections`).
        // Linking with `-no-pie` avoids DT_TEXTREL / ld.bfd -pie double-slide
        // bugs on `.llvm_stackmaps`.
        Seq("-no-pie")
      } else Nil
    // The stack maps of a library hold addresses that the loader fills in. GNU
    // ld allows that in a read-only section, lld only on request.
    val libraryFlags =
      if (config.targetsLinux && usesLldLinker(config) && stackMapEnabled &&
          config.compilerConfig.buildTarget == BuildTarget.LibraryDynamic)
        Seq("-Wl,-z,notext")
      else Nil
    val isLto = config.compilerConfig.lto != LTO.None
    val ltoPluginFlags =
      if (stackMapEnabled && isLto)
        HelixLlvmPlugin.ltoLinkPluginFlags(config, env)
      else Nil
    // Under LTO machine code is generated by the linker, so the option has to
    // reach lld instead of the per-module clang invocation.
    val ltoCodegenFlags =
      if (isLto && needsReservedCallFrames(config, env))
        Seq(s"-Wl,-mllvm,$noX86CallFrameOpt")
      else Nil
    noPieFlags ++ libraryFlags ++ ltoPluginFlags ++ ltoCodegenFlags
  }
}
