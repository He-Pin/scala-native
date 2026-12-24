package scala.scalanative
package build

import java.nio.file.{Files, Path, Paths}

import scala.scalanative.build.IO.RichPath

/** Helix, precise-stack, and statepoint compile/link flags and cache keys. */
private[build] object HelixLLVMConfig {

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

  def isHelixPostOptStatepointEnabled(
      config: Config,
      env: String => Option[String]
  ): Boolean = {
    val enabled =
      config.gc == GC.helix && env("GC_HELIX_POST_OPT_SP").exists(isTruthyEnv)
    if (!enabled) false
    else {
      if (config.compilerConfig.lto != LTO.None) {
        val lto = config.compilerConfig.lto
        throw new BuildException(
          s"GC_HELIX_POST_OPT_SP=1 is not compatible with LTO=$lto; " +
            "PreLink skips statepoint injection and link-time plugin " +
            "loading is not yet wired. " +
            "Set LTO.none to use GC_HELIX_POST_OPT_SP=1."
        )
      }
      true
    }
  }

  def isHelixPostOptStatepointEnabled(implicit config: Config): Boolean =
    isHelixPostOptStatepointEnabled(config, sys.env.get)

  def isHelixStatepointEnabled(
      config: Config,
      env: String => Option[String]
  ): Boolean =
    config.gc == GC.helix &&
      (isHelixPostOptStatepointEnabled(config, env) ||
        env("GC_HELIX_STATEPOINT").exists(isTruthyEnv))

  def isHelixStatepointEnabled(implicit config: Config): Boolean =
    isHelixStatepointEnabled(config, sys.env.get)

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
      if (!isHelixStatepointEnabled(config, env)) {
        throw new BuildException(
          "GC_HELIX_STACKFRAME=1 requires Helix statepoints enabled " +
            "(GC_HELIX_STATEPOINT=1 or GC_HELIX_POST_OPT_SP=1)"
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
      Boolean,
      Option[String],
      Boolean,
      Option[(String, Long, Long)],
      Option[(String, Long, Long)]
  ) = {
    val postOpt = isHelixPostOptStatepointEnabled(config, env)
    val sp = isHelixStatepointEnabled(config, env)
    val sf = isHelixStackFrameEnabled(config, env)
    val sfsDir =
      if (sf) explicitStackFrameDir(config, env).map(_.abs)
      else None
    val optimizer =
      config.gc == GC.helix && env("GC_HELIX_OPTIMIZER").exists(isTruthyEnv)
    val spPlugin =
      if (postOpt)
        pluginFileMetadata(
          env("GC_HELIX_SP_PLUGIN").map(_.trim).filter(_.nonEmpty)
        )
      else None
    val optPlugin =
      if (config.gc == GC.helix)
        pluginFileMetadata(
          env("GC_HELIX_OPT_PLUGIN").map(_.trim).filter(_.nonEmpty)
        )
      else None
    (postOpt, sp, sf, sfsDir, optimizer, spPlugin, optPlugin)
  }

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

  /** Pass-plugin flags for LLVM IR compilation when stack maps are enabled. */
  def irLangOptions(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] = {
    if (isLlvmStatepointStackMapEnabled(config, env))
      HelixLlvmPlugin.passPluginFlags(config, env)
    else Nil
  }

  /** Preprocessor defines appended to C flags for Helix and precise stack. */
  def cLangOptions(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] = {
    val postOpt = isHelixPostOptStatepointEnabled(config, env)
    val sp = isHelixStatepointEnabled(config, env)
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
      else if (sp)
        Seq("-DSCALANATIVE_HELIX_STATEPOINT")
      else Nil
    spFlags ++ sfDefine ++ preciseStackCompileFlags(config, env)
  }

  /** Extra platform link flags needed for `.llvm_stackmaps` on Linux apps. */
  def extraLinkFlags(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] = {
    if (
      config.targetsLinux &&
      config.compilerConfig.buildTarget == BuildTarget.Application &&
      (isHelixStatepointEnabled(config, env) ||
        isLlvmStatepointStackMapEnabled(config, env))
    ) {
      // Note: `.llvm_stackmaps` is referenced by runtime stackmap lookup;
      // if user linkingOptions enable `--gc-sections`, ensure GNU/lld
      // keeps `.llvm_stackmaps` (macOS ld64 does not use `--gc-sections`).
      // Linking with `-no-pie` avoids DT_TEXTREL / ld.bfd -pie double-slide
      // bugs on `.llvm_stackmaps`.
      Seq("-no-pie")
    } else Nil
  }
}
