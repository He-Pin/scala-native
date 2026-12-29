package scala.scalanative
package build

import java.nio.file.{Files, Path, Paths}
import java.util.ArrayList
import java.util.concurrent.ConcurrentHashMap

import scala.collection.mutable
import scala.sys.process.{Process, ProcessLogger}

/** Resolves and builds in-repo Helix LLVM pass plugins (`tools/helix-llvm-plugin/`).
 *
 *  Resolution order for the statepoint lowering plugin (`GC_HELIX_POST_OPT_SP=1`):
 *    1. Explicit `GC_HELIX_SP_PLUGIN` env var override.
 *    2. Auto-locate in-repo `tools/helix-llvm-plugin/build.sh` (checking
 *       `SCALANATIVE_HELIX_PLUGIN_DIR`, then walking up from `config.baseDir`
 *       and `user.dir`) and build into a version- and SHA-256-keyed cache.
 *
 *  The standalone `HelixOptimizer` plugin is strictly opt-in via
 *  `GC_HELIX_OPTIMIZER=1` (or explicit `GC_HELIX_OPT_PLUGIN`).
 */
private[build] object HelixLlvmPlugin {
  private val PluginRelDir = Paths.get("tools", "helix-llvm-plugin")

  /** Headers of the plugins; a change to one rebuilds them all. */
  private val SharedHeaderNames =
    Seq(
      "HelixAddressBits.h",
      "HelixAllocInline.h",
      "HelixBarrierLoops.h",
      "HelixChunkLatch.h",
      "HelixDecodeFold.h",
      "HelixFreshObjects.h",
      "HelixImplicitNull.h",
      "HelixLlvmCompat.h",
      "HelixPins.h",
      "HelixRangeChecks.h",
      "HelixRootCheck.h",
      "HelixStackMapPrinter.h",
      "HelixStackSlots.h"
    )
  private val BuildScriptName = "build.sh"

  private val resolvedCache = new ConcurrentHashMap[String, Path]()

  private def isTruthy(env: String => Option[String], envName: String): Boolean =
    env(envName).exists(v => v == "1" || v.equalsIgnoreCase("true"))

  /** Returns resolved paths for statepoint and optional Helix optimizer
   *  plugins.
   */
  def resolvePluginPaths(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[Path] = {
    val spPath = resolvePlugin(
      config = config,
      target = "statepoint",
      overrideEnv = "GC_HELIX_SP_PLUGIN",
      env = env
    )
    val optPath =
      if (config.gc == GC.helix &&
          (env("GC_HELIX_OPT_PLUGIN").exists(_.trim.nonEmpty) ||
            isTruthy(env, "GC_HELIX_OPTIMIZER"))) {
        Seq(
          resolvePlugin(
            config = config,
            target = "optimizer",
            overrideEnv = "GC_HELIX_OPT_PLUGIN",
            env = env
          )
        )
      } else Nil

    spPath +: optPath
  }

  /** Identifies the sources of the plugins that `resolvePluginPaths` builds on
   *  demand: the path, size and modification time of the build script, of the
   *  header the plugins share and of each plugin source. Empty when the build
   *  loads no such plugin, or when its sources cannot be located, which
   *  `resolvePluginPaths` reports.
   *
   *  A plugin rewrites every module it compiles, so the objects compiled with
   *  an older build of it must not be reused. Plugins passed explicitly are
   *  covered by `HelixLLVMConfig.helixCompileCacheKey`.
   */
  def autoBuiltPluginSourcesKey(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[(String, Long, Long)] = {
    def isExplicit(envName: String) = env(envName).exists(_.trim.nonEmpty)
    val sources =
      if (!HelixLLVMConfig.isLlvmStatepointStackMapEnabled(config, env)) Nil
      else {
        val statepoint =
          if (isExplicit("GC_HELIX_SP_PLUGIN")) Nil
          else Seq("HelixStatepointPlugin.cpp")
        val optimizer =
          if (config.gc == GC.helix && !isExplicit("GC_HELIX_OPT_PLUGIN") &&
              isTruthy(env, "GC_HELIX_OPTIMIZER")) Seq("HelixOptimizer.cpp")
          else Nil
        statepoint ++ optimizer
      }
    if (sources.isEmpty) Nil
    else
      scala.util.Try(locateBuildScript(config, env)).toOption.toSeq.flatMap {
        script =>
          val files = SharedHeaderNames ++ sources
          (script +: files.map(script.getParent.resolve(_))).map { file =>
            if (Files.isRegularFile(file))
              (file.toString, Files.size(file), Files.getLastModifiedTime(file).toMillis)
            else (file.toString, -1L, -1L)
          }
      }
  }

  /** Returns `-fpass-plugin=...` flags for `GC_HELIX_POST_OPT_SP=1` or
   *  Commix/Immix `SCALANATIVE_PRECISE_STACK=1`.
   */
  def passPluginFlags(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] =
    resolvePluginPaths(config, env)
      .map(p => s"-fpass-plugin=${p.toAbsolutePath}")

  /** Returns `-Wl,--load-pass-plugin=...` link flags for LTO post-link. */
  def ltoLinkPluginFlags(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] =
    resolvePluginPaths(config, env)
      .map(p => s"-Wl,--load-pass-plugin=${p.toAbsolutePath}")

  private def resolvePlugin(
      config: Config,
      target: String,
      overrideEnv: String,
      env: String => Option[String]
  ): Path = {
    env(overrideEnv).map(_.trim).filter(_.nonEmpty) match {
      case Some(explicit) =>
        val p = Paths.get(explicit).toAbsolutePath.normalize()
        if (!Files.isRegularFile(p)) {
          throw new BuildException(
            s"$overrideEnv points to missing Helix LLVM plugin: $p"
          )
        }
        p
      case None =>
        val llvmMajor = Discover.clangMajorVersion(config.compilerConfig)
        val script = locateBuildScript(config, env)
        val siblingLlvmConfig = findSiblingLlvmConfig(config.clang, llvmMajor)
        val srcFile = script.getParent.resolve(
          if (target == "optimizer") "HelixOptimizer.cpp"
          else "HelixStatepointPlugin.cpp"
        )
        val scriptMtime =
          if (Files.isRegularFile(script)) Files.getLastModifiedTime(script).toMillis
          else 0L
        val srcMtime =
          if (Files.isRegularFile(srcFile)) Files.getLastModifiedTime(srcFile).toMillis
          else 0L
        val headerMtimes = SharedHeaderNames
          .map(script.getParent.resolve(_))
          .map { headerFile =>
            if (Files.isRegularFile(headerFile))
              Files.getLastModifiedTime(headerFile).toMillis
            else 0L
          }
          .mkString(",")
        val envLlvmConfig = env("LLVM_CONFIG").getOrElse("")
        val cacheKey =
          s"$target|$llvmMajor|${script.toAbsolutePath}|$scriptMtime|$srcMtime|$headerMtimes|$envLlvmConfig|${siblingLlvmConfig.getOrElse("")}"

        val existing = resolvedCache.get(cacheKey)
        if (existing != null && Files.isRegularFile(existing)) existing
        else {
          resolvedCache.synchronized {
            val recheck = resolvedCache.get(cacheKey)
            if (recheck != null && Files.isRegularFile(recheck)) recheck
            else {
              val built = runBuildScript(script, target, llvmMajor, siblingLlvmConfig, env, config.logger)
              resolvedCache.put(cacheKey, built)
              built
            }
          }
        }
    }
  }

  private def locateBuildScript(
      config: Config,
      env: String => Option[String]
  ): Path = {
    env("SCALANATIVE_HELIX_PLUGIN_DIR").map(_.trim).filter(_.nonEmpty) match {
      case Some(dir) =>
        val candidate = Paths.get(dir).resolve(BuildScriptName).toAbsolutePath.normalize()
        if (Files.isRegularFile(candidate)) candidate
        else
          throw new BuildException(
            s"SCALANATIVE_HELIX_PLUGIN_DIR does not contain $BuildScriptName: $candidate"
          )
      case None =>
        val startDirs = Seq(
          Option(config.baseDir),
          sys.props.get("user.dir").map(Paths.get(_))
        ).flatten.distinct

        val found = startDirs.iterator
          .flatMap { start =>
            Iterator
              .iterate(start.toAbsolutePath.normalize())(_.getParent)
              .takeWhile(_ != null)
              .map(_.resolve(PluginRelDir).resolve(BuildScriptName))
          }
          .find(Files.isRegularFile(_))

        found.getOrElse {
          throw new BuildException(
            s"Could not locate in-repo Helix LLVM plugin build script ($PluginRelDir/$BuildScriptName). " +
              "Set GC_HELIX_SP_PLUGIN to a prebuilt libHelixStatepointPlugin.{so,dylib} " +
              "or SCALANATIVE_HELIX_PLUGIN_DIR to the directory containing build.sh."
          )
        }
    }
  }

  private def findSiblingLlvmConfig(clang: Path, llvmMajor: Int): Option[String] = {
    Option(clang.getParent).flatMap { dir =>
      val versioned =
        if (llvmMajor > 0) Seq(s"llvm-config-$llvmMajor")
        else Nil
      val candidates = (versioned ++ Seq("llvm-config", "llvm-config.exe")).map(dir.resolve)
      candidates.find(p => Files.isExecutable(p)).map(_.toAbsolutePath.toString)
    }
  }

  private def runBuildScript(
      script: Path,
      target: String,
      llvmMajor: Int,
      siblingLlvmConfig: Option[String],
      env: String => Option[String],
      logger: Logger
  ): Path = {
    val majorArgs =
      if (llvmMajor > 0) Seq("--llvm-major", llvmMajor.toString)
      else Nil
    val cmd = Seq(
      "sh",
      script.toAbsolutePath.toString,
      "--target",
      target
    ) ++ majorArgs
    val extraEnv: Seq[(String, String)] =
      env("LLVM_CONFIG") match {
        case Some(v) => Seq("LLVM_CONFIG" -> v)
        case None    => siblingLlvmConfig.map("LLVM_CONFIG" -> _).toSeq
      }

    val stdout = mutable.ListBuffer.empty[String]
    val stderr = mutable.ListBuffer.empty[String]
    val procLogger = ProcessLogger(
      out => stdout += out,
      err => stderr += err
    )

    logger.running(cmd)
    val rc = Process(cmd, script.getParent.toFile, extraEnv: _*).!(procLogger)
    if (rc != 0) {
      val details = stderr.mkString("\n").trim
      val suffix = if (details.nonEmpty) s"\n$details" else ""
      val versionHint = if (llvmMajor > 0) s" for LLVM $llvmMajor" else ""
      throw new BuildException(
        s"Failed to build Helix LLVM '$target' plugin$versionHint (exit $rc).$suffix"
      )
    }

    val builtPath = stdout
      .map(_.trim)
      .filter(_.nonEmpty)
      .lastOption
      .map(Paths.get(_))
      .getOrElse {
        throw new BuildException(
          s"Helix LLVM plugin build script returned no output path for target '$target'."
        )
      }

    if (!Files.isRegularFile(builtPath)) {
      throw new BuildException(
        s"Helix LLVM plugin build script reported missing output file: $builtPath"
      )
    }
    builtPath
  }

  private val InlineAsmBarrier =
    """call void asm sideeffect "", "~{memory}"()"""

  private val GcLeafCallees = Seq(
    "scalanative_GC_helix_load_barrier",
    "scalanative_GC_helix_load_barrier_fast",
    "scalanative_GC_helix_satb_barrier",
    "scalanative_GC_helix_satb_fast",
    "scalanative_GC_helix_card_fast",
    "scalanative_GC_helix_satb_keep_alive",
    "scalanative_GC_helix_identity_hash_code",
    "scalanative_GC_helix_pin",
    "scalanative_GC_helix_pin_raw_ptr",
    "scalanative_GC_helix_clone_barrier",
    "scalanative_GC_helix_atomic_cas_intptr",
    "scalanative_GC_helix_weak_ref_get",
    "scalanative_GC_helix_weak_ref_refers_to",
    "scalanative_atomic_memory_order_release",
    "scalanative_atomic_thread_fence",
    "scalanative_StackOverflowGuards_check",
    "memcpy",
    "memmove",
    "memset",
    "memcmp",
    "strlen",
    "strcmp",
    "strncmp"
  )

  private val DeadAfterThrowCallees = Seq(
    "scalanative_throw",
    "_SM34scala.scalanative.runtime.package$D16throwNullPointernEO",
    "_SM34scala.scalanative.runtime.package$D14throwClassCastR_R_nEO",
    "_SM34scala.scalanative.runtime.package$D16throwOutOfBoundsiinEO",
    "_SM34scala.scalanative.runtime.package$D19throwDivisionByZeronEO"
  )

  /** Runs the legacy LLVM `rewrite-statepoints-for-gc` pipeline on `rawInpath`,
   *  returning the rewritten bitcode path.
   */
  def rewriteStatepointsLegacy(rawInpath: String, config: Config): String = {
    val workDir = config.workDir
    val clangDir = config.clang.getParent
    val optBin = Seq(
      Option(clangDir).map(_.resolve("opt")).filter(_.toFile.canExecute),
      Option(clangDir).map(_.resolve("opt-16")).filter(_.toFile.canExecute),
      Some(Paths.get("/usr/bin/opt-16")).filter(_.toFile.canExecute)
    ).flatten.headOption.getOrElse(
      throw new BuildException(
        "GC_HELIX_STATEPOINT=1 requires LLVM opt (e.g. opt-16) " +
          "alongside clang"
      )
    )
    val optInpath = sanitizeLegacyIR(rawInpath, config.logger)
    val rewritten = Paths.get(rawInpath + ".rs4gc.bc")
    val cmd = Seq(
      optBin.toString,
      "-passes=rewrite-statepoints-for-gc",
      optInpath,
      "-o",
      rewritten.toString
    )
    val rc = Process(cmd, workDir.toFile).!
    if (rc != 0) {
      filterAndVerifyLegacyOutput(
        optBin = optBin,
        optInpath = optInpath,
        rawInpath = rawInpath,
        rewritten = rewritten,
        origRc = rc,
        config = config
      )
    }
    rewritten.toString
  }

  private def hasAnyCallee(line: String, callees: Seq[String]): Boolean =
    callees.exists(n => line.contains(s"""@"$n"(""") || line.contains(s"@$n("))

  private def sanitizeLegacyIR(rawInpath: String, logger: Logger): String = {
    if (!rawInpath.endsWith(".ll")) rawInpath
    else {
      val rawLines = Files.readAllLines(Paths.get(rawInpath))
      val nLines = rawLines.size()
      val outLines = new ArrayList[String](nLines)
      var modified = false
      var throwCallsTrimmed = 0
      var idx = 0
      while (idx < nLines) {
        val line = rawLines.get(idx)
        val trimmed = line.trim
        val nextIsUnreachable =
          (idx + 1 < nLines) && rawLines.get(idx + 1).trim == "unreachable"
        val isAsmBarrier =
          line.contains(InlineAsmBarrier) && !line.contains("gc-leaf-function")
        val isGcLeafDecl =
          line.startsWith("declare ") &&
            !line.contains("gc-leaf-function") &&
            hasAnyCallee(line, GcLeafCallees)
        val isDeadAfterThrow =
          nextIsUnreachable &&
            (trimmed.startsWith("call ") || trimmed.startsWith("tail call ")) &&
            !line.contains("gc-leaf-function") &&
            !line.contains(" #") &&
            hasAnyCallee(line, DeadAfterThrowCallees)
        val updated =
          if (isAsmBarrier) {
            modified = true
            line.replace(
              InlineAsmBarrier,
              InlineAsmBarrier + """ "gc-leaf-function""""
            )
          } else if (isGcLeafDecl) {
            modified = true
            line + """ "gc-leaf-function""""
          } else if (isDeadAfterThrow) {
            modified = true
            throwCallsTrimmed += 1
            line + """ "gc-leaf-function""""
          } else line
        outLines.add(updated)
        idx += 1
      }
      if (throwCallsTrimmed > 0) {
        logger.info(
          s"Marked $throwCallsTrimmed dead-after-throw callsite(s) " +
            s"as gc-leaf-function in $rawInpath"
        )
      }
      if (modified) {
        val sanPath = Paths.get(rawInpath + ".san.ll")
        Files.write(sanPath, outLines)
        sanPath.toString
      } else rawInpath
    }
  }

  private val InvalidNullBitcastRe =
    ("""^(\s*%[A-Za-z0-9_.$-]+\s*=\s*)""" +
      """bitcast ptr null to ptr addrspace\(1\)""" +
      """(\s*(?:[,;].*)?)$""").r

  private[build] def rewriteInvalidNullBitcast(line: String): String =
    line match {
      case InvalidNullBitcastRe(lhs, suffix) =>
        s"${lhs}addrspacecast ptr null to ptr addrspace(1)$suffix"
      case _ => line
    }

  private def filterAndVerifyLegacyOutput(
      optBin: Path,
      optInpath: String,
      rawInpath: String,
      rewritten: Path,
      origRc: Int,
      config: Config
  ): Unit = {
    // Work around LLVM 16 RewriteStatepointsForGC bugs:
    // 1. dead gc.relocate referencing @llvm.experimental.gc.statepoint.p0
    // 2. invalid bitcast ptr null to ptr addrspace(1) in base-phi computation
    val rawOut = Paths.get(rawInpath + ".rs4gc.raw.ll")
    val filteredOut = Paths.get(rawInpath + ".rs4gc.filtered.ll")
    val emitCmd = Seq(
      optBin.toString,
      "-S",
      "-disable-verify",
      "-passes=rewrite-statepoints-for-gc",
      optInpath,
      "-o",
      rawOut.toString
    )
    val emitRc = Process(emitCmd, config.workDir.toFile).!
    if (emitRc != 0) {
      throw new BuildException(
        s"Failed to run rewrite-statepoints-for-gc (exit $emitRc) on $rawInpath"
      )
    }
    val marker = "; (@llvm.experimental.gc.statepoint.p0,"
    val rawLines = Files.readAllLines(rawOut)
    val keptLines = new ArrayList[String](rawLines.size())
    var dropped = 0
    var bitcastsRewritten = 0
    val it = rawLines.iterator()
    while (it.hasNext) {
      val line = it.next()
      if (line.contains(marker)) dropped += 1
      else {
        val rewrittenLine = rewriteInvalidNullBitcast(line)
        if (rewrittenLine ne line) bitcastsRewritten += 1
        keptLines.add(rewrittenLine)
      }
    }
    if (dropped == 0 && bitcastsRewritten == 0) {
      throw new BuildException(
        s"Failed to verify rewrite-statepoints-for-gc output (exit $origRc) " +
          s"on $rawInpath"
      )
    }
    Files.write(filteredOut, keptLines)
    if (dropped > 0) {
      config.logger.info(
        s"Filtered $dropped dead LLVM 16 rs4gc relocate line(s) in $rawInpath"
      )
    }
    if (bitcastsRewritten > 0) {
      config.logger.info(
        s"Rewrote $bitcastsRewritten invalid LLVM 16 rs4gc null bitcast(s) " +
          s"in $rawInpath"
      )
    }
    val verifyCmd = Seq(
      optBin.toString,
      "-passes=verify",
      filteredOut.toString,
      "-o",
      rewritten.toString
    )
    val verifyRc = Process(verifyCmd, config.workDir.toFile).!
    if (verifyRc != 0) {
      throw new BuildException(
        s"Failed to verify filtered rewrite-statepoints-for-gc IR " +
          s"(exit $verifyRc) on $rawInpath"
      )
    }
  }
}
