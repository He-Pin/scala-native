package scala.scalanative
package build

import java.nio.file.{Files, Path, Paths}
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
}
