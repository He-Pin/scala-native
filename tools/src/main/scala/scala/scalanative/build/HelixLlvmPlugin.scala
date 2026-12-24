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
  private val BuildScriptName = "build.sh"

  private val resolvedCache = new ConcurrentHashMap[String, Path]()

  private def isTruthy(env: String => Option[String], envName: String): Boolean =
    env(envName).exists(v => v == "1" || v.equalsIgnoreCase("true"))

  /** Returns `-fpass-plugin=...` flags for `GC_HELIX_POST_OPT_SP=1` or
   *  Commix/Immix `SCALANATIVE_PRECISE_STACK=1`.
   */
  def passPluginFlags(
      config: Config,
      env: String => Option[String] = sys.env.get
  ): Seq[String] = {
    val spPath = resolvePlugin(
      config = config,
      target = "statepoint",
      overrideEnv = "GC_HELIX_SP_PLUGIN",
      env = env
    )
    val optFlag =
      if (config.gc == GC.helix &&
          (env("GC_HELIX_OPT_PLUGIN").exists(_.trim.nonEmpty) ||
            isTruthy(env, "GC_HELIX_OPTIMIZER"))) {
        val optPath = resolvePlugin(
          config = config,
          target = "optimizer",
          overrideEnv = "GC_HELIX_OPT_PLUGIN",
          env = env
        )
        Seq(s"-fpass-plugin=${optPath.toAbsolutePath}")
      } else Nil

    Seq(s"-fpass-plugin=${spPath.toAbsolutePath}") ++ optFlag
  }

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
        val envLlvmConfig = env("LLVM_CONFIG").getOrElse("")
        val cacheKey =
          s"$target|$llvmMajor|${script.toAbsolutePath}|$scriptMtime|$srcMtime|$envLlvmConfig|${siblingLlvmConfig.getOrElse("")}"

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
