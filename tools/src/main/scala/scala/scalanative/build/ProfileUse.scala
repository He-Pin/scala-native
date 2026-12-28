package scala.scalanative
package build

import java.nio.file.{Files, Path}

import scala.util.Try

/** Profiles that the options of the user hand to clang, for example
 *  `-fprofile-use=/path/to/app.profdata`.
 *
 *  Clang reads such a file while it compiles every module, but the file is not
 *  one of the sources, and collecting a new profile leaves the options as they
 *  were. So its content is a part of what the objects were compiled from.
 */
private[scalanative] object ProfileUse {

  private val WithPath =
    ("-f(?:profile(?:-instr|-sample)?-use|auto-profile|memory-profile-use|" +
      "profile-remapping-file|profile-instrument-use-path)=(.*)").r

  /** Clang looks for this file where the option names a directory or nothing.
   */
  private val DefaultName = "default.profdata"

  /** The files that clang will read; clang runs in the work directory. */
  private[build] def files(config: Config): Seq[Path] =
    (config.compileOptions ++ config.compilerConfig.cOptions ++
      config.compilerConfig.cppOptions ++ config.linkingOptions).distinct
      .collect {
        case "-fprofile-use" | "-fprofile-instr-use" => ""
        case WithPath(path)                          => path
      }
      // Clang reports a path that is none
      .flatMap(path => Try(config.workDir.resolve(path)).toOption)
      .map(p => if (Files.isDirectory(p)) p.resolve(DefaultName) else p)
      .distinct

  /** Differs whenever clang would read another profile than before. */
  def cacheKey(config: Config): Seq[(String, String)] =
    files(config).map { path =>
      val digest =
        if (!Files.isRegularFile(path)) ""
        else IO.sha1(path, bufSize = 1 << 16).map("%02x".format(_)).mkString
      (path.toString, digest)
    }
}
