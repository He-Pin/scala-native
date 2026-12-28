package scala.scalanative.build

import java.nio.file.{Files, Path}

import org.junit.Assert._
import org.junit.Test

class ProfileUseTest {

  private def withConfig(body: Config => Unit): Unit = {
    val dir = Files.createTempDirectory("scala-native-profile-use")
    try {
      val config = Config.empty.withBaseDir(dir).withModuleName("app")
      Files.createDirectories(config.workDir)
      body(config)
    } finally IO.deleteRecursive(dir)
  }

  private def compiledWith(config: Config, options: String*): Config =
    config.withCompilerConfig(_.withCompileOptions(options))

  private def write(path: Path, content: String): Unit = {
    Files.createDirectories(path.getParent)
    Files.write(path, content.getBytes("UTF-8"))
  }

  @Test def noProfile(): Unit = withConfig { config =>
    val key = ProfileUse.cacheKey(
      compiledWith(config, "-O2", "-fprofile-generate", "-fprofile-generate=x")
    )
    assertTrue(key.toString, key.isEmpty)
  }

  @Test def followsTheContentOfTheProfile(): Unit = withConfig { config =>
    val file = config.baseDir.resolve("app.profdata")
    val withProfile = compiledWith(config, s"-fprofile-use=$file")
    val missing = ProfileUse.cacheKey(withProfile)
    write(file, "a")
    val first = ProfileUse.cacheKey(withProfile)
    write(file, "b")
    val second = ProfileUse.cacheKey(withProfile)
    write(file, "a")
    assertEquals(3, Set(missing, first, second).size)
    assertEquals(first, ProfileUse.cacheKey(withProfile))
  }

  @Test def resolvesPathsLikeClang(): Unit = withConfig { config =>
    val file = config.workDir.resolve("default.profdata")
    write(file, "a")
    Files.createDirectories(config.workDir.resolve("dir"))
    def files(options: String*) =
      ProfileUse.files(compiledWith(config, options: _*))
    assertEquals(Seq(file), files("-fprofile-use"))
    assertEquals(Seq(file), files("-fprofile-instr-use", "-fprofile-use="))
    assertEquals(Nil, files("-fprofile-use=a\u0000b"))
    assertEquals(
      Seq(config.workDir.resolve("dir").resolve("default.profdata")),
      files("-fprofile-use=dir")
    )
    assertEquals(
      Seq("a", "b", "c").map(config.workDir.resolve(_)),
      files(
        "-fprofile-instr-use=a",
        "-fprofile-sample-use=b",
        "-fauto-profile=c"
      )
    )
  }

  @Test def readsTheOptionsOfEveryLanguage(): Unit = withConfig { config =>
    val key = ProfileUse.files(
      config.withCompilerConfig(
        _.withCOptions(Seq("-fprofile-use=c"))
          .withCppOptions(Seq("-fprofile-use=cpp"))
          .withLinkingOptions(Seq("-fprofile-use=link"))
      )
    )
    assertEquals(
      Seq("c", "cpp", "link").map(config.workDir.resolve(_)),
      key
    )
  }
}
