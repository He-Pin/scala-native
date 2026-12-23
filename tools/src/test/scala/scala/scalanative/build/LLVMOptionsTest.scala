package scala.scalanative.build

import java.nio.file.{Files, Paths}

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.linker.ReachabilityAnalysis

class LLVMOptionsTest {

  private def config(f: NativeConfig => NativeConfig): Config =
    Config.empty.withCompilerConfig(
      f(
        NativeConfig.empty
          .withClang(Discover.clang())
          .withClangPP(Discover.clangpp())
      )
    )

  @Test def defaultCStandard(): Unit =
    assertTrue(LLVM.cOptions(config(identity)).contains(LLVM.defaultCStd))

  @Test def cStandardFromCOptions(): Unit = {
    val opts = LLVM.cOptions(config(_.withCOptions(Seq("-std=c17"))))
    assertEquals(Seq("-std=c17"), opts.filter(_.startsWith("-std=")))
  }

  @Test def cStandardFromCompileOptions(): Unit = {
    val opts = LLVM.cOptions(config(_.withCompileOptions(Seq("-std=c17"))))
    assertFalse(opts.exists(_.startsWith("-std=")))
  }

  @Test def languageOptionsWinOverCompileOptions(): Unit = {
    implicit val c: Config = config(
      _.withCompileOptions(Seq("-DLEVEL=1"))
        .withCOptions(Seq("-DLEVEL=2"))
    )
    implicit val analysis: ReachabilityAnalysis.Result = null
    val flags = LLVM.compileFlags("/src/main.c", Seq("-DLEVEL=3"))
    val levels = flags.filter(_.startsWith("-DLEVEL="))
    assertEquals(Seq("-DLEVEL=1", "-DLEVEL=2", "-DLEVEL=3"), levels)
    assertTrue(flags.indexOf("-DLEVEL=1") > flags.indexOf("-O0"))
  }

  private def helixLinux64(
      triple: String = "x86_64-unknown-linux-gnu"
  ): Config =
    config(
      _.withGC(GC.helix).withTargetTriple(triple)
    )

  private def envOf(pairs: (String, String)*): String => Option[String] =
    Map(pairs: _*).get

  private def expectBuildException(f: => Any): BuildException = {
    try {
      f
      fail("Expected BuildException")
      throw new AssertionError("unreachable")
    } catch {
      case ex: BuildException => ex
    }
  }

  @Test def stackFrameV2DisabledByDefault(): Unit = {
    val c = helixLinux64()
    for (env <- Seq(envOf(), envOf("GC_HELIX_STACKFRAME_V2" -> "0"), envOf("GC_HELIX_STACKFRAME_V2" -> "false"))) {
      assertFalse(LLVM.isHelixStackFrameV2Enabled(c, env))
      assertEquals(Nil, LLVM.stackFrameV2CompileFlags(c, env))
    }
  }

  @Test def stackFrameV2FailsClosedOnInvalidConfig(): Unit = {
    val env = envOf("GC_HELIX_STATEPOINT" -> "1", "GC_HELIX_STACKFRAME_V2" -> "1")
    // Non-Helix GC
    val immixEx = expectBuildException(
      LLVM.isHelixStackFrameV2Enabled(config(_.withGC(GC.immix)), env)
    )
    assertTrue(immixEx.getMessage.contains("GC.helix"))

    // Statepoint disabled
    val noSpEx = expectBuildException(
      LLVM.isHelixStackFrameV2Enabled(
        helixLinux64(),
        envOf("GC_HELIX_STACKFRAME_V2" -> "1")
      )
    )
    assertTrue(noSpEx.getMessage.contains("statepoints"))

    // Windows target
    val winEx = expectBuildException(
      LLVM.isHelixStackFrameV2Enabled(
        helixLinux64("x86_64-pc-windows-msvc"),
        env
      )
    )
    assertTrue(winEx.getMessage.contains("64-bit Unix"))

    // 32-bit target
    val x86Ex = expectBuildException(
      LLVM.isHelixStackFrameV2Enabled(
        helixLinux64("i686-unknown-linux-gnu"),
        env
      )
    )
    assertTrue(x86Ex.getMessage.contains("64-bit Unix"))

    // Unsupported 64-bit architecture
    val riscvEx = expectBuildException(
      LLVM.isHelixStackFrameV2Enabled(
        helixLinux64("riscv64-unknown-linux-gnu"),
        env
      )
    )
    assertTrue(riscvEx.getMessage.contains("64-bit Unix"))
  }

  @Test def stackFrameV2EnabledFlagsAndCacheKey(): Unit = {
    val tmpDir = Files.createTempDirectory("helix-sfv2-test")
    val altDir = Files.createTempDirectory("helix-sfv2-alt")
    try {
      def populateSources(root: java.nio.file.Path): Unit = {
        LLVM.stackFrameV2Sources.foreach { rel =>
          val src = root.resolve(rel)
          Files.createDirectories(src.getParent)
          Files.write(src, Array.emptyByteArray)
        }
      }
      populateSources(tmpDir)
      populateSources(altDir)

      val c = helixLinux64().withBaseDir(tmpDir.getParent)
      val relTmpDir = tmpDir.getParent.relativize(tmpDir).toString
      val offEnv = envOf("GC_HELIX_STATEPOINT" -> "1")
      val onEnv = envOf(
        "GC_HELIX_STATEPOINT" -> "1",
        "GC_HELIX_STACKFRAME_V2" -> "1",
        "SCALANATIVE_HELIX_STACKFRAME_V2_DIR" -> relTmpDir
      )
      val directEnv = envOf(
        "GC_HELIX_DIRECT_SP" -> "1",
        "GC_HELIX_STACKFRAME_V2" -> "1",
        "SCALANATIVE_HELIX_STACKFRAME_V2_DIR" -> relTmpDir
      )
      val altDirEnv = envOf(
        "GC_HELIX_STATEPOINT" -> "1",
        "GC_HELIX_STACKFRAME_V2" -> "1",
        "SCALANATIVE_HELIX_STACKFRAME_V2_DIR" -> altDir.toAbsolutePath.normalize().toString
      )

      assertTrue(LLVM.isHelixStackFrameV2Enabled(c, onEnv))
      val normalizedTmp = tmpDir.toAbsolutePath.normalize()
      assertEquals(Some(normalizedTmp), LLVM.explicitStackFrameV2Dir(c, onEnv))
      val flags = LLVM.stackFrameV2CompileFlags(c, onEnv)
      val expectedIncludes = Seq(
        s"-I$normalizedTmp"
      )
      assertEquals(Seq("-DSCALANATIVE_HELIX_STACKFRAME_V2") ++ expectedIncludes, flags)
      val bundledOnEnv = envOf(
        "GC_HELIX_STATEPOINT" -> "1",
        "GC_HELIX_STACKFRAME_V2" -> "1"
      )
      assertEquals(
        Seq("-DSCALANATIVE_HELIX_STACKFRAME_V2"),
        LLVM.stackFrameV2CompileFlags(c, bundledOnEnv)
      )

      // Override -I must strictly precede any bundled gc/shared/stackslice -I flag
      val bundledInclude = "-I/fake/nativelib/gc/shared/stackslice"
      implicit val cWithBundled: Config =
        c.withCompilerConfig(_.withCompileOptions(Seq(bundledInclude)))
      implicit val nullAnalysis: ReachabilityAnalysis.Result = null
      val compiled = LLVM.compileFlags("/src/HelixStackFrameV2.c", Nil, onEnv)
      val overrideFlag = s"-I$normalizedTmp"
      val overrideIdx = compiled.indexOf(overrideFlag)
      val bundledIdx = compiled.indexOf(bundledInclude)
      assertTrue(s"Expected $overrideFlag in compileFlags", overrideIdx >= 0)
      assertTrue(s"Expected $bundledInclude in compileFlags", bundledIdx >= 0)
      assertTrue(
        s"Override $overrideFlag ($overrideIdx) must precede bundled $bundledInclude ($bundledIdx)",
        overrideIdx < bundledIdx
      )
      assertEquals(
        s"Override $overrideFlag should not be duplicated",
        1,
        compiled.count(_ == overrideFlag)
      )

      val baseKey = LLVM.helixCompileCacheKey(c, onEnv)
      assertNotEquals(LLVM.helixCompileCacheKey(c, offEnv), baseKey)
      assertNotEquals(LLVM.helixCompileCacheKey(c, directEnv), baseKey)
      assertNotEquals(LLVM.helixCompileCacheKey(c, altDirEnv), baseKey)
    } finally {
      def deleteTree(root: java.nio.file.Path): Unit =
        if (Files.exists(root)) {
          val stream = Files.walk(root)
          try {
            stream
              .sorted(java.util.Comparator.reverseOrder())
              .forEach(Files.deleteIfExists(_))
          } finally {
            stream.close()
          }
        }
      deleteTree(tmpDir)
      deleteTree(altDir)
    }
  }

  @Test def stackFrameV2FailsClosedOnMissingSourceDir(): Unit = {
    val c = helixLinux64()
    val env = envOf(
      "GC_HELIX_STATEPOINT" -> "1",
      "GC_HELIX_STACKFRAME_V2" -> "1",
      "SCALANATIVE_HELIX_STACKFRAME_V2_DIR" -> "/nonexistent/stack_frame_slice"
    )
    val ex = expectBuildException(LLVM.explicitStackFrameV2Dir(c, env))
    assertTrue(ex.getMessage.contains("missing required source file"))
  }

  @Test def preciseStackDisabledByDefault(): Unit = {
    for (gc <- Seq(GC.commix, GC.immix)) {
      val c = config(_.withGC(gc).withTargetTriple("x86_64-unknown-linux-gnu"))
      for (env <- Seq(envOf(), envOf("SCALANATIVE_PRECISE_STACK" -> "0"), envOf("SCALANATIVE_PRECISE_STACK" -> "false"))) {
        assertFalse(LLVM.isPreciseStackEnabled(c, env))
        assertEquals(Nil, LLVM.preciseStackCompileFlags(c, env))
        assertFalse(LLVM.preciseStackCompileCacheKey(c, env))
      }
    }
  }

  @Test def preciseStackEnabledFlagsAndCacheKey(): Unit = {
    val offEnv = envOf()
    val onEnv = envOf("SCALANATIVE_PRECISE_STACK" -> "1")
    for (gc <- Seq(GC.commix, GC.immix); triple <- Seq("x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu")) {
      implicit val c: Config = config(_.withGC(gc).withTargetTriple(triple))
      implicit val nullAnalysis: ReachabilityAnalysis.Result = null
      assertTrue(LLVM.isPreciseStackEnabled(c, onEnv))
      assertEquals(Seq("-DSCALANATIVE_PRECISE_STACK"), LLVM.preciseStackCompileFlags(c, onEnv))
      assertNotEquals(
        LLVM.preciseStackCompileCacheKey(c, offEnv),
        LLVM.preciseStackCompileCacheKey(c, onEnv)
      )
      val offFlags = LLVM.compileFlags("/src/Marker.c", Nil, offEnv)
      val onFlags = LLVM.compileFlags("/src/Marker.c", Nil, onEnv)
      assertFalse(offFlags.contains("-DSCALANATIVE_PRECISE_STACK"))
      assertEquals(1, onFlags.count(_ == "-DSCALANATIVE_PRECISE_STACK"))
    }
  }

  @Test def preciseStackFailsClosedOnInvalidConfig(): Unit = {
    val onEnv = envOf("SCALANATIVE_PRECISE_STACK" -> "1")
    val noneEx = expectBuildException(
      LLVM.isPreciseStackEnabled(
        config(_.withGC(GC.none).withTargetTriple("x86_64-unknown-linux-gnu")),
        onEnv
      )
    )
    assertTrue(noneEx.getMessage.contains("GC.commix or GC.immix"))

    val boehmEx = expectBuildException(
      LLVM.isPreciseStackEnabled(
        config(_.withGC(GC.boehm).withTargetTriple("x86_64-unknown-linux-gnu")),
        onEnv
      )
    )
    assertTrue(boehmEx.getMessage.contains("GC.commix or GC.immix"))

    val helixEx = expectBuildException(
      LLVM.isPreciseStackEnabled(helixLinux64(), onEnv)
    )
    assertTrue(helixEx.getMessage.contains("GC.commix or GC.immix"))

    val winEx = expectBuildException(
      LLVM.isPreciseStackEnabled(
        config(_.withGC(GC.commix).withTargetTriple("x86_64-pc-windows-msvc")),
        onEnv
      )
    )
    assertTrue(winEx.getMessage.contains("64-bit Unix"))

    val x86Ex = expectBuildException(
      LLVM.isPreciseStackEnabled(
        config(_.withGC(GC.immix).withTargetTriple("i686-unknown-linux-gnu")),
        onEnv
      )
    )
    assertTrue(x86Ex.getMessage.contains("64-bit Unix"))

    val riscvEx = expectBuildException(
      LLVM.isPreciseStackEnabled(
        config(_.withGC(GC.commix).withTargetTriple("riscv64-unknown-linux-gnu")),
        onEnv
      )
    )
    assertTrue(riscvEx.getMessage.contains("64-bit Unix"))
  }
}
