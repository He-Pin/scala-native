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

  @Test def stackFrameDisabledByDefault(): Unit = {
    val c = helixLinux64()
    for (env <- Seq(envOf(), envOf("GC_HELIX_STACKFRAME" -> "0"), envOf("GC_HELIX_STACKFRAME" -> "false"))) {
      assertFalse(HelixLLVMConfig.isHelixStackFrameEnabled(c, env))
      assertEquals(Nil, HelixLLVMConfig.stackFrameCompileFlags(c, env))
    }
  }

  @Test def stackFrameFailsClosedOnInvalidConfig(): Unit = {
    val env = envOf("GC_HELIX_STATEPOINT" -> "1", "GC_HELIX_STACKFRAME" -> "1")
    // Non-Helix GC
    val immixEx = expectBuildException(
      HelixLLVMConfig.isHelixStackFrameEnabled(config(_.withGC(GC.immix)), env)
    )
    assertTrue(immixEx.getMessage.contains("GC.helix"))

    // Statepoint disabled
    val noSpEx = expectBuildException(
      HelixLLVMConfig.isHelixStackFrameEnabled(
        helixLinux64(),
        envOf("GC_HELIX_STACKFRAME" -> "1")
      )
    )
    assertTrue(noSpEx.getMessage.contains("statepoints"))

    // Windows target
    val winEx = expectBuildException(
      HelixLLVMConfig.isHelixStackFrameEnabled(
        helixLinux64("x86_64-pc-windows-msvc"),
        env
      )
    )
    assertTrue(winEx.getMessage.contains("64-bit Unix"))

    // 32-bit target
    val x86Ex = expectBuildException(
      HelixLLVMConfig.isHelixStackFrameEnabled(
        helixLinux64("i686-unknown-linux-gnu"),
        env
      )
    )
    assertTrue(x86Ex.getMessage.contains("64-bit Unix"))

    // Unsupported 64-bit architecture
    val riscvEx = expectBuildException(
      HelixLLVMConfig.isHelixStackFrameEnabled(
        helixLinux64("riscv64-unknown-linux-gnu"),
        env
      )
    )
    assertTrue(riscvEx.getMessage.contains("64-bit Unix"))
  }

  @Test def stackFrameEnabledFlagsAndCacheKey(): Unit = {
    val tmpDir = Files.createTempDirectory("helix-sf-test")
    val altDir = Files.createTempDirectory("helix-sf-alt")
    try {
      def populateSources(root: java.nio.file.Path): Unit = {
        HelixLLVMConfig.stackFrameSources.foreach { rel =>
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
        "GC_HELIX_STACKFRAME" -> "1",
        "SCALANATIVE_HELIX_STACKFRAME_DIR" -> relTmpDir
      )
      val postOptEnv = envOf(
        "GC_HELIX_POST_OPT_SP" -> "1",
        "GC_HELIX_STACKFRAME" -> "1",
        "SCALANATIVE_HELIX_STACKFRAME_DIR" -> relTmpDir
      )
      val altDirEnv = envOf(
        "GC_HELIX_STATEPOINT" -> "1",
        "GC_HELIX_STACKFRAME" -> "1",
        "SCALANATIVE_HELIX_STACKFRAME_DIR" -> altDir.toAbsolutePath.normalize().toString
      )

      assertTrue(HelixLLVMConfig.isHelixStackFrameEnabled(c, onEnv))
      val normalizedTmp = tmpDir.toAbsolutePath.normalize()
      assertEquals(
        Some(normalizedTmp),
        HelixLLVMConfig.explicitStackFrameDir(c, onEnv)
      )
      val flags = HelixLLVMConfig.stackFrameCompileFlags(c, onEnv)
      val expectedIncludes = Seq(
        s"-I$normalizedTmp"
      )
      assertEquals(Seq("-DSCALANATIVE_HELIX_STACKFRAME") ++ expectedIncludes, flags)
      val bundledOnEnv = envOf(
        "GC_HELIX_STATEPOINT" -> "1",
        "GC_HELIX_STACKFRAME" -> "1"
      )
      assertEquals(
        Seq("-DSCALANATIVE_HELIX_STACKFRAME"),
        HelixLLVMConfig.stackFrameCompileFlags(c, bundledOnEnv)
      )

      // Override -I must strictly precede any bundled gc/shared/stackslice -I flag
      val bundledInclude = "-I/fake/nativelib/gc/shared/stackslice"
      implicit val cWithBundled: Config =
        c.withCompilerConfig(_.withCompileOptions(Seq(bundledInclude)))
      implicit val nullAnalysis: ReachabilityAnalysis.Result = null
      val compiled = LLVM.compileFlags("/src/HelixStackFrame.c", Nil, onEnv)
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

      val baseKey = HelixLLVMConfig.helixCompileCacheKey(c, onEnv)
      assertNotEquals(HelixLLVMConfig.helixCompileCacheKey(c, offEnv), baseKey)
      assertNotEquals(
        HelixLLVMConfig.helixCompileCacheKey(c, postOptEnv),
        baseKey
      )
      assertNotEquals(
        HelixLLVMConfig.helixCompileCacheKey(c, altDirEnv),
        baseKey
      )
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

  @Test def helixCompileCacheKeyTracksOptimizerAndPlugins(): Unit = {
    val spPlugin = Files.createTempFile("sn-helix-sp-", ".so")
    val optPlugin = Files.createTempFile("sn-helix-opt-", ".so")
    try {
      Files.write(spPlugin, Array[Byte](1, 2, 3))
      Files.write(optPlugin, Array[Byte](4, 5))
      val c = helixLinux64()
      val basePairs = Seq(
        "GC_HELIX_POST_OPT_SP" -> "1",
        "GC_HELIX_SP_PLUGIN" -> spPlugin.toAbsolutePath.toString
      )
      val baseEnv = envOf(basePairs: _*)
      val baseKey = HelixLLVMConfig.helixCompileCacheKey(c, baseEnv)
      assertNotEquals(
        baseKey,
        HelixLLVMConfig.helixCompileCacheKey(
          c,
          envOf(basePairs :+ ("GC_HELIX_OPTIMIZER" -> "1"): _*)
        )
      )
      val withOptKey = HelixLLVMConfig.helixCompileCacheKey(
        c,
        envOf(basePairs :+ ("GC_HELIX_OPT_PLUGIN" -> optPlugin.toAbsolutePath.toString): _*)
      )
      assertNotEquals(baseKey, withOptKey)

      // Changing plugin file size invalidates cached key.
      Files.write(spPlugin, Array[Byte](1, 2, 3, 4, 5, 6))
      assertNotEquals(baseKey, HelixLLVMConfig.helixCompileCacheKey(c, baseEnv))
    } finally {
      Files.deleteIfExists(spPlugin)
      Files.deleteIfExists(optPlugin)
    }
  }

  @Test def postOptStatepointRejectsLto(): Unit = {
    val env = envOf("GC_HELIX_POST_OPT_SP" -> "1")
    val ltoCfg = config(
      _.withGC(GC.helix)
        .withLTO(LTO.thin)
        .withTargetTriple("x86_64-unknown-linux-gnu")
    )
    val ex = expectBuildException(
      HelixLLVMConfig.isHelixPostOptStatepointEnabled(ltoCfg, env)
    )
    assertTrue(ex.getMessage.contains("LTO"))
  }

  @Test def stackFrameFailsClosedOnMissingSourceDir(): Unit = {
    val c = helixLinux64()
    val env = envOf(
      "GC_HELIX_STATEPOINT" -> "1",
      "GC_HELIX_STACKFRAME" -> "1",
      "SCALANATIVE_HELIX_STACKFRAME_DIR" -> "/nonexistent/stack_frame_slice"
    )
    val ex = expectBuildException(HelixLLVMConfig.explicitStackFrameDir(c, env))
    assertTrue(ex.getMessage.contains("missing required source file"))
  }

  @Test def preciseStackDisabledByDefault(): Unit = {
    for (gc <- Seq(GC.commix, GC.immix)) {
      val c = config(_.withGC(gc).withTargetTriple("x86_64-unknown-linux-gnu"))
      for (env <- Seq(envOf(), envOf("SCALANATIVE_PRECISE_STACK" -> "0"), envOf("SCALANATIVE_PRECISE_STACK" -> "false"))) {
        assertFalse(HelixLLVMConfig.isPreciseStackEnabled(c, env))
        assertEquals(Nil, HelixLLVMConfig.preciseStackCompileFlags(c, env))
        assertEquals(
          (false, None),
          HelixLLVMConfig.preciseStackCompileCacheKey(c, env)
        )
      }
    }
  }

  @Test def preciseStackEnabledFlagsAndCacheKey(): Unit = {
    val offEnv = envOf()
    val onEnv = envOf("SCALANATIVE_PRECISE_STACK" -> "1")
    for (gc <- Seq(GC.commix, GC.immix); triple <- Seq("x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu")) {
      implicit val c: Config = config(_.withGC(gc).withTargetTriple(triple))
      implicit val nullAnalysis: ReachabilityAnalysis.Result = null
      assertTrue(HelixLLVMConfig.isPreciseStackEnabled(c, onEnv))
      assertEquals(
        Seq("-DSCALANATIVE_PRECISE_STACK"),
        HelixLLVMConfig.preciseStackCompileFlags(c, onEnv)
      )
      assertNotEquals(
        HelixLLVMConfig.preciseStackCompileCacheKey(c, offEnv),
        HelixLLVMConfig.preciseStackCompileCacheKey(c, onEnv)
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
      HelixLLVMConfig.isPreciseStackEnabled(
        config(_.withGC(GC.none).withTargetTriple("x86_64-unknown-linux-gnu")),
        onEnv
      )
    )
    assertTrue(noneEx.getMessage.contains("GC.commix or GC.immix"))

    val boehmEx = expectBuildException(
      HelixLLVMConfig.isPreciseStackEnabled(
        config(_.withGC(GC.boehm).withTargetTriple("x86_64-unknown-linux-gnu")),
        onEnv
      )
    )
    assertTrue(boehmEx.getMessage.contains("GC.commix or GC.immix"))

    val helixEx = expectBuildException(
      HelixLLVMConfig.isPreciseStackEnabled(helixLinux64(), onEnv)
    )
    assertTrue(helixEx.getMessage.contains("GC.commix or GC.immix"))

    val winEx = expectBuildException(
      HelixLLVMConfig.isPreciseStackEnabled(
        config(_.withGC(GC.commix).withTargetTriple("x86_64-pc-windows-msvc")),
        onEnv
      )
    )
    assertTrue(winEx.getMessage.contains("64-bit Unix"))

    val x86Ex = expectBuildException(
      HelixLLVMConfig.isPreciseStackEnabled(
        config(_.withGC(GC.immix).withTargetTriple("i686-unknown-linux-gnu")),
        onEnv
      )
    )
    assertTrue(x86Ex.getMessage.contains("64-bit Unix"))

    val riscvEx = expectBuildException(
      HelixLLVMConfig.isPreciseStackEnabled(
        config(_.withGC(GC.commix).withTargetTriple("riscv64-unknown-linux-gnu")),
        onEnv
      )
    )
    assertTrue(riscvEx.getMessage.contains("64-bit Unix"))
  }

  @Test def preciseStackEnablesStatepointPluginForIR(): Unit = {
    val fakePlugin = Files.createTempFile("sn-fake-sp-plugin-", ".so")
    try {
      val offEnv = envOf()
      val onEnv = envOf(
        "SCALANATIVE_PRECISE_STACK" -> "1",
        "GC_HELIX_SP_PLUGIN" -> fakePlugin.toAbsolutePath.toString
      )
      for (gc <- Seq(GC.commix, GC.immix); triple <- Seq("x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu")) {
        implicit val c: Config = config(_.withGC(gc).withTargetTriple(triple))
        implicit val nullAnalysis: ReachabilityAnalysis.Result = null
        assertFalse(HelixLLVMConfig.isLlvmStatepointStackMapEnabled(c, offEnv))
        assertTrue(HelixLLVMConfig.isLlvmStatepointStackMapEnabled(c, onEnv))

        val offIrFlags = LLVM.compileFlags("/src/app.ll", Nil, offEnv)
        val onIrFlags = LLVM.compileFlags("/src/app.ll", Nil, onEnv)
        assertFalse(offIrFlags.exists(_.startsWith("-fpass-plugin=")))
        assertEquals(
          Seq(s"-fpass-plugin=${fakePlugin.toAbsolutePath.normalize}"),
          onIrFlags.filter(_.startsWith("-fpass-plugin="))
        )

        val onCFlags = LLVM.compileFlags("/src/Marker.c", Nil, onEnv)
        assertTrue(onCFlags.contains("-DSCALANATIVE_PRECISE_STACK"))
        assertFalse(onCFlags.contains("-DSCALANATIVE_HELIX_STATEPOINT"))
        assertFalse(onCFlags.contains("-DSCALANATIVE_HELIX_POST_OPT_SP"))

        // Helix optimizer plugin must NOT attach for Commix/Immix even if requested.
        val withOptEnv = envOf(
          "SCALANATIVE_PRECISE_STACK" -> "1",
          "GC_HELIX_SP_PLUGIN" -> fakePlugin.toAbsolutePath.toString,
          "GC_HELIX_OPTIMIZER" -> "1",
          "GC_HELIX_OPT_PLUGIN" -> fakePlugin.toAbsolutePath.toString
        )
        val withOptIrFlags = LLVM.compileFlags("/src/app.ll", Nil, withOptEnv)
        assertEquals(
          Seq(s"-fpass-plugin=${fakePlugin.toAbsolutePath.normalize}"),
          withOptIrFlags.filter(_.startsWith("-fpass-plugin="))
        )
      }

      // Cache key tracks GC_HELIX_SP_PLUGIN when precise stack is enabled.
      val commixCfg = config(_.withGC(GC.commix).withTargetTriple("x86_64-unknown-linux-gnu"))
      val otherPlugin = Files.createTempFile("sn-fake-sp-plugin-alt-", ".so")
      try {
        val otherEnv = envOf(
          "SCALANATIVE_PRECISE_STACK" -> "1",
          "GC_HELIX_SP_PLUGIN" -> otherPlugin.toAbsolutePath.toString
        )
        val disabledWithPluginEnv = envOf(
          "SCALANATIVE_PRECISE_STACK" -> "0",
          "GC_HELIX_SP_PLUGIN" -> fakePlugin.toAbsolutePath.toString
        )
        assertEquals(
          (false, None),
          HelixLLVMConfig.preciseStackCompileCacheKey(commixCfg, offEnv)
        )
        assertEquals(
          (false, None),
          HelixLLVMConfig.preciseStackCompileCacheKey(
            commixCfg,
            disabledWithPluginEnv
          )
        )
        assertEquals(
          (true, Some(fakePlugin.toAbsolutePath.toString)),
          HelixLLVMConfig.preciseStackCompileCacheKey(commixCfg, onEnv)
        )
        assertNotEquals(
          HelixLLVMConfig.preciseStackCompileCacheKey(commixCfg, onEnv),
          HelixLLVMConfig.preciseStackCompileCacheKey(commixCfg, otherEnv)
        )
      } finally {
        Files.deleteIfExists(otherPlugin)
      }

      // Negative gating: non-Commix/Immix GCs and unsupported targets stay disabled.
      assertFalse(
        HelixLLVMConfig.isLlvmStatepointStackMapEnabled(
          config(_.withGC(GC.boehm)),
          offEnv
        )
      )
      assertFalse(
        HelixLLVMConfig.isLlvmStatepointStackMapEnabled(
          config(_.withGC(GC.none)),
          offEnv
        )
      )
      expectBuildException(
        HelixLLVMConfig.isLlvmStatepointStackMapEnabled(
          config(_.withGC(GC.boehm).withTargetTriple("x86_64-unknown-linux-gnu")),
          onEnv
        )
      )
      expectBuildException(
        HelixLLVMConfig.isLlvmStatepointStackMapEnabled(
          config(_.withGC(GC.commix).withTargetTriple("x86_64-pc-windows-gnu")),
          onEnv
        )
      )
      expectBuildException(
        HelixLLVMConfig.isLlvmStatepointStackMapEnabled(
          config(_.withGC(GC.immix).withTargetTriple("i686-unknown-linux-gnu")),
          onEnv
        )
      )
    } finally {
      Files.deleteIfExists(fakePlugin)
    }
  }

  @Test def linuxAppLinksNoPieForPreciseStackAndHelixStatepoints(): Unit = {
    val offEnv = envOf()
    val preciseStackEnv = envOf("SCALANATIVE_PRECISE_STACK" -> "1")
    val triples = Seq("x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu")

    for (gc <- Seq(GC.commix, GC.immix); triple <- triples) {
      val appCfg = config(
        _.withGC(gc)
          .withTargetTriple(triple)
          .withBuildTarget(BuildTarget.Application)
      )
      assertEquals(
        Seq("-no-pie"),
        LLVM.platformLinkFlags(appCfg, preciseStackEnv)
      )
      assertEquals(Nil, LLVM.platformLinkFlags(appCfg, offEnv))

      val libCfg = config(
        _.withGC(gc)
          .withTargetTriple(triple)
          .withBuildTarget(BuildTarget.LibraryDynamic)
      )
      assertEquals(Nil, LLVM.platformLinkFlags(libCfg, preciseStackEnv))
    }

    val helixAppCfg = config(
      _.withGC(GC.helix)
        .withTargetTriple("x86_64-unknown-linux-gnu")
        .withBuildTarget(BuildTarget.Application)
    )
    assertEquals(Nil, LLVM.platformLinkFlags(helixAppCfg, offEnv))
    assertEquals(
      Seq("-no-pie"),
      LLVM.platformLinkFlags(helixAppCfg, envOf("GC_HELIX_POST_OPT_SP" -> "1"))
    )
    assertEquals(
      Seq("-no-pie"),
      LLVM.platformLinkFlags(helixAppCfg, envOf("GC_HELIX_STATEPOINT" -> "1"))
    )
  }
}
