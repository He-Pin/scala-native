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
    val env = envOf("GC_HELIX_POST_OPT_SP" -> "1", "GC_HELIX_STACKFRAME" -> "1")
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
    assertTrue(riscvEx.getMessage.contains("GC_HELIX_POST_OPT_SP"))
  }

  @Test def preciseStacksOnWindowsNeedLandingPads(): Unit = {
    val env = envOf("GC_HELIX_POST_OPT_SP" -> "1")
    def isEnabled(triple: String, cppOptions: String*) =
      HelixLLVMConfig.isHelixPostOptStatepointEnabled(
        config(
          _.withGC(GC.helix)
            .withTargetTriple(triple)
            .withCppOptions(cppOptions)
        ),
        env
      )
    val msvc = "x86_64-pc-windows-msvc"
    assertTrue(isEnabled(msvc))
    for (ex <- Seq(
          expectBuildException(isEnabled(msvc, "-fcxx-exceptions")),
          expectBuildException(isEnabled("x86_64-w64-windows-gnu")),
          expectBuildException(isEnabled("aarch64-pc-windows-msvc"))
        ))
      assertTrue(ex.getMessage, ex.getMessage.contains("on Windows"))
    for (triple <- Seq("x86_64-unknown-linux-gnu", "arm64-apple-macosx")) {
      assertTrue(isEnabled(triple))
      val ex = expectBuildException(isEnabled(triple, "-fcxx-exceptions"))
      assertTrue(ex.getMessage, ex.getMessage.contains("C++ exceptions"))
    }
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
      val offEnv = envOf("GC_HELIX_POST_OPT_SP" -> "1")
      val onEnv = envOf(
        "GC_HELIX_POST_OPT_SP" -> "1",
        "GC_HELIX_STACKFRAME" -> "1",
        "SCALANATIVE_HELIX_STACKFRAME_DIR" -> relTmpDir
      )
      val altDirEnv = envOf(
        "GC_HELIX_POST_OPT_SP" -> "1",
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
        "GC_HELIX_POST_OPT_SP" -> "1",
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

  @Test def helixCompileCacheKeyTracksTuningSwitches(): Unit = {
    val c = helixLinux64()
    val base = Seq("GC_HELIX_POST_OPT_SP" -> "1")
    val baseKey = HelixLLVMConfig.helixCompileCacheKey(c, envOf(base: _*))
    Seq(
      "GC_HELIX_INVARIANT_ARRAY_LENGTH" -> "0",
      "GC_HELIX_LATE_COMPRESSED_REFS" -> "0",
      "GC_HELIX_INLINE_POLLS" -> "0",
      "GC_HELIX_INLINE_ALLOC" -> "0",
      "GC_HELIX_PRUNE_ENTRY_POLLS" -> "0",
      "GC_HELIX_REUSE_FROZEN_FIELDS" -> "0",
      "GC_HELIX_LOOP_POLL_STRIDE" -> "64",
      "GC_HELIX_LOOP_RAW_ADDRESSES" -> "0",
      "GC_HELIX_IMPLICIT_NULL_CHECKS" -> "0",
      "GC_HELIX_COMPACT_STACK_MAPS" -> "0",
      "GC_HELIX_ZERO_BASED_REFS" -> "0",
      "HELIX_SP_LATE_CSE" -> "0",
      "HELIX_SP_DECODE_FOLD" -> "0",
      "HELIX_SP_FRESH_FOLD" -> "0",
      "HELIX_SP_RANGE_CHECKS" -> "0",
      "HELIX_SP_CHUNK_LATCH" -> "0",
      "HELIX_SP_BARRIER_LOOPS" -> "0",
      "HELIX_SP_SLOT_ROOTS" -> "1"
    ).foreach { pair =>
      assertNotEquals(
        s"${pair._1} must invalidate cached objects",
        baseKey,
        HelixLLVMConfig.helixCompileCacheKey(c, envOf(base :+ pair: _*))
      )
    }
    assertEquals(
      baseKey,
      HelixLLVMConfig.helixCompileCacheKey(c, envOf(base: _*))
    )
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

  @Test def autoBuiltPluginSourcesKeyTracksPluginSources(): Unit = {
    val pluginDir = Files.createTempDirectory("sn-helix-plugin-src-")
    val script = pluginDir.resolve("build.sh")
    val bitsHeader = pluginDir.resolve("HelixAddressBits.h")
    val allocHeader = pluginDir.resolve("HelixAllocInline.h")
    val barrierHeader = pluginDir.resolve("HelixBarrierLoops.h")
    val latchHeader = pluginDir.resolve("HelixChunkLatch.h")
    val foldHeader = pluginDir.resolve("HelixDecodeFold.h")
    val freshHeader = pluginDir.resolve("HelixFreshObjects.h")
    val nullHeader = pluginDir.resolve("HelixImplicitNull.h")
    val sharedHeader = pluginDir.resolve("HelixLlvmCompat.h")
    val pinsHeader = pluginDir.resolve("HelixPins.h")
    val rangeHeader = pluginDir.resolve("HelixRangeChecks.h")
    val checkHeader = pluginDir.resolve("HelixRootCheck.h")
    val rootsHeader = pluginDir.resolve("HelixSlotRoots.h")
    val mapsHeader = pluginDir.resolve("HelixStackMapPrinter.h")
    val slotsHeader = pluginDir.resolve("HelixStackSlots.h")
    val statepointSrc = pluginDir.resolve("HelixStatepointPlugin.cpp")
    val optimizerSrc = pluginDir.resolve("HelixOptimizer.cpp")
    val explicitPlugin = Files.createTempFile("sn-helix-sp-", ".so")
    try {
      Files.write(script, Array[Byte](1))
      Files.write(bitsHeader, Array[Byte](2, 3))
      Files.write(allocHeader, Array[Byte](9))
      Files.write(barrierHeader, Array[Byte](6, 6))
      Files.write(latchHeader, Array[Byte](2, 2))
      Files.write(foldHeader, Array[Byte](6))
      Files.write(freshHeader, Array[Byte](5))
      Files.write(nullHeader, Array[Byte](3))
      Files.write(sharedHeader, Array[Byte](7))
      Files.write(pinsHeader, Array[Byte](8))
      Files.write(rangeHeader, Array[Byte](1, 1))
      Files.write(checkHeader, Array[Byte](4))
      Files.write(rootsHeader, Array[Byte](4, 4))
      Files.write(mapsHeader, Array[Byte](3, 3))
      Files.write(slotsHeader, Array[Byte](2))
      Files.write(statepointSrc, Array[Byte](1, 2, 3))
      Files.write(optimizerSrc, Array[Byte](4, 5))
      val c = helixLinux64()
      val basePairs = Seq(
        "GC_HELIX_POST_OPT_SP" -> "1",
        "SCALANATIVE_HELIX_PLUGIN_DIR" -> pluginDir.toAbsolutePath.toString
      )
      def key(pairs: (String, String)*) =
        HelixLlvmPlugin.autoBuiltPluginSourcesKey(c, envOf(pairs: _*))

      val baseKey = key(basePairs: _*)
      assertEquals(
        Seq(
          script,
          bitsHeader,
          allocHeader,
          barrierHeader,
          latchHeader,
          foldHeader,
          freshHeader,
          nullHeader,
          sharedHeader,
          pinsHeader,
          rangeHeader,
          checkHeader,
          rootsHeader,
          mapsHeader,
          slotsHeader,
          statepointSrc
        ).map(_.toAbsolutePath.normalize().toString),
        baseKey.map(_._1)
      )
      assertEquals(baseKey, key(basePairs: _*))

      // No plugin is loaded without statepoint stack maps.
      assertEquals(
        Nil,
        key("SCALANATIVE_HELIX_PLUGIN_DIR" -> pluginDir.toAbsolutePath.toString)
      )
      // A plugin passed explicitly is not built from these sources.
      assertEquals(
        Nil,
        key(basePairs :+ ("GC_HELIX_SP_PLUGIN" -> explicitPlugin.toAbsolutePath.toString): _*)
      )
      // The optimizer plugin is built only on request.
      val withOptimizer = key(basePairs :+ ("GC_HELIX_OPTIMIZER" -> "1"): _*)
      assertEquals(
        Seq(
          script,
          bitsHeader,
          allocHeader,
          barrierHeader,
          latchHeader,
          foldHeader,
          freshHeader,
          nullHeader,
          sharedHeader,
          pinsHeader,
          rangeHeader,
          checkHeader,
          rootsHeader,
          mapsHeader,
          slotsHeader,
          statepointSrc,
          optimizerSrc
        )
          .map(_.toAbsolutePath.normalize().toString),
        withOptimizer.map(_._1)
      )
      val withProgram = key(basePairs :+ ("GC_HELIX_SP_PROGRAM" -> "1"): _*)
      assertEquals(
        baseKey.map(_._1) :+
          pluginDir.resolve("HelixStandalone.cpp").toAbsolutePath.normalize().toString,
        withProgram.map(_._1)
      )

      // Changing a plugin source changes the key.
      Files.write(statepointSrc, Array[Byte](1, 2, 3, 4, 5, 6))
      assertNotEquals(baseKey, key(basePairs: _*))
      val changedKey = key(basePairs: _*)
      Files.write(script, Array[Byte](1, 2))
      assertNotEquals(changedKey, key(basePairs: _*))
      // The headers are part of every plugin, so they change the key as well.
      val scriptKey = key(basePairs: _*)
      Files.write(sharedHeader, Array[Byte](7, 8))
      assertNotEquals(scriptKey, key(basePairs: _*))
      val headerKey = key(basePairs: _*)
      Files.write(foldHeader, Array[Byte](6, 7))
      assertNotEquals(headerKey, key(basePairs: _*))
      val foldKey = key(basePairs: _*)
      Files.write(pinsHeader, Array[Byte](8, 9))
      assertNotEquals(foldKey, key(basePairs: _*))
      val pinsKey = key(basePairs: _*)
      Files.write(allocHeader, Array[Byte](9, 10))
      assertNotEquals(pinsKey, key(basePairs: _*))
      val allocKey = key(basePairs: _*)
      Files.write(freshHeader, Array[Byte](5, 6))
      assertNotEquals(allocKey, key(basePairs: _*))
      val freshKey = key(basePairs: _*)
      Files.write(latchHeader, Array[Byte](2, 3))
      assertNotEquals(freshKey, key(basePairs: _*))
    } finally {
      Seq(
        script,
        bitsHeader,
        allocHeader,
        barrierHeader,
        latchHeader,
        foldHeader,
        freshHeader,
        nullHeader,
        slotsHeader,
        sharedHeader,
        pinsHeader,
        rangeHeader,
        checkHeader,
        rootsHeader,
        mapsHeader,
        slotsHeader,
        statepointSrc,
        optimizerSrc,
        pluginDir,
        explicitPlugin
      )
        .foreach(Files.deleteIfExists(_))
    }
  }

  @Test def postOptStatepointRejectsLtoWithoutLldOrLinux(): Unit = {
    val env = envOf("GC_HELIX_POST_OPT_SP" -> "1")
    val noLldCfg = config(
      _.withGC(GC.helix)
        .withLTO(LTO.thin)
        .withTargetTriple("x86_64-unknown-linux-gnu")
    )
    val ex = expectBuildException(
      HelixLLVMConfig.isHelixPostOptStatepointEnabled(noLldCfg, env)
    )
    assertTrue(ex.getMessage.contains("LTO"))
    assertTrue(ex.getMessage.contains("lld"))

    val bfdCfg = config(
      _.withGC(GC.helix)
        .withLTO(LTO.full)
        .withLinkingOptions(Seq("-fuse-ld=bfd"))
        .withTargetTriple("x86_64-unknown-linux-gnu")
    )
    expectBuildException(
      HelixLLVMConfig.isHelixPostOptStatepointEnabled(bfdCfg, env)
    )

    val macCfg = config(
      _.withGC(GC.helix)
        .withLTO(LTO.thin)
        .withLinkingOptions(Seq("-fuse-ld=lld"))
        .withTargetTriple("arm64-apple-darwin23")
    )
    expectBuildException(
      HelixLLVMConfig.isHelixPostOptStatepointEnabled(macCfg, env)
    )

    val winCfg = config(
      _.withGC(GC.helix)
        .withLTO(LTO.thin)
        .withLinkingOptions(Seq("-fuse-ld=lld"))
        .withTargetTriple("x86_64-pc-windows-msvc")
    )
    expectBuildException(
      HelixLLVMConfig.isHelixPostOptStatepointEnabled(winCfg, env)
    )
  }

  @Test def postOptStatepointRejectsTargetsWithoutStackMaps(): Unit = {
    val env = envOf("GC_HELIX_POST_OPT_SP" -> "1")
    def cfg(triple: String) =
      config(_.withGC(GC.helix).withTargetTriple(triple))
    Seq(
      "thumbv7em-none-eabihf",
      "i686-unknown-freebsd",
      "riscv64-unknown-linux-gnu",
      "wasm32-unknown-unknown"
    ).foreach { triple =>
      val ex = expectBuildException(
        HelixLLVMConfig.isHelixPostOptStatepointEnabled(cfg(triple), env)
      )
      assertTrue(triple, ex.getMessage.contains("GC_HELIX_POST_OPT_SP"))
      assertTrue(triple, ex.getMessage.contains("conservatively"))
      // Without the switch these targets build as before.
      assertFalse(
        triple,
        HelixLLVMConfig.isHelixPostOptStatepointEnabled(cfg(triple), envOf())
      )
    }
    Seq(
      "x86_64-unknown-linux-gnu",
      "aarch64-unknown-linux-gnu",
      "i686-unknown-linux-gnu",
      "armv7-unknown-linux-gnueabihf",
      "riscv32-unknown-linux-gnu"
    ).foreach { triple =>
      assertTrue(
        triple,
        HelixLLVMConfig.isHelixPostOptStatepointEnabled(cfg(triple), env)
      )
      // The section of implicit null checks has 64-bit addresses.
      assertEquals(
        triple,
        !cfg(triple).compilerConfig.is32BitPlatform,
        HelixLLVMConfig.usesImplicitNullChecks(cfg(triple), env)
      )
    }
    assertTrue(
      HelixLLVMConfig
        .needsReservedCallFrames(cfg("i686-unknown-linux-gnu"), env)
    )
  }

  @Test def postOptStatepointReservesCallFramesOnX86_64(): Unit = {
    val spPlugin = Files.createTempFile("sn-callframe-sp-", ".so")
    try {
      val spAbs = spPlugin.toAbsolutePath.normalize()
      val spEnv = envOf(
        "GC_HELIX_POST_OPT_SP" -> "1",
        "GC_HELIX_SP_PLUGIN" -> spAbs.toString
      )
      val x86 = config(
        _.withGC(GC.helix).withTargetTriple("x86_64-unknown-linux-gnu")
      )
      val arm = config(
        _.withGC(GC.helix).withTargetTriple("aarch64-unknown-linux-gnu")
      )
      val nullCheckFlags = Seq("-mllvm", "-enable-implicit-null-checks")
      val codegenFlags =
        Seq("-mllvm", "-no-x86-call-frame-opt") ++ nullCheckFlags

      // Pushed stack arguments make LLVM record frame-pointer-relative GC
      // slots, which the Helix stack walker cannot resolve from the callee.
      assertTrue(HelixLLVMConfig.needsReservedCallFrames(x86, spEnv))
      assertEquals(
        s"-fpass-plugin=$spAbs" +: codegenFlags,
        HelixLLVMConfig.irLangOptions(x86, spEnv)
      )

      // The option only exists in the x86 backend.
      assertFalse(HelixLLVMConfig.needsReservedCallFrames(arm, spEnv))
      assertEquals(
        s"-fpass-plugin=$spAbs" +: nullCheckFlags,
        HelixLLVMConfig.irLangOptions(arm, spEnv)
      )

      // Conservative stack scanning reads no stack maps.
      val noEnv = envOf()
      assertFalse(HelixLLVMConfig.needsReservedCallFrames(x86, noEnv))
      assertEquals(Nil, HelixLLVMConfig.irLangOptions(x86, noEnv))

      // Other collectors use a different stack walker.
      val commixEnv = envOf(
        "SCALANATIVE_PRECISE_STACK" -> "1",
        "GC_HELIX_SP_PLUGIN" -> spAbs.toString
      )
      val commix = config(
        _.withGC(GC.commix).withTargetTriple("x86_64-unknown-linux-gnu")
      )
      assertFalse(HelixLLVMConfig.needsReservedCallFrames(commix, commixEnv))
      assertEquals(
        Seq(s"-fpass-plugin=$spAbs"),
        HelixLLVMConfig.irLangOptions(commix, commixEnv)
      )
    } finally {
      Files.deleteIfExists(spPlugin)
    }
  }

  @Test def implicitNullChecksOnlyWhereFaultsReachTheRuntime(): Unit = {
    val linux = helixLinux64()
    def app(triple: String)(f: NativeConfig => NativeConfig) =
      config(c => f(c.withGC(GC.helix).withTargetTriple(triple)))
    def linuxWith(f: NativeConfig => NativeConfig) =
      app("x86_64-unknown-linux-gnu")(f)
    val mac = app("arm64-apple-macosx11.0.0")(identity)
    val postOpt = "GC_HELIX_POST_OPT_SP" -> "1"
    val byDefault = envOf(postOpt)
    val on = envOf(postOpt, "GC_HELIX_IMPLICIT_NULL_CHECKS" -> "1")
    val off = envOf(postOpt, "GC_HELIX_IMPLICIT_NULL_CHECKS" -> "0")
    def uses(c: Config, env: String => Option[String]) = {
      val used = HelixLLVMConfig.usesImplicitNullChecks(c, env)
      // The runtime handles the faults exactly when the checks are gone.
      assertEquals(
        used,
        HelixLLVMConfig
          .cLangOptions(c, env)
          .contains("-DSCALANATIVE_IMPLICIT_NULL_CHECKS")
      )
      used
    }

    assertTrue(uses(linux, byDefault))
    assertTrue(uses(linux, on))
    assertFalse(uses(linux, off))
    assertFalse(uses(mac, byDefault))
    assertTrue(uses(mac, on))
    // The marks come from the statepoint plugin.
    assertFalse(uses(linux, envOf()))
    assertFalse(uses(config(_.withGC(GC.immix)), byDefault))
    // The host of a library handles the signals.
    Seq(BuildTarget.LibraryDynamic, BuildTarget.LibraryStatic).foreach {
      target =>
        assertFalse(uses(linuxWith(_.withBuildTarget(target)), on))
    }
    // Dropping unused sections and the list of the accesses do not go together
    // with every linker.
    val collected = linuxWith(_.withLinkingOptions(Seq("-Wl,--gc-sections")))
    assertFalse(uses(collected, on))
    // Older linkers leave the addresses in the list unrelocated.
    Seq("-pie", "-static-pie", "-Wl,-pie", "-Wl,-z,now,--pie").foreach { pie =>
      assertFalse(uses(linuxWith(_.withLinkingOptions(Seq(pie))), on))
    }
    assertTrue(uses(linuxWith(_.withLinkingOptions(Seq("-no-pie"))), on))
    assertNotEquals(
      HelixLLVMConfig.helixCompileCacheKey(linux, byDefault),
      HelixLLVMConfig.helixCompileCacheKey(collected, byDefault)
    )
    assertFalse(uses(linuxWith(_.withSanitizer(Sanitizer.AddressSanitizer)), on))
    assertFalse(
      uses(
        linuxWith(
          _.withLTO(LTO.thin).withLinkingOptions(Seq("-fuse-ld=lld"))
        ),
        on
      )
    )
  }

  @Test def zeroBasedReferencesOnlyInPositionDependentLinuxExecutables(): Unit = {
    import scala.scalanative.codegen.CompressedReferences
    def app(triple: String)(f: NativeConfig => NativeConfig) =
      config(c => f(c.withGC(GC.helix).withTargetTriple(triple)))
    def linuxWith(f: NativeConfig => NativeConfig) =
      app("x86_64-unknown-linux-gnu")(f)
    val linux = linuxWith(identity)
    val postOpt = "GC_HELIX_POST_OPT_SP" -> "1"
    val byDefault = envOf(postOpt)
    def uses(c: Config, env: String => Option[String]) = {
      val used = HelixLLVMConfig.usesZeroBasedRefs(c, env)
      // The runtime places the heap for them exactly when code relies on it.
      assertEquals(
        used,
        HelixLLVMConfig
          .cLangOptions(c, env)
          .contains(s"-D${CompressedReferences.CZeroBaseDefine}")
      )
      if (used)
        assertTrue(LLVM.platformLinkFlags(c, env).contains("-no-pie"))
      used
    }

    assertTrue(uses(linux, byDefault))
    assertTrue(uses(app("aarch64-unknown-linux-gnu")(identity), byDefault))
    assertTrue(uses(linux, envOf(postOpt, "GC_HELIX_ZERO_BASED_REFS" -> "1")))
    assertFalse(uses(linux, envOf(postOpt, "GC_HELIX_ZERO_BASED_REFS" -> "0")))
    // An executable that may be linked elsewhere, and one of another system.
    assertFalse(uses(linux, envOf()))
    assertFalse(uses(app("arm64-apple-macosx11.0.0")(identity), byDefault))
    assertFalse(uses(config(_.withGC(GC.immix)), byDefault))
    Seq(BuildTarget.LibraryDynamic, BuildTarget.LibraryStatic).foreach {
      target =>
        assertFalse(uses(linuxWith(_.withBuildTarget(target)), byDefault))
    }
    Seq("-pie", "-static-pie", "-Wl,-pie", "-Wl,-z,now,--pie").foreach { pie =>
      assertFalse(uses(linuxWith(_.withLinkingOptions(Seq(pie))), byDefault))
    }
    // The shadow memory of a sanitizer is where the heap would be.
    assertFalse(
      uses(linuxWith(_.withSanitizer(Sanitizer.AddressSanitizer)), byDefault)
    )
    for (f <- Seq("-fsanitize=address", "-fsanitize=undefined,thread")) {
      assertFalse(uses(linuxWith(_.withCompileOptions(Seq(f))), byDefault))
      assertFalse(uses(linuxWith(_.withLinkingOptions(Seq(f))), byDefault))
    }
    // A heap that the references would not reach.
    def heapOf(size: MemorySize) =
      linuxWith(_.withGarbageCollectorConfig(_.withMaxHeapSize(size)))
    assertTrue(uses(heapOf(MemorySize.gb(29)), byDefault))
    assertFalse(uses(heapOf(MemorySize.gb(30)), byDefault))
    // Without compressed references there is nothing to base.
    assertFalse(
      uses(linux, envOf(postOpt, "GC_HELIX_COMPRESSED_REFS" -> "0"))
    )

    // The heap ends where the entries of the off-heap table begin.
    for (shift <- Seq(3, 4)) {
      val reach = CompressedReferences.maxZeroBasedHeapBytes(shift)
      assertTrue(reach > 0L)
      assertTrue(reach <= CompressedReferences.maxHeapBytesForShift(shift))
      assertEquals(
        CompressedReferences.OffheapTag,
        ((CompressedReferences.ZeroBasedHeapMinAddress + reach) >>> shift).toInt
      )
    }
  }

  @Test def postOptStatepointAllowsLtoWithLldOnLinux(): Unit = {
    val spPlugin = Files.createTempFile("sn-lto-sp-", ".so")
    val optPlugin = Files.createTempFile("sn-lto-opt-", ".so")
    try {
      val spAbs = spPlugin.toAbsolutePath.normalize()
      val optAbs = optPlugin.toAbsolutePath.normalize()
      val spEnv = envOf(
        "GC_HELIX_POST_OPT_SP" -> "1",
        "GC_HELIX_SP_PLUGIN" -> spAbs.toString
      )
      val spAndOptEnv = envOf(
        "GC_HELIX_POST_OPT_SP" -> "1",
        "GC_HELIX_SP_PLUGIN" -> spAbs.toString,
        "GC_HELIX_OPTIMIZER" -> "1",
        "GC_HELIX_OPT_PLUGIN" -> optAbs.toString
      )
      val ltoNoCallFrameOpt = "-Wl,-mllvm,-no-x86-call-frame-opt"
      for (lto <- Seq(LTO.thin, LTO.full)) {
        val ltoAppCfg = config(
          _.withGC(GC.helix)
            .withLTO(lto)
            .withBuildTarget(BuildTarget.Application)
            .withLinkingOptions(Seq("-fuse-ld=lld"))
            .withTargetTriple("x86_64-unknown-linux-gnu")
        )
        assertTrue(
          HelixLLVMConfig.isHelixPostOptStatepointEnabled(ltoAppCfg, spEnv)
        )
        assertEquals(
          Seq("-no-pie", s"-Wl,--load-pass-plugin=$spAbs", ltoNoCallFrameOpt),
          LLVM.platformLinkFlags(ltoAppCfg, spEnv)
        )
        assertEquals(
          Seq(
            "-no-pie",
            s"-Wl,--load-pass-plugin=$spAbs",
            s"-Wl,--load-pass-plugin=$optAbs",
            ltoNoCallFrameOpt
          ),
          LLVM.platformLinkFlags(ltoAppCfg, spAndOptEnv)
        )

        val ltoLibCfg = ltoAppCfg.withCompilerConfig(
          _.withBuildTarget(BuildTarget.LibraryDynamic)
        )
        assertEquals(
          Seq(
            "-Wl,-z,notext",
            s"-Wl,--load-pass-plugin=$spAbs",
            ltoNoCallFrameOpt
          ),
          LLVM.platformLinkFlags(ltoLibCfg, spEnv)
        )

        // No link here, or none that runs the plugin.
        def withLinking(options: String*) =
          ltoAppCfg.withCompilerConfig(
            _.withLinkingOptions("-fuse-ld=lld" +: options)
          )
        def rejected(cfg: Config, reason: String): Unit =
          assertTrue(
            expectBuildException(
              HelixLLVMConfig.isHelixPostOptStatepointEnabled(cfg, spEnv)
            ).getMessage.contains(reason)
          )
        val archive = ltoAppCfg.withCompilerConfig(
          _.withBuildTarget(BuildTarget.LibraryStatic)
        )
        rejected(archive, "needs a link that optimizes")
        Seq("-Wl,--lto-O0", "-O0", "-Wl,-plugin-opt=O0", "-Wl,-plugin-opt,O0")
          .foreach { option =>
            rejected(withLinking(option), "needs a link that optimizes")
          }
        rejected(
          withLinking("-Wl,--thinlto-cache-dir=/tmp/cache"),
          "does not support a ThinLTO cache"
        )
        Seq("-Wl,-O0", "-Wl,--lto-O3").foreach { option =>
          assertTrue(
            HelixLLVMConfig.isHelixPostOptStatepointEnabled(
              withLinking(option),
              spEnv
            )
          )
        }

        // The C runtime stays out of LTO, whatever the options of the user.
        val analysis: ReachabilityAnalysis.Result = null
        val userLto = ltoAppCfg.withCompilerConfig(
          _.withMultithreading(false).withCompileOptions(Seq("-flto=thin"))
        )
        def ltoFlagOf(file: String, env: String => Option[String]) =
          LLVM
            .compileFlags(file, Seq("-flto"), env)(userLto, analysis)
            .filter(flag => flag.startsWith("-flto") || flag == "-fno-lto")
            .last
        assertEquals("-fno-lto", ltoFlagOf("/src/HelixGC.c", spEnv))
        assertEquals("-flto", ltoFlagOf("/src/app.ll", spEnv))
        assertEquals("-flto", ltoFlagOf("/src/HelixGC.c", envOf()))
      }

      val missingEnv = envOf(
        "GC_HELIX_POST_OPT_SP" -> "1",
        "GC_HELIX_SP_PLUGIN" -> "/nonexistent/libHelixStatepointPlugin.so"
      )
      val ltoCfg = config(
        _.withGC(GC.helix)
          .withLTO(LTO.thin)
          .withLinkingOptions(Seq("-fuse-ld=lld"))
          .withTargetTriple("x86_64-unknown-linux-gnu")
      )
      val missingEx = expectBuildException(
        LLVM.platformLinkFlags(ltoCfg, missingEnv)
      )
      assertTrue(missingEx.getMessage.contains("missing Helix LLVM plugin"))

      // Last -fuse-ld= flag wins
      val lldThenBfd = ltoCfg.withCompilerConfig(
        _.withLinkingOptions(Seq("-fuse-ld=lld", "-fuse-ld=bfd"))
      )
      expectBuildException(
        HelixLLVMConfig.isHelixPostOptStatepointEnabled(lldThenBfd, spEnv)
      )
      val bfdThenLld = ltoCfg.withCompilerConfig(
        _.withLinkingOptions(Seq("-fuse-ld=bfd", "-fuse-ld=lld"))
      )
      assertTrue(
        HelixLLVMConfig.isHelixPostOptStatepointEnabled(bfdThenLld, spEnv)
      )

      // Accepted lld variants and rejected non-lld/malformed flags
      for (
        flag <- Seq(
          "-fuse-ld=lld-16",
          "-fuse-ld=ld.lld",
          "-fuse-ld=/usr/bin/ld.lld",
          "-fuse-ld=/usr/bin/ld.lld-16"
        )
      ) {
        val variantCfg = ltoCfg.withCompilerConfig(
          _.withLinkingOptions(Seq(flag))
        )
        assertTrue(
          s"Expected $flag to be accepted as lld",
          HelixLLVMConfig.usesLldLinker(variantCfg)
        )
      }
      for (
        flag <- Seq(
          "-fuse-ld=gold",
          "-fuse-ld=mold",
          "-Wl,-fuse-ld=lld",
          "-L/foo/ld.lld",
          "-fuse-ld=/usr/bin/ld.lld/"
        )
      ) {
        val badCfg = ltoCfg.withCompilerConfig(
          _.withLinkingOptions(Seq(flag))
        )
        assertFalse(
          s"Expected $flag to be rejected as non-lld",
          HelixLLVMConfig.usesLldLinker(badCfg)
        )
      }

      // Compile-time -fpass-plugin= suppressed under LTO, kept for LTO.none
      implicit val nullAnalysis: ReachabilityAnalysis.Result = null
      for (lto <- Seq(LTO.thin, LTO.full)) {
        implicit val ltoIrCfg: Config = ltoCfg.withCompilerConfig(
          _.withLTO(lto)
        )
        assertEquals(Nil, HelixLLVMConfig.irLangOptions(ltoIrCfg, spEnv))
        assertFalse(
          LLVM
            .compileFlags("/src/app.ll", Nil, spEnv)
            .exists(_.startsWith("-fpass-plugin="))
        )
      }
      val noLtoIrCfg: Config = ltoCfg.withCompilerConfig(
        _.withLTO(LTO.None)
      )
      assertEquals(
        Seq(
          s"-fpass-plugin=$spAbs",
          "-mllvm",
          "-no-x86-call-frame-opt",
          "-mllvm",
          "-enable-implicit-null-checks"
        ),
        HelixLLVMConfig.irLangOptions(noLtoIrCfg, spEnv)
      )

      // Commix SCALANATIVE_PRECISE_STACK=1 + LTO: fail fast without lld,
      // emit link-time plugin flag (and suppress -fpass-plugin=) with lld.
      val psEnv = envOf(
        "SCALANATIVE_PRECISE_STACK" -> "1",
        "GC_HELIX_SP_PLUGIN" -> spAbs.toString
      )
      val commixLtoNoLld = config(
        _.withGC(GC.commix)
          .withLTO(LTO.thin)
          .withTargetTriple("x86_64-unknown-linux-gnu")
      )
      val psEx = expectBuildException(
        HelixLLVMConfig.isPreciseStackEnabled(commixLtoNoLld, psEnv)
      )
      assertTrue(psEx.getMessage.contains("LTO"))
      assertTrue(psEx.getMessage.contains("lld"))

      val commixLtoLld = commixLtoNoLld.withCompilerConfig(
        _.withLinkingOptions(Seq("-fuse-ld=lld"))
          .withBuildTarget(BuildTarget.Application)
      )
      assertEquals(
        Seq("-no-pie", s"-Wl,--load-pass-plugin=$spAbs"),
        LLVM.platformLinkFlags(commixLtoLld, psEnv)
      )
      assertEquals(Nil, HelixLLVMConfig.irLangOptions(commixLtoLld, psEnv))
    } finally {
      Files.deleteIfExists(spPlugin)
      Files.deleteIfExists(optPlugin)
    }
  }

  @Test def stackFrameFailsClosedOnMissingSourceDir(): Unit = {
    val c = helixLinux64()
    val env = envOf(
      "GC_HELIX_POST_OPT_SP" -> "1",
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

  @Test def programPlacesStatepointsWhereClangLoadsNoPlugin(): Unit = {
    val program = Files.createTempFile("sn-fake-sp-program-", ".exe")
    try {
      val path = program.toAbsolutePath.toString
      implicit val c: Config = helixLinux64()
      implicit val nullAnalysis: ReachabilityAnalysis.Result = null
      val precise = "GC_HELIX_POST_OPT_SP" -> "1"
      val plugin = "GC_HELIX_SP_PLUGIN" -> "/plugin.so"
      def uses(windows: Boolean, pairs: (String, String)*) =
        HelixLlvmPlugin.usesProgram(c, envOf(pairs: _*), windows)

      // By default only on Windows, and not with a plugin that was named.
      assertFalse(uses(windows = false, precise))
      assertTrue(uses(windows = true, precise))
      assertFalse(uses(windows = true))
      assertFalse(uses(windows = true, precise, plugin))
      assertFalse(uses(windows = true, precise, "GC_HELIX_SP_PROGRAM" -> "0"))
      assertTrue(uses(windows = false, precise, "GC_HELIX_SP_PROGRAM" -> "1"))

      val env = envOf(precise, "GC_HELIX_SP_PROGRAM" -> path)
      assertEquals(program.toAbsolutePath, HelixLlvmPlugin.resolveProgram(c, env))
      // clang runs none of the passes that the program has run.
      val flags = LLVM.compileFlags("/src/app.ll", Nil, env)
      assertFalse(flags.exists(_.startsWith("-fpass-plugin=")))
      assertTrue(flags.containsSlice(Seq("-Xclang", "-disable-llvm-passes")))
      assertFalse(
        LLVM.compileFlags("/src/a.c", Nil, env).contains("-disable-llvm-passes")
      )
      val command = LLVM.statepointProgramCommand(program, "in.ll", "out.bc", env)
      assertEquals(path, command.head)
      assertTrue(command.contains("--target=x86_64-unknown-linux-gnu"))
      assertTrue(
        command.containsSlice(
          Seq("-mllvm", HelixLLVMConfig.noX86CallFrameOpt)
        )
      )
      assertEquals(Seq("-O0", "in.ll", "-o", "out.bc"), command.takeRight(4))

      // Objects of another program are not reused.
      val key = HelixLLVMConfig.helixCompileCacheKey(c, env)
      assertNotEquals(key, HelixLLVMConfig.helixCompileCacheKey(c, envOf(precise)))
      Files.write(program, Array[Byte](1, 2, 3))
      assertNotEquals(key, HelixLLVMConfig.helixCompileCacheKey(c, env))

      // What clang would do in passes of its own is refused.
      for (option <- Seq("-fsanitize=address", "-fprofile-use=a", "-fpass-plugin=b"))
        expectBuildException(
          HelixLlvmPlugin.usesProgram(
            c.withCompilerConfig(_.withCompileOptions(Seq(option))),
            env
          )
        )
      expectBuildException(
        uses(windows = true, precise, "GC_HELIX_OPTIMIZER" -> "1")
      )
      // clang would have to write the table of the slots that references are in.
      val on32Bit = expectBuildException(
        HelixLlvmPlugin.usesProgram(
          c.withCompilerConfig(_.withTargetTriple("i686-unknown-linux-gnu")),
          env
        )
      )
      assertTrue(on32Bit.getMessage.contains("32-bit"))
    } finally Files.deleteIfExists(program)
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

  @Test def helixStatepointAppsAreCompiledForTheirAddress(): Unit = {
    implicit val analysis: ReachabilityAnalysis.Result = null
    val byDefault = envOf("GC_HELIX_POST_OPT_SP" -> "1")
    def helix(triple: String)(f: NativeConfig => NativeConfig) =
      config(c => f(c.withGC(GC.helix).withTargetTriple(triple)))
    def linuxWith(f: NativeConfig => NativeConfig) =
      helix("x86_64-unknown-linux-gnu")(f)
    val linux = linuxWith(identity)
    def flagsOf(c: Config, env: String => Option[String], file: String) =
      LLVM.compileFlags(file, Nil, env)(c, analysis)
    def noPie(c: Config, env: String => Option[String]) = {
      val Seq(ir, runtime) = Seq("/src/app.ll", "/src/a.c")
        .map(flagsOf(c, env, _).containsSlice(
          Seq("-fno-pie", "-fno-direct-access-external-data")
        ))
      assertEquals(ir, runtime)
      // Such code can only be linked in the same way.
      if (ir) assertTrue(LLVM.platformLinkFlags(c, env).contains("-no-pie"))
      ir
    }

    for (arch <- Seq("x86_64", "aarch64", "i686", "armv7"))
      assertTrue(
        arch,
        noPie(helix(s"$arch-unknown-linux-gnu")(identity), byDefault)
      )
    assertFalse(noPie(linux, envOf()))
    assertFalse(noPie(config(_.withGC(GC.immix)), byDefault))
    assertFalse(noPie(helix("arm64-apple-macosx11.0.0")(identity), byDefault))
    assertFalse(noPie(helix("x86_64-pc-windows-msvc")(identity), byDefault))
    Seq(BuildTarget.LibraryDynamic, BuildTarget.LibraryStatic).foreach {
      target =>
        assertFalse(noPie(linuxWith(_.withBuildTarget(target)), byDefault))
    }
    val pie = linuxWith(_.withLinkingOptions(Seq("-pie")))
    assertFalse(noPie(pie, byDefault))
    assertNotEquals(
      HelixLLVMConfig.helixCompileCacheKey(linux, byDefault),
      HelixLLVMConfig.helixCompileCacheKey(pie, byDefault)
    )
    assertFalse(
      noPie(linuxWith(_.withSanitizer(Sanitizer.AddressSanitizer)), byDefault)
    )
    // The last one wins in clang.
    val flags = flagsOf(
      linuxWith(_.withCompileOptions(Seq("-fPIC"))),
      byDefault,
      "/src/a.c"
    )
    assertTrue(flags.indexOf("-fPIC") > flags.indexOf("-fno-pie"))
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
  }
}
