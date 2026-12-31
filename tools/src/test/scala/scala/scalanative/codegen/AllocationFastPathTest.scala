package scala.scalanative.codegen

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.Files

import org.junit.Assert._
import org.junit.Assume._
import org.junit.Test

import scala.scalanative.build.{BuildTarget, Discover, GC, Mode, NativeConfig}

class AllocationFastPathTest extends CodeGenSpec {

  private def source(extra: String = "") = Map(
    "Main.scala" ->
      s"""|import scala.scalanative.unsafe._
          |// Stands for Continuations, which are linked with this define
          |@extern @define("__SCALANATIVE_DELIMCC_MULTISHOT")
          |object MultiShot {
          |  def handlersReset(): Unit = extern
          |}
          |final class P(val x: Int, val y: Int)
          |object OnceInit {
          |  @noinline def use(p: P): P = p
          |  var once = use(new P(1, 2))
          |}
          |object LoopInit {
          |  var last: P = null
          |  var i = 0
          |  while (i < 9) { last = OnceInit.use(new P(i, i)); i += 1 }
          |}
          |object Main {
          |  @noinline def fail(i: Int): P =
          |    if (i > 1) throw new IllegalArgumentException("i" + i)
          |    else new P(i, i)
          |  @noinline def obj(i: Int): AnyRef = new P(i, i)
          |  @noinline def ints(n: Int): Array[Int] = new Array[Int](n)
          |  @noinline def refs(): Array[AnyRef] = new Array[AnyRef](4)
          |  @noinline def strs(n: Int): Array[String] = new Array[String](n)
          |  def main(args: Array[String]): Unit = {
          |    println(obj(1)); println(ints(args.length).length); println(refs().length)
          |    println(strs(args.length).length)
          |    println(fail(args.length)); println(OnceInit.once); println(LoopInit.last)
          |    $extra
          |  }
          |}""".stripMargin
  )

  private def ir(
      setup: NativeConfig => NativeConfig,
      extra: String = ""
  ): String =
    codegen(
      entry = "Main",
      sources = source(extra),
      setupConfig = c =>
        setup(
          c.withMode(Mode.releaseFast)
            .withGC(GC.immix)
            .withMultithreading(true)
            .withTargetTriple("arm64-apple-macosx11.0.0")
        )
    ) {
      case (config, analysis, outfiles) =>
        compileOptions = AllocationFastPath
          .compileOptions(config.compilerConfig, analysis)
        threadLocalAddress = Discover.features
          .threadLocalAddress(config.compilerConfig)
          .isAvailable
        outfiles
          .map(p => new String(Files.readAllBytes(p), UTF_8))
          .mkString("\n")
    }

  @Test def coldAllocationsCallTheGC(): Unit = {
    val module = ir(_.withMultithreading(false))
    def fastPaths(name: String) = {
      val body = function(module, name)
      assertTrue(s"$name: $body", body.contains("scalanative_GC_alloc_small"))
      "@\"llvm.prefetch.p0\"".r.findAllIn(body).size
    }
    // Only the result, not the exception nor its message
    assertEquals(1, fastPaths("Main$D4fail"))
    assertEquals(0, fastPaths("OnceInit$RE"))
    assertEquals(1, fastPaths("LoopInit$RE"))
  }

  // Of the last `ir`, the layout the C runtime checks
  private var compileOptions: Seq[String] = Nil
  // Of the last `ir`, whether its clang has llvm.threadlocal.address
  private var threadLocalAddress = false

  private def function(ir: String, name: String): String = {
    val lines = ir.linesIterator.dropWhile(l =>
      !(l.startsWith("define ") && l.contains(name))
    )
    assertTrue(s"no definition of $name", lines.hasNext)
    lines.takeWhile(_ != "}").mkString("\n")
  }

  private val threadLocal =
    "@\"currentMutatorThread\" = external thread_local global ptr"
  private val mutatorThreadAddress =
    "@\"llvm.threadlocal.address.p0\"(ptr @\"currentMutatorThread\")"

  private val functions =
    Seq("Main$D3obj", "Main$D4ints", "Main$D4refs", "Main$D4strs")

  // The offset of `cls` from the base of the classes, at 4 bytes from the
  // object that the fast path returns
  private def assertStoresClass(body: String, cls: String): Unit = {
    def value(pattern: String) =
      s"(%\\S+) = $pattern".r
        .findFirstMatchIn(body)
        .getOrElse(throw new AssertionError(s"$pattern: $body"))
        .group(1)
    def quote(str: String) = java.util.regex.Pattern.quote(str)
    val address = value(quote(s"ptrtoint ptr $cls to i64"))
    val base = value(quote("ptrtoint ptr @\"__scalanative_class_base\" to i64"))
    val offset = value(quote(s"sub i64 $address, $base") + "\\b")
    val stored = value(quote(s"trunc i64 $offset to i32"))
    val field = s"store i32 ${quote(stored)}, ptr (%[^,\\s]+)".r
      .findFirstMatchIn(body)
      .getOrElse(throw new AssertionError(s"$cls is not stored: $body"))
      .group(1)
    val obj = s"${quote(field)} = getelementptr i8, ptr (%[^,\\s]+), i64 4\\b".r
      .findFirstMatchIn(body)
      .getOrElse(throw new AssertionError(s"$cls is not in a header: $body"))
      .group(1)
    val fast = value(quote(s"bitcast ptr $obj to ptr"))
    val result = value(s"phi ptr .*\\[${quote(fast)}, .*")
    assertTrue(body, body.contains(s"ret ptr $result"))
  }

  private def assertInline(module: String, mutatorThread: String): Unit = {
    for (name <- functions) {
      val body = function(module, name)
      assertTrue(name, body.contains(mutatorThread))
      assertTrue(name, body.contains("@\"llvm.prefetch.p0\""))
      assertTrue(name, body.contains("@\"llvm.expect.i1\""))
    }
    val obj = function(module, "Main$D3obj")
    assertTrue(obj, obj.contains("@\"scalanative_GC_alloc_small\"("))
    // Arrays call the GC, the wrapper only throws for a negative length
    val ints = function(module, "Main$D4ints")
    assertTrue(ints, ints.contains("@\"scalanative_GC_alloc_array\"("))
    assertTrue(ints, ints.contains("IntArray$"))
    val refs = function(module, "Main$D4refs")
    assertTrue(refs, refs.contains("@\"scalanative_GC_alloc_array\"("))
    assertFalse(refs, refs.contains("ObjectArray$"))
    val strs = function(module, "Main$D4strs")
    // The header stores the class passed to the GC, arrays of references other
    // than Object have one of their own
    assertEquals(
      3,
      Seq(ints, refs, strs)
        .map { body =>
          val cls = "@\"scalanative_GC_alloc_array\"\\(ptr ([^,]+),".r
            .findFirstMatchIn(body)
            .getOrElse(throw new AssertionError(body))
            .group(1)
          assertStoresClass(body, cls)
          cls
        }
        .distinct
        .size
    )
    assertTrue(compileOptions.contains("-DSCALANATIVE_INLINE_ALLOC"))
    assertTrue(
      compileOptions.contains("-DSCALANATIVE_INLINE_ALLOC_ALLOCATOR_CURSOR=8")
    )
  }

  @Test def singleThreadedUsesAGlobal(): Unit = {
    val module = ir(_.withMultithreading(false))
    assertFalse(module.contains(threadLocal))
    assertTrue(
      module.contains("@\"currentMutatorThread\" = external global ptr")
    )
    assertInline(module, "load ptr, ptr @\"currentMutatorThread\"")
  }

  @Test def multithreadedUsesTheThreadLocalAddress(): Unit = {
    val module = ir(identity)
    assumeTrue("clang without llvm.threadlocal.address", threadLocalAddress)
    assertTrue(module.contains(threadLocal))
    assertInline(module, mutatorThreadAddress)
    // The collector clears the allocator of a thread stopped at a poll
    for (name <- functions)
      assertTrue(name, function(module, name).contains("load atomic ptr, ptr"))
  }

  @Test def multithreadedWithoutThreadLocalAddressCallsTheGC(): Unit = {
    val module = ir(identity)
    assumeFalse("clang with llvm.threadlocal.address", threadLocalAddress)
    assertCallsOnly(module)
  }

  private def assertCallsOnly(module: String): Unit = {
    assertEquals(Nil, compileOptions)
    val calls = Seq(
      "@\"scalanative_GC_alloc_small\"(",
      "IntArray$D5alloc",
      "ObjectArray$D5allociL",
      "ObjectArray$D5allociR_"
    )
    for ((name, call) <- functions.zip(calls)) {
      val body = function(module, name)
      assertFalse(name, body.contains("@\"currentMutatorThread\""))
      assertTrue(s"$name: $body", body.contains(call))
    }
  }

  // Without multithreading the fast path needs no clang feature
  private def singleThreadedCallsOnly(
      setup: NativeConfig => NativeConfig
  ): Unit = assertCallsOnly(ir(c => setup(c.withMultithreading(false))))

  @Test def boehmCallsTheGC(): Unit = singleThreadedCallsOnly(
    _.withGC(GC.boehm)
  )

  @Test def debugCallsTheGC(): Unit = singleThreadedCallsOnly(
    _.withMode(Mode.debug)
  )

  // The fast path grows binaries
  @Test def releaseSizeCallsTheGC(): Unit =
    singleThreadedCallsOnly(_.withMode(Mode.releaseSize))

  @Test def gcAssertionsCallTheGC(): Unit = {
    singleThreadedCallsOnly(_.withCOptions(Seq("-DGC_ASSERTIONS")))
    singleThreadedCallsOnly(_.withCompileOptions(Seq("-D", "GC_ASSERTIONS")))
  }

  @Test def continuationsCallTheGC(): Unit = {
    val module = ir(identity, "MultiShot.handlersReset()")
    // Without it the fast path is off anyway
    assumeTrue("clang without llvm.threadlocal.address", threadLocalAddress)
    assertCallsOnly(module)
  }

  private def helixIr(
      setup: NativeConfig => NativeConfig,
      extra: String = ""
  ): String =
    ir(c => setup(c.withGC(GC.helix)), extra)

  private val helixThreadLocal =
    "@\"helixCurrentTlab_storage\" = external hidden thread_local global ptr"
  private val helixTlabAddress =
    "@\"llvm.threadlocal.address.p0\"(ptr @\"helixCurrentTlab_storage\")"

  private def assertHelixInline(module: String, tlabLoad: String): Unit = {
    for (name <- functions) {
      val body = function(module, name)
      assertTrue(name, body.contains(tlabLoad))
      assertTrue(name, body.contains("@\"llvm.prefetch.p0\""))
      assertTrue(name, body.contains("@\"llvm.expect.i1\""))
      // Helix inline TLAB needs zero per-object bitmap byte writes
      assertFalse(name, body.contains("store i8 2,"))
    }
    val obj = function(module, "Main$D3obj")
    assertTrue(
      obj,
      obj.contains("@\"scalanative_GC_helix_alloc_small_16\"(") ||
        obj.contains("@\"scalanative_GC_helix_alloc_small_24\"(") ||
        obj.contains("@\"scalanative_GC_helix_alloc_small_32\"(")
    )
    // Dynamic-length arrays fall back to 2-arg stride-specialized
    // scalanative_GC_helix_alloc_array_{4,8}; compile-time small arrays (<= 80B)
    // keep scalanative_GC_helix_alloc_small_array as slow path.
    val ints = function(module, "Main$D4ints")
    assertTrue(ints, ints.contains("@\"scalanative_GC_helix_alloc_array_4\"("))
    assertFalse(ints, ints.contains("@\"scalanative_GC_alloc_array\"("))
    assertTrue(ints, ints.contains("IntArray$"))
    assertTrue(ints, ints.contains("icmp ule i32"))
    val refs = function(module, "Main$D4refs")
    assertTrue(
      refs,
      refs.contains("@\"scalanative_GC_helix_alloc_small_array\"(")
    )
    assertFalse(refs, refs.contains("ObjectArray$"))
    val strs = function(module, "Main$D4strs")
    assertTrue(
      strs,
      strs.contains("@\"scalanative_GC_helix_alloc_array_4\"(") ||
        strs.contains("@\"scalanative_GC_helix_alloc_array_8\"(")
    )
    assertFalse(strs, strs.contains("@\"scalanative_GC_alloc_array\"("))
    // Helix allocator calls and hidden declarations carry noalias + nonnull + align
    assertTrue(
      s"Helix allocator calls must carry noalias nonnull align: $obj",
      obj.contains("call noalias nonnull align ")
    )
    assertTrue(
      "Helix allocator declarations must be hidden with noalias nonnull align",
      module.linesIterator.exists(l =>
        l.startsWith("declare hidden noalias nonnull align ") &&
          l.contains("@\"scalanative_GC_helix_alloc_")
      )
    )
    assertTrue(compileOptions.contains("-DSCALANATIVE_HELIX_INLINE_ALLOC"))
    assertTrue(
      compileOptions.contains("-DSCALANATIVE_HELIX_INLINE_ALLOC_CURSOR=0")
    )
    assertTrue(
      compileOptions.contains("-DSCALANATIVE_HELIX_INLINE_ALLOC_LIMIT=8")
    )
  }

  @Test def helixSingleThreadedUsesTlabGlobal(): Unit = {
    val module = helixIr(_.withMultithreading(false))
    assertFalse(module.contains(helixThreadLocal))
    assertTrue(
      module.contains(
        "@\"helixCurrentTlab_storage\" = external hidden global ptr"
      )
    )
    assertHelixInline(module, "load ptr, ptr @\"helixCurrentTlab_storage\"")
  }

  @Test def helixMultithreadedUsesTlabThreadLocalAddress(): Unit = {
    val module = helixIr(identity)
    assumeTrue("clang without llvm.threadlocal.address", threadLocalAddress)
    assertTrue(module.contains(helixThreadLocal))
    assertHelixInline(module, helixTlabAddress)
    for (name <- functions) {
      val body = function(module, name)
      assertTrue(name, body.contains("load atomic ptr, ptr"))
      assertTrue(name, body.contains("store atomic ptr "))
    }
  }

  @Test def helixCompressedAndWideRefsStrideAndAlignment(): Unit = {
    val shift4Module = helixIr(
      _.withMultithreading(false)
        .withGarbageCollectorConfig(
          _.withMaxHeapSize(scala.scalanative.build.MemorySize.gb(48))
        )
    )
    assertHelixInline(
      shift4Module,
      "load ptr, ptr @\"helixCurrentTlab_storage\""
    )
    assertTrue(
      s"shift=4 compressed refs must pass alignment=16: $compileOptions",
      compileOptions.contains("-DSCALANATIVE_HELIX_INLINE_ALLOC_ALIGNMENT=16")
    )
    val shift4Strs = function(shift4Module, "Main$D4strs")
    assertTrue(
      s"compressed ObjectArray must store stride 4: $shift4Strs",
      shift4Strs.contains("store i32 4, ptr")
    )
    assertTrue(
      s"compressed ObjectArray slow path must call stride-4 allocator with align 16: $shift4Strs",
      shift4Strs.contains("@\"scalanative_GC_helix_alloc_array_4\"") &&
        shift4Strs.contains("align 16")
    )

    val wideModule = helixIr(
      _.withMultithreading(false)
        .withGarbageCollectorConfig(_.withCompressedReferences(false))
    )
    assertHelixInline(wideModule, "load ptr, ptr @\"helixCurrentTlab_storage\"")
    assertTrue(
      s"wide refs must pass alignment=8: $compileOptions",
      compileOptions.contains("-DSCALANATIVE_HELIX_INLINE_ALLOC_ALIGNMENT=8")
    )
    val wideStrs = function(wideModule, "Main$D4strs")
    assertTrue(
      s"wide ObjectArray must store stride 8: $wideStrs",
      wideStrs.contains("store i32 8, ptr")
    )
    assertTrue(
      s"wide ObjectArray slow path must call stride-8 allocator with align 8: $wideStrs",
      wideStrs.contains("@\"scalanative_GC_helix_alloc_array_8\"") &&
        wideStrs.contains("align 8")
    )
  }

  @Test def helixColdAndSpecialAllocationsKeepCalls(): Unit = {
    val module = helixIr(_.withMultithreading(false))
    def fastPaths(name: String) =
      "@\"llvm.prefetch.p0\"".r.findAllIn(function(module, name)).size
    assertEquals(1, fastPaths("Main$D4fail"))
    assertEquals(0, fastPaths("OnceInit$RE"))
    assertEquals(1, fastPaths("LoopInit$RE"))

    val debugMod = helixIr(_.withMultithreading(false).withMode(Mode.debug))
    assertEquals(Nil, compileOptions)
    assertFalse(debugMod.contains("helixCurrentTlab_storage"))

    val sizeMod = helixIr(
      _.withMultithreading(false).withMode(Mode.releaseSize)
    )
    assertEquals(Nil, compileOptions)
    assertFalse(sizeMod.contains("helixCurrentTlab_storage"))

    val contMod = helixIr(identity, "MultiShot.handlersReset()")
    assumeTrue("clang without llvm.threadlocal.address", threadLocalAddress)
    assertEquals(Nil, compileOptions)
    assertFalse(contMod.contains("helixCurrentTlab_storage"))
    val contInts = function(contMod, "Main$D4ints")
    val contStrs = function(contMod, "Main$D4strs")
    assertTrue(
      s"Continuation mode dynamic arrays must call stride-specialized Helix allocator directly: $contInts",
      contInts.contains("@\"scalanative_GC_helix_alloc_array_4\"(")
    )
    assertTrue(
      s"Continuation mode ObjectArray must call stride-specialized Helix allocator directly: $contStrs",
      contStrs.contains("@\"scalanative_GC_helix_alloc_array_4\"(") ||
        contStrs.contains("@\"scalanative_GC_helix_alloc_array_8\"(")
    )
  }

  // Size has the width of Int there, so extending a length to it is no cast
  @Test def helixArraysAndDeclarationsOn32Bit(): Unit =
    for (mode <- Seq(Mode.debug, Mode.releaseFast)) {
      val module = helixIr(
        _.withMultithreading(false)
          .withMode(mode)
          .withTargetTriple("i686-unknown-linux-gnu")
      )
      val ints = function(module, "Main$D4ints")
      assertFalse(ints, ints.contains("zext i32"))
      if (mode == Mode.releaseFast)
        assertTrue(ints, ints.contains("scalanative_GC_helix_alloc"))
      // Hidden and not in the runtime there, which the linker refuses
      assertFalse(module.contains("compress_offheap"))
    }

  @Test def helixBoxedPtrNeverUsesInlineTlab(): Unit = {
    val module = codegen(
      entry = "Main",
      sources = Map(
        "Main.scala" ->
          """|import scala.scalanative.unsafe._
             |object Main {
             |  @noinline def boxPtr(): AnyRef = {
             |    val x: Ptr[Byte] = stackalloc[Byte](1)
             |    x.asInstanceOf[AnyRef]
             |  }
             |  @noinline def litArr(a: Int, b: Int): Array[Int] =
             |    Array(a, 0, b, 42)
             |  def main(args: Array[String]): Unit = {
             |    println(boxPtr())
             |    println(litArr(args.length, 7).length)
             |  }
             |}""".stripMargin
      ),
      setupConfig = c =>
        c.withMode(Mode.releaseFast)
          .withGC(GC.helix)
          .withMultithreading(false)
          .withTargetTriple("arm64-apple-macosx11.0.0")
    ) {
      case (_, _, outfiles) =>
        outfiles
          .map(p => new String(Files.readAllBytes(p), UTF_8))
          .mkString("\n")
    }
    val boxBody = function(module, "Main$D6boxPtr")
    assertTrue(
      s"BoxedPtr must use dedicated raw_ptr_box allocator: $boxBody",
      boxBody.contains("@\"scalanative_GC_helix_alloc_raw_ptr_box\"(") ||
        boxBody.contains("Boxes$D8boxToPtr")
    )
    assertFalse(
      s"BoxedPtr must NEVER allocate inline from Young TLAB: $boxBody",
      boxBody.contains("helixCurrentTlab_storage")
    )
    val litBody = function(module, "Main$D6litArr")
    assertTrue(
      s"Small ArrayValue literal must inline TLAB bump under Helix: $litBody",
      litBody.contains("@\"helixCurrentTlab_storage\"") &&
        litBody.contains("@\"llvm.prefetch.p0\"") &&
        litBody.contains("@\"scalanative_GC_helix_alloc_small_array\"(")
    )
  }

  @Test def helixInlineLeafArrayThresholdRoutesLargeBuffersToYoungLeaf()
      : Unit = {
    val module = codegen(
      entry = "Main",
      sources = Map(
        "Main.scala" ->
          """|object Main {
             |  @noinline def smallBytes(): Array[Byte] = new Array[Byte](128)
             |  @noinline def largeBytes(): Array[Byte] = new Array[Byte](1024)
             |  @noinline def dynBytes(n: Int): Array[Byte] = new Array[Byte](n)
             |  def main(args: Array[String]): Unit = {
             |    println(smallBytes().length)
             |    println(largeBytes().length)
             |    println(dynBytes(args.length).length)
             |  }
             |}""".stripMargin
      ),
      setupConfig = c =>
        c.withMode(Mode.releaseFast)
          .withGC(GC.helix)
          .withMultithreading(false)
          .withTargetTriple("arm64-apple-macosx11.0.0")
    ) {
      case (_, _, outfiles) =>
        outfiles
          .map(p => new String(Files.readAllBytes(p), UTF_8))
          .mkString("\n")
    }
    val smallBody = function(module, "Main$D10smallBytes")
    assertTrue(
      s"Small <= 512B ByteArray should inline TLAB bump under Helix: $smallBody",
      smallBody.contains("@\"helixCurrentTlab_storage\"")
    )
    val largeBody = function(module, "Main$D10largeBytes")
    assertFalse(
      s"Large >= 512B ByteArray must bypass mixed inline TLAB so it routes to YOUNG_LEAF: $largeBody",
      largeBody.contains("@\"helixCurrentTlab_storage\"")
    )
    assertTrue(
      s"Large >= 512B ByteArray must call stride-1 Helix allocator: $largeBody",
      largeBody.contains("@\"scalanative_GC_helix_alloc_array_1\"(")
    )
    val dynBody = function(module, "Main$D8dynBytes")
    assertTrue(
      s"Dynamic ByteArray inline fast path must call stride-1 Helix allocator: $dynBody",
      dynBody.contains("@\"scalanative_GC_helix_alloc_array_1\"(")
    )
    assertTrue(
      s"Dynamic ByteArray inline fast path must guard at <= 512B leaf threshold (maxLen <= 488/496): $dynBody",
      dynBody.contains("icmp ule i32") &&
        (dynBody.contains(", 488") || dynBody.contains(", 496") ||
        dynBody.contains(", 480"))
    )
  }

  @Test def helixInlineAllocEndToEndNativeExecution(): Unit = {
    import scala.concurrent.{Await, duration}
    import scala.scalanative.build.BuildThreads.Implicits.global
    import scala.scalanative.build.{Build, IO}
    import scala.scalanative.util.Scope

    val src =
      """|import scala.scalanative.unsafe._
         |final class SmallNode(val a: Int, val next: AnyRef)
         |final class MediumNode(
         |  val a0: Long, val a1: Long, val a2: Long, val a3: Long,
         |  val a4: Long, val a5: Long, val a6: Long, val a7: Long,
         |  val a8: Long, val a9: Long, val ref0: AnyRef, val ref1: AnyRef
         |)
         |object Main {
         |  @noinline def mkSmall(i: Int, ref: AnyRef): SmallNode = new SmallNode(i, ref)
         |  @noinline def mkMed(i: Long, r: AnyRef): MediumNode =
         |    new MediumNode(i, i + 1, i + 2, i + 3, i + 4, i + 5, i + 6, i + 7, i + 8, i + 9, r, null)
         |  @noinline def mkLitInt(a: Int, b: Int): Array[Int] = Array(a, 0, b, 42)
         |  @noinline def mkLitRef(s: String): Array[String] = Array(s, null, s)
         |  @noinline def mkDynInt(n: Int): Array[Int] = new Array[Int](n)
         |  @noinline def mkDynStr(n: Int): Array[String] = new Array[String](n)
         |  @noinline def mkDynAny(n: Int): Array[AnyRef] = new Array[AnyRef](n)
         |  @noinline def mkConstStr2(s: String): Array[String] = {
         |    val a = new Array[String](2)
         |    a(0) = s
         |    a
         |  }
         |  @noinline def mkBoxPtr(): AnyRef = {
         |    val p = stackalloc[Byte](4)
         |    !p = 99.toByte
         |    p.asInstanceOf[AnyRef]
         |  }
         |  def main(args: Array[String]): Unit = {
         |    // Negative length checks must still throw NegativeArraySizeException
         |    var negCaught = 0
         |    try { mkDynInt(-1) } catch { case _: NegativeArraySizeException => negCaught += 1 }
         |    try { mkDynStr(-5) } catch { case _: NegativeArraySizeException => negCaught += 1 }
         |    try { mkDynAny(-3) } catch { case _: NegativeArraySizeException => negCaught += 1 }
         |    assert(negCaught == 3, s"negCaught=$negCaught")
         |
         |    val threads = new Array[Thread](4)
         |    val ok = new Array[Int](4)
         |    var t = 0
         |    while (t < 4) {
         |      val tid = t
         |      threads(t) = new Thread(() => {
         |        val ring = new Array[AnyRef](512)
         |        val sizes = Array(0, 1, 7, 16, 64, 512, 2048, 4096)
         |        var acc = 0L
         |        var i = 0
         |        while (i < 60000) {
         |          val tag = "s" + (i & 31)
         |          val sn = mkSmall(i, tag)
         |          val mn = mkMed(i.toLong, sn)
         |          val li = mkLitInt(i, tid)
         |          val lr = mkLitRef(tag)
         |          val c2 = mkConstStr2(tag)
         |          val len = sizes(i & 7)
         |          val di = mkDynInt(len)
         |          val ds = mkDynStr(len & 63)
         |          val da = mkDynAny(len & 31)
         |          if (len > 0) di(len - 1) = i
         |          if (ds.length > 0) ds(ds.length - 1) = tag
         |          if (da.length > 0) da(0) = mn
         |          assert(li(0) == i && li(1) == 0 && li(2) == tid && li(3) == 42)
         |          assert(lr(0) == tag && lr(1) == null && lr(2) == tag)
         |          assert(c2(0) == tag && c2(1) == null)
         |          assert(mn.a9 == i.toLong + 9L && mn.ref0 == sn && mn.ref1 == null)
         |          ring(i & 511) = if ((i & 1) == 0) mn else da
         |          if ((i & 4095) == 0) {
         |            val bp = mkBoxPtr()
         |            assert(bp != null)
         |          }
         |          acc += sn.a + li(3) + di.length
         |          i += 1
         |        }
         |        if (tid == 0) System.gc()
         |        assert(acc != 0L)
         |        ok(tid) = 1
         |      })
         |      threads(t).start()
         |      t += 1
         |    }
         |    t = 0
         |    while (t < 4) {
         |      threads(t).join()
         |      assert(ok(t) == 1, s"thread $t failed")
         |      t += 1
         |    }
         |    println("HELIX_INLINE_E2E_PASS")
         |  }
         |}""".stripMargin

    for (compressed <- Seq(true, false)) {
      val outDir = Files.createTempDirectory(s"helix-inline-e2e-$compressed")
      try {
        Scope { implicit in =>
          scala.scalanative.NIRCompiler.getCompiler(outDir).compile(src)
          val classpath =
            scala.scalanative.buildinfo.ScalaNativeBuildInfo.nativeRuntimeClasspath
              .split(java.io.File.pathSeparator)
              .map(java.nio.file.Paths.get(_))
              .toSeq :+ outDir
          val nativeConfig = NativeConfig.empty
            .withClang(Discover.clang())
            .withClangPP(Discover.clangpp())
            .withCompileOptions(Discover.compileOptions())
            .withLinkingOptions(Discover.linkingOptions())
            .withGC(GC.helix)
            .withMode(Mode.releaseFast)
            .withMultithreading(true)
            .withOptimize(true)
            .withBaseName("out")
            .withEmitTextualIR(true)
            .withSourceLevelDebuggingConfig(_.disableAll)
            .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
          val config = scala.scalanative.build.Config.empty
            .withBaseDir(outDir)
            .withModuleName("out")
            .withClassPath(classpath)
            .withMainClass(Some("Main"))
            .withCompilerConfig(nativeConfig)
            .withLogger(scala.scalanative.build.Logger.nullLogger)
          val bin = Await.result(Build.build(config), duration.Duration.Inf)
          // Verify inline allocation actually fired in the generated IR
          val llFiles = Files
            .walk(outDir)
            .filter(p => p.toString.endsWith(".ll"))
            .toArray
            .map(_.asInstanceOf[java.nio.file.Path])
          val anyInline = llFiles.exists { p =>
            new String(Files.readAllBytes(p), UTF_8)
              .contains("helixCurrentTlab_storage")
          }
          assertTrue(
            s"Expected helixCurrentTlab_storage in generated IR (compressed=$compressed)",
            anyInline
          )
          val pb = new ProcessBuilder(bin.toAbsolutePath.toString)
          pb.environment().put("GC_MAXIMUM_HEAP_SIZE", "16M")
          pb.redirectErrorStream(true)
          val proc = pb.start()
          val out = new String(proc.getInputStream.readAllBytes(), UTF_8)
          val rc = proc.waitFor()
          assertEquals(
            s"Native binary failed (compressed=$compressed, rc=$rc):\n$out",
            0,
            rc
          )
          assertTrue(
            s"Missing HELIX_INLINE_E2E_PASS (compressed=$compressed):\n$out",
            out.contains("HELIX_INLINE_E2E_PASS")
          )
        }
      } finally IO.deleteRecursive(outDir)
    }
  }

  @Test def helixInlineTlabUsesLocalExecOnlyForElfApplication(): Unit = {
    def declFor(triple: String, target: BuildTarget): String = {
      val module = helixIr(
        _.withTargetTriple(triple).withBuildTarget(target)
      )
      assumeTrue("clang without llvm.threadlocal.address", threadLocalAddress)
      module.linesIterator
        .find(_.contains("@\"helixCurrentTlab_storage\" = external"))
        .getOrElse(
          throw new AssertionError(
            s"Missing helixCurrentTlab_storage declaration for $triple ($target)"
          )
        )
    }

    // Positive: ELF main executables emit explicit `thread_local(localexec)` so
    // inline TLAB loads avoid GOT / `__tls_get_addr` across Clang versions.
    for (triple <- Seq(
          "x86_64-unknown-linux-gnu",
          "aarch64-unknown-linux-gnu",
          "x86_64-unknown-linux-musl",
          "x86_64-unknown-freebsd14.0",
          "x86_64-unknown-openbsd7.5",
          "x86_64-unknown-netbsd10.0"
        )) {
      val decl = declFor(triple, BuildTarget.application)
      assertEquals(
        s"Expected localexec TLS for ELF application $triple",
        "@\"helixCurrentTlab_storage\" = external hidden thread_local(localexec) global ptr",
        decl
      )
    }

    // Negative: dynamic/static libraries (may be linked into a DSO) and
    // non-ELF / Android (`emulated-tls`) targets MUST keep `GeneralDynamic`.
    for ((triple, target) <- Seq(
          ("x86_64-unknown-linux-gnu", BuildTarget.libraryDynamic),
          ("x86_64-unknown-linux-gnu", BuildTarget.libraryStatic),
          ("aarch64-unknown-linux-gnu", BuildTarget.libraryDynamic),
          ("aarch64-unknown-linux-android", BuildTarget.application),
          ("arm64-apple-macosx14.0.0", BuildTarget.application),
          ("x86_64-pc-windows-msvc", BuildTarget.application)
        )) {
      val decl = declFor(triple, target)
      assertEquals(
        s"Expected general-dynamic TLS for $triple ($target)",
        "@\"helixCurrentTlab_storage\" = external hidden thread_local global ptr",
        decl
      )
    }
  }
}
