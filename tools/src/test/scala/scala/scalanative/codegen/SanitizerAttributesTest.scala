package scala.scalanative.codegen

import java.nio.file.{Files, Path}

import scala.sys.process._

import org.junit.Assert._
import org.junit.{Assume, Test}

import scala.scalanative.build.{GC, NativeConfig, Sanitizer}
import scala.scalanative.codegen.llvm.ir.BitcodeWriterTest

/** Verifies that LLVM sanitizer function attributes (`sanitize_thread`,
 *  `sanitize_address`) are emitted on generated Scala function definitions (and
 *  omitted from declarations and raw static pointer-list section readers) in
 *  both textual IR and LLVM bitcode so clang `-fsanitize=*` instruments
 *  generated Scala definitions end to end without synthesizing
 *  `@__gcc_personality_v0`.
 */
class SanitizerAttributesTest extends CodeGenSpec {

  private val source = Map(
    "Main.scala" ->
      """|import scala.scalanative.unsafe._
         |
         |object Main {
         |  @noinline def touch(p: Ptr[Byte]): Byte = !p
         |  @noinline def bump(arr: Array[Int], i: Int): Int = {
         |    val buf = stackalloc[Byte](64)
         |    !buf = i.toByte
         |    val b = touch(buf)
         |    val v = arr(i) + b.toInt
         |    arr(i) = v
         |    v
         |  }
         |  def main(args: Array[String]): Unit = {
         |    val a = new Array[Int](4)
         |    println(bump(a, 0))
         |  }
         |}""".stripMargin
  )

  private def withSanitizerOpt(
      cfg: NativeConfig,
      sanitizer: Option[Sanitizer],
      gc: GC = GC.default
  ): NativeConfig = {
    val base = cfg.withGC(gc)
    sanitizer.fold(base)(base.withSanitizer)
  }

  private def collectTextualIRFiles(
      sanitizer: Option[Sanitizer],
      gc: GC = GC.default
  ): Seq[String] =
    codegen(
      entry = "Main",
      sources = source,
      setupConfig = withSanitizerOpt(_, sanitizer, gc)
    ) {
      case (_, _, outfiles) =>
        outfiles.map(p => new String(Files.readAllBytes(p)))
    }

  private def attributeGroups(ir: String): Map[String, String] =
    ir.linesIterator.collect {
      case line if line.startsWith("attributes #") =>
        val eqIdx = line.indexOf('=')
        val id = line.substring("attributes ".length, eqIdx).trim
        id -> line.substring(eqIdx + 1).trim
    }.toMap

  private def attrPattern(attr: String) = ("""\b""" + attr + """\b""").r

  private def groupRefsAfterParams(
      line: String,
      endChar: Option[Char]
  ): Seq[String] = {
    val closeParen = line.lastIndexOf(')')
    if (closeParen < 0) Seq.empty
    else {
      val endIdx = endChar
        .map(c => line.indexOf(c, closeParen))
        .filter(_ >= 0)
        .getOrElse(line.length)
      val tail = line.substring(closeParen + 1, endIdx)
      """#(\d+)\b""".r.findAllMatchIn(tail).map(m => s"#${m.group(1)}").toSeq
    }
  }

  private def assertDefinedHasAttrOnlyInModule(
      ir: String,
      expectedAttr: String,
      forbiddenAttr: String
  ): (Int, Int) = {
    val expectedRe = attrPattern(expectedAttr)
    val forbiddenRe = attrPattern(forbiddenAttr)
    val groups = attributeGroups(ir)
    assertFalse(
      s"Unexpected $forbiddenAttr in IR attribute groups",
      groups.values.exists(forbiddenRe.findFirstIn(_).isDefined)
    )

    val defineLines = ir.linesIterator.filter(_.startsWith("define ")).toSeq
    for (line <- defineLines) {
      assertFalse(
        s"Unexpected $forbiddenAttr on define: $line",
        forbiddenRe.findFirstIn(line).isDefined
      )
      val hasInline = expectedRe.findFirstIn(line).isDefined
      val hasGroup = groupRefsAfterParams(line, Some('{')).exists { gid =>
        expectedRe.findFirstIn(groups.getOrElse(gid, "")).isDefined
      }
      val isAsanExcluded =
        expectedAttr == "sanitize_address" && (
          line.contains("scala.scalanative.runtime.LinkedClasses$D4find") ||
          (line.contains("scala.scalanative.runtime.ArrayClasses$") &&
          (line.contains("classes$lzyINIT") ||
          line.contains("classes$lzycompute"))) ||
          (line.contains("java.lang.InternedStrings$") &&
          (line.contains("literals$lzyINIT") ||
          line.contains("literals$lzycompute"))) ||
          line.contains(
            "scala.scalanative.runtime.javalib.Proxy$D17stringListSection"
          )
        )
      if (isAsanExcluded) {
        assertFalse(
          s"Expected static-section reader to omit sanitize_address: $line",
          hasInline || hasGroup
        )
      } else {
        assertTrue(
          s"Expected $expectedAttr (inline or via attribute group) on define: $line",
          hasInline || hasGroup
        )
      }
    }

    val declareLines = ir.linesIterator.filter(_.startsWith("declare ")).toSeq
    for (line <- declareLines) {
      assertFalse(
        s"Declaration must not carry inline $expectedAttr: $line",
        expectedRe.findFirstIn(line).isDefined
      )
      for (gid <- groupRefsAfterParams(line, None)) {
        val body = groups.getOrElse(gid, "")
        assertFalse(
          s"Declaration must not carry $expectedAttr via group $gid ($body): $line",
          expectedRe.findFirstIn(body).isDefined
        )
      }
    }
    (defineLines.size, declareLines.size)
  }

  private def isMainBumpDefine(line: String): Boolean =
    line.startsWith("define ") && line.contains("Main") && line.contains(
      "D4bump"
    )

  private def extractMainBumpBody(ir: String): String = {
    val lines = ir.linesIterator.toVector
    val start = lines.indexWhere(isMainBumpDefine)
    assertTrue("Expected Main.bump definition in IR", start >= 0)
    val end = lines.indexWhere(_ == "}", start)
    assertTrue("Expected closing brace for Main.bump", end > start)
    lines.slice(start, end + 1).mkString("\n")
  }

  private def findBumpBitcode(outfiles: Seq[Path]): Path =
    outfiles
      .find(p =>
        BitcodeWriterTest.disassemble(p).linesIterator.exists(isMainBumpDefine)
      )
      .getOrElse {
        fail(
          s"Could not locate bitcode partition defining Main.bump among: $outfiles"
        )
        outfiles.head
      }

  private def runClangOptIR(
      bc: Path,
      extraFlags: Seq[String],
      outName: String
  ): String = {
    val clang = BitcodeWriterTest.clang.get
    val outLl = bc.resolveSibling(outName)
    val err = new StringBuilder
    val cmd = Seq(clang, "-S", "-emit-llvm", "-O1", "-Wno-override-module") ++
      extraFlags ++ Seq("-x", "ir", bc.toString, "-o", outLl.toString)
    val rc = cmd.!(ProcessLogger(_ => (), e => err.append(e).append('\n')))
    assertEquals(s"clang ${extraFlags.mkString(" ")} failed:\n$err", 0, rc)
    new String(Files.readAllBytes(outLl))
  }

  @Test def emitsSanitizeThreadOnDefinedFunctions(): Unit = {
    for (gc <- Seq(GC.default, GC.helix)) {
      val modules = collectTextualIRFiles(Some(Sanitizer.ThreadSanitizer), gc)
      val (defs, decls) = modules
        .map(
          assertDefinedHasAttrOnlyInModule(
            _,
            "sanitize_thread",
            "sanitize_address"
          )
        )
        .foldLeft((0, 0)) { case ((d1, c1), (d2, c2)) => (d1 + d2, c1 + c2) }
      assertTrue(s"Expected defined functions for $gc", defs > 0)
      assertTrue(s"Expected declarations checked for $gc", decls > 0)
    }
  }

  @Test def emitsSanitizeAddressOnDefinedFunctions(): Unit = {
    val modules = collectTextualIRFiles(Some(Sanitizer.AddressSanitizer))
    val (defs, decls) = modules
      .map(
        assertDefinedHasAttrOnlyInModule(
          _,
          "sanitize_address",
          "sanitize_thread"
        )
      )
      .foldLeft((0, 0)) { case ((d1, c1), (d2, c2)) => (d1 + d2, c1 + c2) }
    assertTrue("Expected defined functions", defs > 0)
    assertTrue("Expected declarations checked", decls > 0)
  }

  @Test def omitsSanitizeAddressOnAllStaticListSectionReaders(): Unit = {
    val sectionSources = Map(
      "Main.scala" ->
        """|object Main {
           |  final class Item(val x: Int)
           |  def main(args: Array[String]): Unit = {
           |    val c = Class.forName("Main$Item")
           |    val ac = Class.forName("[LMain$Item;")
           |    val s = ("probe-" + args.length).intern()
           |    println(c.getName + ac.getName + s)
           |  }
           |}""".stripMargin
    )
    val modules = codegen(
      entry = "Main",
      sources = sectionSources,
      setupConfig = _.withSanitizer(Sanitizer.AddressSanitizer)
    ) {
      case (_, _, outfiles) =>
        outfiles.map(p => new String(Files.readAllBytes(p)))
    }
    var sawLinkedClassesFind = false
    var sawArrayClassesInit = false
    var sawInternedStringsInit = false
    for (ir <- modules) {
      assertDefinedHasAttrOnlyInModule(
        ir,
        "sanitize_address",
        "sanitize_thread"
      )
      for (line <- ir.linesIterator if line.startsWith("define ")) {
        if (line.contains("scala.scalanative.runtime.LinkedClasses$D4find"))
          sawLinkedClassesFind = true
        if (line.contains("scala.scalanative.runtime.ArrayClasses$") &&
            (line.contains("classes$lzyINIT") ||
            line.contains("classes$lzycompute")))
          sawArrayClassesInit = true
        if (line.contains("java.lang.InternedStrings$") &&
            (line.contains("literals$lzyINIT") ||
            line.contains("literals$lzycompute")))
          sawInternedStringsInit = true
      }
    }
    assertTrue("Expected LinkedClasses.find definition", sawLinkedClassesFind)
    assertTrue(
      "Expected ArrayClasses.classes lazy initializer definition",
      sawArrayClassesInit
    )
    assertTrue(
      "Expected InternedStrings.literals lazy initializer definition",
      sawInternedStringsInit
    )
  }

  @Test def emitsNoFunctionSanitizerAttrForUbsanOrNone(): Unit = {
    // UBSan is frontend-inserted instrumentation; LLVM has no `sanitize_undefined`
    // IR function attribute, so neither None nor UBSan should emit sanitizer attrs.
    val tsanRe = attrPattern("sanitize_thread")
    val asanRe = attrPattern("sanitize_address")
    for (san <- Seq(None, Some(Sanitizer.UndefinedBehaviourSanitizer))) {
      val ir = collectTextualIRFiles(san).mkString("\n")
      assertFalse(
        s"Unexpected sanitize_thread for $san",
        tsanRe.findFirstIn(ir).isDefined
      )
      assertFalse(
        s"Unexpected sanitize_address for $san",
        asanRe.findFirstIn(ir).isDefined
      )
    }
  }

  @Test def emitsValidBitcodeWithSanitizers(): Unit = {
    Assume.assumeTrue("clang not found", BitcodeWriterTest.clang.isDefined)
    for ((san, expectedAttr, forbiddenAttr) <- Seq(
          (Sanitizer.ThreadSanitizer, "sanitize_thread", "sanitize_address"),
          (Sanitizer.AddressSanitizer, "sanitize_address", "sanitize_thread")
        )) {
      codegen(
        entry = "Main",
        sources = source,
        setupConfig = _.withSanitizer(san).withEmitTextualIR(false)
      ) {
        case (_, _, outfiles) =>
          assertTrue(s"Expected .bc outputs for $san", outfiles.nonEmpty)
          var totalDefines = 0
          var totalDeclares = 0
          for (p <- outfiles) {
            val bytes = Files.readAllBytes(p)
            assertTrue(
              s"Non-empty bitcode file expected: $p",
              bytes.length >= 4
            )
            assertEquals('B'.toByte, bytes(0))
            assertEquals('C'.toByte, bytes(1))
            assertEquals(0xc0.toByte, bytes(2))
            assertEquals(0xde.toByte, bytes(3))
            val dis = BitcodeWriterTest.disassemble(p)
            val (d, c) =
              assertDefinedHasAttrOnlyInModule(dis, expectedAttr, forbiddenAttr)
            totalDefines += d
            totalDeclares += c
          }
          assertTrue(
            s"Expected defined functions in bitcode for $san",
            totalDefines > 0
          )
          assertTrue(
            s"Expected declarations in bitcode for $san",
            totalDeclares > 0
          )
      }
    }
  }

  @Test def clangInstrumentsMainBumpOnlyWithSanitizeThreadAttrAndNoGccPersonality()
      : Unit = {
    Assume.assumeTrue("clang not found", BitcodeWriterTest.clang.isDefined)

    // Negative control: without `sanitize_thread` on Scala `define`s, clang -fsanitize=thread
    // skips all plain (non-atomic) loads and stores in Main.bump (zero __tsan_read/__tsan_write).
    codegen(
      entry = "Main",
      sources = source,
      setupConfig = _.withGC(GC.helix).withEmitTextualIR(false)
    ) {
      case (_, _, outfiles) =>
        val bumpBc = findBumpBitcode(outfiles)
        val ir = runClangOptIR(bumpBc, Seq("-fsanitize=thread"), "tsan_neg.ll")
        val body = extractMainBumpBody(ir)
        assertFalse(
          s"Unexpected __tsan_read without sanitize_thread:\n$body",
          body.contains("__tsan_read")
        )
        assertFalse(
          s"Unexpected __tsan_write without sanitize_thread:\n$body",
          body.contains("__tsan_write")
        )
    }

    // Positive check: with Sanitizer.ThreadSanitizer, Main.bump gets full TSan
    // instrumentation on plain heap loads/stores AND reuses Scala Native's
    // personality (zero __gcc_personality_v0).
    codegen(
      entry = "Main",
      sources = source,
      setupConfig = _.withGC(GC.helix)
        .withSanitizer(Sanitizer.ThreadSanitizer)
        .withEmitTextualIR(false)
    ) {
      case (_, _, outfiles) =>
        val bumpBc = findBumpBitcode(outfiles)
        val ir = runClangOptIR(bumpBc, Seq("-fsanitize=thread"), "tsan_pos.ll")
        val body = extractMainBumpBody(ir)
        assertTrue(
          s"Expected __tsan_func_entry in Main.bump:\n$body",
          body.contains("__tsan_func_entry")
        )
        assertTrue(
          s"Expected __tsan_read in Main.bump:\n$body",
          body.contains("__tsan_read")
        )
        assertTrue(
          s"Expected __tsan_write in Main.bump:\n$body",
          body.contains("__tsan_write")
        )
        assertFalse(
          s"ThreadSanitizer pass must not synthesize __gcc_personality_v0:\n$ir",
          ir.contains("__gcc_personality_v0")
        )
    }
  }

  @Test def clangInstrumentsMainBumpOnlyWithSanitizeAddressAttr(): Unit = {
    Assume.assumeTrue("clang not found", BitcodeWriterTest.clang.isDefined)
    val asanFlags = Seq("-fsanitize=address")

    // Negative control: without `sanitize_address`, Main.bump gets no ASan checks.
    codegen(
      entry = "Main",
      sources = source,
      setupConfig = _.withEmitTextualIR(false)
    ) {
      case (_, _, outfiles) =>
        val bumpBc = findBumpBitcode(outfiles)
        val ir = runClangOptIR(bumpBc, asanFlags, "asan_neg.ll")
        val body = extractMainBumpBody(ir)
        assertFalse(
          s"Unexpected __asan_report without attribute:\n$body",
          body.contains("__asan_report_")
        )
    }

    // Positive check: with Sanitizer.AddressSanitizer, Main.bump gets full
    // ASan instrumentation (including fake-stack UAR protection).
    codegen(
      entry = "Main",
      sources = source,
      setupConfig =
        _.withSanitizer(Sanitizer.AddressSanitizer).withEmitTextualIR(false)
    ) {
      case (_, _, outfiles) =>
        val bumpBc = findBumpBitcode(outfiles)
        val ir = runClangOptIR(bumpBc, asanFlags, "asan_pos.ll")
        val body = extractMainBumpBody(ir)
        assertTrue(
          s"Expected __asan_report_* in Main.bump:\n$body",
          body.contains("__asan_report_")
        )
    }
  }

  @Test def emissionFactsVaryWithSanitizer(): Unit = {
    val factsBySan = Seq(
      None,
      Some(Sanitizer.AddressSanitizer),
      Some(Sanitizer.ThreadSanitizer),
      Some(Sanitizer.UndefinedBehaviourSanitizer)
    ).map { san =>
      optimize(
        entry = "Main",
        sources = source,
        setupConfig = withSanitizerOpt(_, san)
      ) {
        case (config, optimized) =>
          val proxies =
            GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
          implicit val platform: PlatformInfo = PlatformInfo(config)
          new Metadata(optimized, config, proxies).emissionFacts
      }
    }
    assertEquals(
      "Metadata.emissionFacts must distinguish every sanitizer configuration",
      factsBySan.size,
      factsBySan.distinct.size
    )
  }

  @Test def keepsFramePointersUnderSanitizersEvenWhenTargetDefaultsOff()
      : Unit = {
    val modules = codegen(
      entry = "Main",
      sources = source,
      setupConfig = _.withTargetTriple("i686-unknown-linux-gnu")
        .withSanitizer(Sanitizer.ThreadSanitizer)
    ) {
      case (_, _, outfiles) =>
        outfiles.map(p => new String(Files.readAllBytes(p)))
    }
    assertTrue(
      "Expected frame-pointer attribute on 32-bit target under sanitizer",
      modules.exists(_.contains("\"frame-pointer\"=\"non-leaf\""))
    )
  }
}
