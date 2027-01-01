package scala.scalanative.codegen

import java.nio.charset.StandardCharsets.UTF_8
import java.nio.file.Files

import org.junit.Assert._
import org.junit.{Assume, Test}

import scala.scalanative.build.Mode
import scala.scalanative.codegen.llvm.ir.BitcodeWriterTest.{clang, disassemble}

/** The aarch64 trap-based GC poll must not block hoisting loads out of loops.
 */
class GCPollMemoryEffectsTest extends CodeGenSpec {

  private val source = Map(
    "Main.scala" ->
      """|object Main {
         |  var values: Array[Int] = Array(1, 2, 3)
         |  def sum(): Int = {
         |    var s = 0
         |    var i = 0
         |    while (i < values.length) { s += values(i); i += 1 }
         |    s
         |  }
         |  def main(args: Array[String]): Unit = println(sum())
         |}""".stripMargin
  )

  /** Attributes of the poll calls, as LLVM reads them. */
  private def pollAttributes(
      textual: Boolean,
      gc: scala.scalanative.build.GC = scala.scalanative.build.GC.immix
  ): Seq[String] =
    codegen(
      entry = "Main",
      sources = source,
      setupConfig = _.withTargetTriple("arm64-apple-macosx11.0.0")
        .withGC(gc)
        .withMultithreading(true)
        .withGarbageCollectorConfig(_.withTrapBasedYieldPoints(true))
        .withEmitTextualIR(textual)
    ) {
      case (_, _, outfiles) =>
        val modules =
          if (textual)
            outfiles.map(p => new String(Files.readAllBytes(p), UTF_8))
          else outfiles.filter(_.toString.endsWith(".bc")).map(disassemble)
        val GroupId = """#\d+""".r
        modules.flatMap { module =>
          val lines = module.linesIterator.toVector
          lines.filter(_.contains("asm sideeffect \"ldr x16")).map { poll =>
            // Textual IR writes the attributes inline, bitcode as a `#N` group
            val attrs = poll.substring(poll.lastIndexOf(')') + 1).trim
            GroupId
              .findFirstIn(attrs)
              .flatMap(id => lines.find(_.startsWith(s"attributes $id =")))
              .getOrElse(attrs)
          }
        }
    }

  @Test def pollTouchesOnlyInaccessibleMemory(): Unit = {
    Assume.assumeTrue("clang not found", clang.isDefined)
    val attrs = pollAttributes(textual = false)
    assertTrue("no poll found", attrs.nonEmpty)
    for (a <- attrs) {
      // LLVM 16+ shows it as `memory(...)`
      assertTrue(
        a,
        a.contains("memory(inaccessiblemem: readwrite)") ||
          a.contains("inaccessiblememonly")
      )
      assertTrue(a, a.contains("nounwind"))
    }
  }

  @Test def helixPollDoesNotMarkInaccessibleMemOnly(): Unit = {
    Assume.assumeTrue("clang not found", clang.isDefined)
    val attrs =
      pollAttributes(textual = false, gc = scala.scalanative.build.GC.helix)
    assertTrue("no poll found", attrs.nonEmpty)
    for (a <- attrs) {
      assertFalse(a, a.contains("memory(inaccessiblemem: readwrite)"))
      assertFalse(a, a.contains("inaccessiblememonly"))
      assertTrue(a, a.contains("nounwind"))
    }
  }

  @Test def textualIRKeepsThePollUnannotated(): Unit = {
    val attrs = pollAttributes(textual = true)
    assertTrue("no poll found", attrs.nonEmpty)
    attrs.foreach(a => assertEquals("", a))
  }

  /** The read barrier and the late helpers of compressed references do not
   *  touch the heap as far as the optimizer can tell, but stay on their side of
   *  a safepoint.
   */
  @Test def helixBarrierAndLateHelpersTouchOnlyInaccessibleMemory(): Unit = {
    Assume.assumeTrue("clang not found", clang.isDefined)
    val refSources = Map(
      "Main.scala" ->
        """|final class Node(var next: Node)
           |object Main {
           |  @noinline def skip(n: Node): Node = n.next.next
           |  @noinline def fail(n: Node): Nothing =
           |    throw new RuntimeException(String.valueOf(n.next))
           |  def main(args: Array[String]): Unit = {
           |    println(skip(new Node(new Node(null))))
           |    if (args.length == 7) fail(new Node(new Node(null)))
           |  }
           |}""".stripMargin
    )
    codegen(
      entry = "Main",
      sources = refSources,
      setupConfig = _.withGC(scala.scalanative.build.GC.helix)
        .withMultithreading(true)
        .withEmitTextualIR(false)
    ) {
      case (_, _, outfiles) =>
        val modules =
          outfiles.filter(_.toString.endsWith(".bc")).map(disassemble)
        def attributesOf(p: String => Boolean): Seq[String] =
          modules.flatMap { module =>
            val lines = module.linesIterator.toVector
            lines.filter(p).map { fn =>
              val id = """#\d+""".r
                .findFirstIn(fn.substring(fn.lastIndexOf(')') + 1))
                .getOrElse(throw new AssertionError(fn))
              lines.find(_.startsWith(s"attributes $id =")).get
            }
          }
        val barriers = attributesOf(l =>
          l.startsWith("declare") &&
            l.contains("@scalanative_GC_helix_load_barrier(")
        )
        assertTrue("no read barrier found", barriers.nonEmpty)
        for (a <- barriers) {
          // LLVM 16+ shows it as `memory(...)`
          assertTrue(
            a,
            a.contains("memory(inaccessiblemem: readwrite)") ||
              a.contains("inaccessiblememonly")
          )
          assertTrue(a, a.contains("nounwind") && a.contains("willreturn"))
        }
        // Loads the reference itself, so it has to stay behind earlier stores
        val coldLoads = attributesOf(l =>
          l.startsWith("declare") &&
            l.contains("@scalanative_GC_helix_load_ref_compressed_cold(")
        )
        assertTrue("no cold load found", coldLoads.nonEmpty)
        for (a <- coldLoads) {
          assertFalse(a, a.contains("inaccessiblemem"))
          assertTrue(a, a.contains("nounwind") && a.contains("willreturn"))
        }
        // LLVM ignores them at a call of another type than the declaration
        val Returned = "(ptr(?: addrspace\\(1\\))?|i8\\*) " +
          "@scalanative_GC_helix_load_barrier\\("
        for (module <- modules) {
          val types = module.linesIterator
            .flatMap(Returned.r.findFirstMatchIn(_).map(_.group(1)))
            .toSet
          assertTrue(types.mkString(", "), types.size <= 1)
        }
        // Only with GC_HELIX_POST_OPT_SP=1 in the environment
        val helpers = attributesOf(l =>
          l.startsWith("define") && l.contains("@scalanative_GC_helix_late_")
        )
        if (sys.env.get("GC_HELIX_POST_OPT_SP").contains("1"))
          assertTrue("no late helper found", helpers.nonEmpty)
        for (a <- helpers)
          assertTrue(
            a,
            a.contains("memory(inaccessiblemem: read)") ||
              (a.contains("inaccessiblememonly") && a.contains("readonly"))
          )
    }
  }

  /** Only where the runtime keeps the registers, whatever Clang compiles it. */
  @Test def helixLoadBarrierKeepsRegisters(): Unit = {
    Assume.assumeTrue("clang not found", clang.isDefined)
    val refSources = Map(
      "Main.scala" ->
        """|final class Node(var next: Node)
           |object Main {
           |  @noinline def skip(n: Node): Node = n.next.next
           |  def main(args: Array[String]): Unit =
           |    println(skip(new Node(new Node(null))))
           |}""".stripMargin
    )
    for {
      (triple, keeps) <- Seq(
        "x86_64-unknown-linux-gnu" -> true,
        "x86_64-apple-macosx11.0.0" -> true,
        "x86_64-pc-windows-msvc" -> false
      )
      textual <- Seq(true, false)
    } codegen(
      entry = "Main",
      sources = refSources,
      setupConfig = _.withTargetTriple(triple)
        .withGC(scala.scalanative.build.GC.helix)
        .withMultithreading(true)
        .withEmitTextualIR(textual)
    ) {
      case (_, _, outfiles) =>
        val lines = outfiles.flatMap { file =>
          val module =
            if (textual)
              if (file.toString.endsWith(".ll"))
                new String(Files.readAllBytes(file), UTF_8)
              else ""
            else if (file.toString.endsWith(".bc")) disassemble(file)
            else ""
          module.linesIterator
            .map(_.replace("\"", ""))
            .filter(l =>
              l.contains("@scalanative_GC_helix_load_barrier(") ||
                l.contains("@scalanative_GC_helix_load_barrier_wide(")
            )
        }
        val (declares, calls) = lines.partition(_.startsWith("declare"))
        assertTrue(s"$triple: no read barrier", declares.nonEmpty)
        assertTrue(s"$triple: no call of a read barrier", calls.nonEmpty)
        for (l <- lines)
          assertEquals(s"$triple: $l", keeps, l.contains("preserve_mostcc"))
    }
  }

  @Test def helixCompressedPinRefRegEmitsOpaqueAsmWithoutDecl(): Unit = {
    Assume.assumeTrue("clang not found", clang.isDefined)
    Assume.assumeFalse(
      "the late helpers of precise stacks need no pins",
      sys.env.get("GC_HELIX_POST_OPT_SP").contains("1")
    )
    val refSources = Map(
      "Main.scala" ->
        """|final class Box(var v: AnyRef)
           |object Main {
           |  @noinline def copyTwice(src: Box): Box = {
           |    val x = src.v
           |    val a = new Box(x)
           |    val b = new Box(x)
           |    if (a.v eq b.v) a else b
           |  }
           |  def main(args: Array[String]): Unit = println(copyTwice(new Box(args)))
           |}""".stripMargin
    )
    codegen(
      entry = "Main",
      sources = refSources,
      setupConfig = _.withTargetTriple("arm64-apple-macosx11.0.0")
        .withGC(scala.scalanative.build.GC.helix)
        .withMultithreading(true)
        .withEmitTextualIR(false)
    ) {
      case (_, _, outfiles) =>
        val modules =
          outfiles.filter(_.toString.endsWith(".bc")).map(disassemble)
        val GroupId = """#\d+""".r
        val pinLines = modules.flatMap { module =>
          assertFalse(
            "Compiler-only pin_ref_reg must never emit an extern declaration",
            module.contains("scalanative_GC_helix_pin_ref_reg")
          )
          val lines = module.linesIterator.toVector
          lines.filter(_.contains("asm sideeffect \"\", \"=r,0\"")).map { ln =>
            val attrs = ln.substring(ln.lastIndexOf(')') + 1).trim
            GroupId
              .findFirstIn(attrs)
              .flatMap(id => lines.find(_.startsWith(s"attributes $id =")))
              .getOrElse(attrs)
          }
        }
        assertTrue(
          "Compressed Helix refs must emit opaque pin_ref_reg inline asm",
          pinLines.nonEmpty
        )
        for (a <- pinLines) {
          assertTrue(
            a,
            a.contains("memory(inaccessiblemem: readwrite)") ||
              a.contains("inaccessiblememonly")
          )
          assertTrue(a, a.contains("nounwind"))
        }
    }
  }

  /** The poll at the method entry branches. A stack slot behind it would be a
   *  dynamic allocation, done anew on every execution and never promoted to a
   *  register.
   */
  @Test def helixBranchPollKeepsStackSlotsInTheEntryBlock(): Unit = {
    val slotSources = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |object Main {
           |  @noinline def read(p: Ptr[Long]): Long = !p
           |  @noinline def call(f: () => Int): Int = f()
           |  @noinline def slots(n: Int): Long = {
           |    var sum = 0L
           |    if (n > 1) {
           |      val p = stackalloc[Long](16)
           |      p(3) = n.toLong
           |      sum += read(p + 3)
           |    }
           |    var i = 0
           |    while (i < n) { sum += call(() => i); i += 1 }
           |    sum
           |  }
           |  def main(args: Array[String]): Unit = println(slots(args.length))
           |}""".stripMargin
    )
    for (mode <- Seq(Mode.debug, Mode.releaseFast))
      codegen(
        entry = "Main",
        sources = slotSources,
        setupConfig = _.withTargetTriple("x86_64-unknown-linux-gnu")
          .withGC(scala.scalanative.build.GC.helix)
          .withMode(mode)
          .withMultithreading(true)
          .withEmitTextualIR(true)
      ) {
        case (_, _, outfiles) =>
          val body = outfiles
            .map(p => new String(Files.readAllBytes(p), UTF_8))
            .flatMap(_.linesIterator.toList.tails.collectFirst {
              case line :: rest
                  if line.startsWith("define") &&
                    line.contains("Main$D5slots") =>
                rest.takeWhile(_ != "}").map(_.trim)
            })
            .flatten
          val (entry, others) = body.span(!_.startsWith("br "))
          val slots = entry.filter(_.contains(" = alloca "))
          assertTrue(s"$mode: no stack slots in $entry", slots.nonEmpty)
          assertEquals(
            s"$mode: stack slots outside of the entry block",
            Nil,
            others.filter(_.contains(" = alloca "))
          )
      }
  }

  @Test def helixDefaultBranchPollEmitsVolatileMonotonicAndColdSlowPath()
      : Unit = {
    Assume.assumeTrue("clang not found", clang.isDefined)
    for (textual <- Seq(false, true)) {
      codegen(
        entry = "Main",
        sources = source,
        setupConfig = _.withTargetTriple("x86_64-pc-linux-gnu")
          .withGC(scala.scalanative.build.GC.helix)
          .withMode(scala.scalanative.build.Mode.releaseFast)
          .withMultithreading(true)
          .withEmitTextualIR(textual)
      ) {
        case (_, _, outfiles) =>
          val modules =
            if (textual)
              outfiles.map(p => new String(Files.readAllBytes(p), UTF_8))
            else outfiles.filter(_.toString.endsWith(".bc")).map(disassemble)
          val allIr = modules.mkString("\n")
          val actionGlobal =
            if (textual) """@"scalanative_GC_helix_safepoint_action""""
            else "@scalanative_GC_helix_safepoint_action"
          val slowGlobal =
            if (textual) """@"scalanative_GC_helix_yield_slow""""
            else "@scalanative_GC_helix_yield_slow"
          assertFalse(
            s"Default Helix branch-poll (textual=$textual) must not reference trap page",
            allIr.contains("scalanative_GC_yieldpoint_trap")
          )
          assertTrue(
            s"Default Helix branch-poll (textual=$textual) must load atomic volatile safepoint action",
            allIr.contains(
              s"load atomic volatile i32, ptr $actionGlobal monotonic, align 4"
            )
          )
          assertTrue(
            s"Default Helix branch-poll (textual=$textual) must call cold yield_slow",
            allIr.contains(s"$slowGlobal()")
          )
          assertTrue(
            s"Default Helix branch-poll (textual=$textual) must attach unlikely branch weights",
            allIr.contains("!\"branch_weights\", i32 1, i32 2000")
          )
          val lines = allIr.linesIterator.toList
          val actionDecls =
            lines.filter(_.startsWith(s"$actionGlobal = "))
          assertTrue(
            s"Default Helix branch-poll (textual=$textual) must declare the action word",
            actionDecls.nonEmpty
          )
          assertTrue(
            s"Default Helix branch-poll (textual=$textual) must declare the action word hidden (no GOT load): $actionDecls",
            actionDecls.forall(_.contains(" hidden global i32"))
          )
          val slowDecls = lines.filter { l =>
            l.startsWith("declare ") && l.contains(s"$slowGlobal(")
          }
          assertTrue(
            s"Default Helix branch-poll (textual=$textual) must declare yield_slow",
            slowDecls.nonEmpty
          )
          assertTrue(
            s"Default Helix branch-poll (textual=$textual) must declare yield_slow hidden: $slowDecls",
            slowDecls.forall(_.contains(" hidden "))
          )
      }
    }
  }
}
