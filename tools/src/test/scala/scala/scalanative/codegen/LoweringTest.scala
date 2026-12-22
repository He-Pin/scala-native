package scala.scalanative.codegen

import java.nio.file.Files

import org.junit.Assert._
import org.junit.Assume._
import org.junit.Test

import scala.scalanative.buildinfo.ScalaNativeBuildInfo
import scala.scalanative.{build, nir}

class LoweringTest extends CodeGenSpec {

  @Test def unboxTypedPtrAtExternCall(): Unit = lowered(
    entry = "Main",
    sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |@extern object Native {
           |  def usePtr(p: Ptr[Byte]): CInt = extern
           |}
           |object Main {
           |  @noinline def invoke(p: Ptr[Byte]): CInt = Native.usePtr(p)
           |  def main(args: Array[String]): Unit =
           |    println(invoke(if (args.isEmpty) null else stackalloc[Byte]()))
           |}""".stripMargin
    ),
    setupConfig = _.withOptimize(false)
  )(assertTypedPtrExternCall)

  @Test def unboxTypedPtrAtOptimizedExternCall(): Unit = lowered(
    entry = "Main",
    sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |@extern object Native {
           |  def usePtr(p: Ptr[Byte]): Unit = extern
           |}
           |object Main {
           |  @volatile var current: Ptr[Byte] = null
           |  @noinline def invoke(): Unit = Native.usePtr(current)
           |  def main(args: Array[String]): Unit = {
           |    current = if (args.length == 0) null else stackalloc[Byte]()
           |    invoke()
           |  }
           |}""".stripMargin
    ),
    setupConfig = _.withMode(build.Mode.releaseFast).withOptimize(true)
  )(assertTypedPtrExternCall)

  private def assertTypedPtrExternCall(defns: Seq[nir.Defn]): Unit = {
    val main = nir.Global.Top("Main$")
    val extern = nir.Global.Top("Native$").member(nir.Sig.Extern("usePtr"))
    val calls = defns.collect {
      case d: nir.Defn.Define if d.name.owner == main =>
        d.insts.collect {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(name, _), args),
                _
              ) =>
            name -> args
        }
    }.flatten
    assertTrue(
      "missing call to usePtr with a runtime pointer",
      calls.exists {
        case (`extern`, Seq(nir.Val.Local(_, nir.Type.Ptr))) => true
        case _                                               => false
      }
    )
    assertFalse(
      "typed argument calls Boxes.unboxToPtr",
      calls.exists(_._1 == Lower.UnboxTo(nir.Rt.BoxedPtr))
    )
  }

  @Test def unboxTypedValuesAtOptimizedExternCall(): Unit = lowered(
    entry = "Main",
    sources = Map(
      "Main.scala" ->
        """|import scala.runtime.BoxesRunTime
           |import scala.scalanative.unsafe._
           |@extern object Native {
           |  def consume(a: CArray[CInt, Nat._1], n: CSize, f: CFuncPtr0[CInt],
           |              i: CInt, d: CDouble, b: Boolean): Unit = extern
           |}
           |object Main {
           |  @volatile var array: CArray[CInt, Nat._1] = null
           |  @volatile var size: CSize = null
           |  @volatile var func: CFuncPtr0[CInt] = null
           |  @volatile var integer: java.lang.Integer = null
           |  @volatile var double: java.lang.Double = null
           |  @volatile var bool: java.lang.Boolean = null
           |  @noinline def invoke(): Unit = Native.consume(array, size, func,
           |    BoxesRunTime.unboxToInt(integer), BoxesRunTime.unboxToDouble(double),
           |    BoxesRunTime.unboxToBoolean(bool))
           |  def main(args: Array[String]): Unit = invoke()
           |}""".stripMargin
    ),
    setupConfig = _.withMode(build.Mode.releaseFast).withOptimize(true)
  ) { defns =>
    val insts = mainMethod(defns, "invoke", Seq(nir.Type.Unit))
    val extern = nir.Global.Top("Native$").member(nir.Sig.Extern("consume"))
    val zeros = Seq(
      nir.Val.Null,
      nir.Val.Size(0),
      nir.Val.Null,
      nir.Val.Int(0),
      nir.Val.Double(0d),
      nir.Val.False
    )
    val args = insts
      .collectFirst {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(`extern`, _), args),
              _
            ) =>
          args
      }
      .getOrElse(sys.error("missing call to consume"))
    assertEquals(
      zeros.map(value => if (value == nir.Val.Null) nir.Type.Ptr else value.ty),
      args.map(_.ty)
    )
    val nullEdges = insts.collect {
      case nir.Inst.If(_, nir.Next.Label(_, Seq(value)), _) if value.isZero =>
        value
    }
    assertEquals(zeros, nullEdges)
    assertFalse(insts.exists {
      case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(name, _), _), _) =>
        Lower.UnboxTo.valuesIterator.contains(name)
      case _ => false
    })
  }

  @Test def unboxErasedPtrThroughHelper(): Unit = lowered(
    entry = "Main",
    sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.runtime.{Boxes, RawPtr}
           |import scala.scalanative.unsafe._
           |@extern object Native {
           |  def useRaw(p: RawPtr): CInt = extern
           |}
           |object Main {
           |  @volatile var current: AnyRef = null
           |  @noinline def invoke(p: AnyRef): CInt = Native.useRaw(Boxes.unboxToPtr(p))
           |  def main(args: Array[String]): Unit = {
           |    current = if (args.isEmpty) new Object else stackalloc[Byte]()
           |    println(invoke(current))
           |  }
           |}""".stripMargin
    ),
    setupConfig = _.withMode(build.Mode.releaseFast).withOptimize(true)
  ) { defns =>
    val insts = mainMethod(defns, "invoke", Seq(nir.Rt.Object, nir.Type.Int))
    assertTrue(
      "erased pointer must be checked by the unboxing helper",
      insts.exists(isCallTo(_, Lower.UnboxTo(nir.Rt.BoxedPtr)))
    )
  }

  @Test def unboxTypedPtrPreservesLoopPoll(): Unit = lowered(
    entry = "Main",
    sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |@extern object Native {
           |  def usePtr(p: Ptr[Byte], i: CInt): CInt = extern
           |}
           |object Main {
           |  @noinline def scan(p: Ptr[Byte], size: Int): Int = {
           |    var sum = 0
           |    var i = 0
           |    while (i < size) {
           |      sum += Native.usePtr(p, i)
           |      i += 1
           |    }
           |    sum
           |  }
           |  def main(args: Array[String]): Unit = {
           |    println(Native.usePtr(null, 0))
           |    println(scan(if (args.isEmpty) null else stackalloc[Byte](), args.length))
           |  }
           |}""".stripMargin
    ),
    setupConfig = _.withOptimize(false)
      .withGC(build.GC.immix)
      .withMultithreading(true)
      .withSemanticsConfig(
        _.withFinalFields(build.JVMMemoryModelCompliance.Strict)
      )
  ) { defns =>
    val extern = nir.Global.Top("Native$").member(nir.Sig.Extern("usePtr"))
    val main = mainMethod(
      defns,
      "main",
      Seq(nir.Type.Array(nir.Rt.String), nir.Type.Unit)
    )
    assertTrue(main.exists {
      case nir.Inst.Let(
            _,
            nir.Op.Call(
              _,
              nir.Val.Global(`extern`, _),
              Seq(nir.Val.Null, nir.Val.Int(0))
            ),
            _
          ) =>
        true
      case _ => false
    })

    val insts = mainMethod(
      defns,
      "scan",
      Seq(nir.Rt.BoxedPtr, nir.Type.Int, nir.Type.Int)
    )
    val call = insts.indexWhere(isCallTo(_, extern))
    assertTrue("missing call to usePtr", call >= 0)
    val labels = insts.zipWithIndex.collect {
      case (nir.Inst.Label(id, _), index) => id -> index
    }.toMap
    val backedge = insts.zipWithIndex.collectFirst {
      case (nir.Inst.Jump(nir.Next.Label(target, _)), index)
          if labels(target) < call && index > call =>
        index
    }
    assertTrue(
      "missing GC poll immediately before the loop backedge",
      backedge.exists(index => isCallTo(insts(index - 1), Lower.GCYieldName))
    )
    assertFalse(insts.exists(isCallTo(_, Lower.UnboxTo(nir.Rt.BoxedPtr))))
    val fence = insts.indexWhere {
      case nir.Inst.Let(_, nir.Op.Fence(nir.MemoryOrder.Acquire), _) => true
      case _                                                         => false
    }
    val load = insts.indexWhere {
      case nir.Inst.Let(_, nir.Op.Load(nir.Type.Ptr, _, _), _) => true
      case _                                                   => false
    }
    assertTrue(
      "missing acquire fence before pointer load",
      fence >= 0 && fence < load && load < call
    )
  }

  private def mainMethod(
      defns: Seq[nir.Defn],
      method: String,
      types: Seq[nir.Type]
  ): Seq[nir.Inst] = {
    val name = nir.Global.Top("Main$").member(nir.Sig.Method(method, types))
    defns
      .collectFirst {
        case defn: nir.Defn.Define if defn.name == name => defn.insts
      }
      .getOrElse(sys.error(s"missing method $name"))
  }

  private def isCallTo(inst: nir.Inst, target: nir.Global): Boolean =
    inst match {
      case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(name, _), _), _) =>
        name == target
      case _ => false
    }

  @Test def issue4010(): Unit = codegen(
    entry = "Main",
    sources = Map(
      "Main.scala" ->
        """|
           |object Main {
           |  def main(args: Array[String]): Unit = {
           |    val foo = 42
           |    println(Option.empty[Any].getOrElse(throw new RuntimeException(s"foo=$foo")))
           |  }
           |}""".stripMargin
    ),
    setupConfig = _.withOptimize(false)
  ) {
    case (config, result, _) =>
      assertFalse(config.compilerConfig.optimize)
      assertTrue(result.isSuccessful)
  }

  // With opaque pointers, `bitcast ptr %x to ptr` is a no-op and should not be
  // emitted by the code generator. Lower rewrites such redundant bitcasts as
  // copies which are elided at codegen time.
  @Test def noRedundantPtrBitcast(): Unit = codegen(
    entry = "Main",
    sources = Map(
      "Main.scala" ->
        """|
           |object Main {
           |  def main(args: Array[String]): Unit = {
           |    val s = Set(1, 2, 3) ++ Set(3, 4, 5)
           |    println(s.size)
           |  }
           |}""".stripMargin
    )
  ) {
    case (_, _, outfiles) =>
      val pattern = """bitcast ptr %\S+ to ptr\b""".r
      val offending =
        outfiles.iterator.flatMap { path =>
          val content = new String(Files.readAllBytes(path))
          pattern
            .findAllMatchIn(content)
            .map(m => s"${path.getFileName}: ${m.matched}")
        }.toList
      assertTrue(
        s"Found redundant `bitcast ptr %x to ptr` in generated IR:\n${offending.mkString("\n")}",
        offending.isEmpty
      )
  }

  // Blocker calls must pass the module receiver before `attempted`.
  @Test def blockerCallsPassModuleReceiver(): Unit = {
    // Virtual threads exist only in the Scala 3 javalib.
    assumeTrue(ScalaNativeBuildInfo.scalaVersion.startsWith("3"))
    blockerCallsPassModuleReceiverImpl()
  }

  private def blockerCallsPassModuleReceiverImpl(): Unit = lowered(
    entry = "Main",
    sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |
           |@extern object Native {
           |  @blocking def usleep(usec: CInt): CInt = extern
           |}
           |
           |object Main {
           |  def main(args: Array[String]): Unit = {
           |    val vt = Thread.ofVirtual().start(() => Native.usleep(1))
           |    vt.join()
           |  }
           |}""".stripMargin
    ),
    // Virtual threads need a target with continuations.
    setupConfig =
      _.withMultithreading(true).withTargetTriple("x86_64-unknown-linux-gnu")
  ) { defns =>
    import scala.scalanative.nir
    def definedType(name: nir.Global) = defns.collectFirst {
      case defn: nir.Defn.Define if defn.name == name => defn.ty
    }
    assertEquals(
      Some(Lower.RuntimeBlockerBeginTy),
      definedType(Lower.RuntimeBlockerBeginName)
    )
    assertEquals(
      Some(Lower.RuntimeBlockerEndTy),
      definedType(Lower.RuntimeBlockerEndName)
    )

    val insts = defns.collect { case defn: nir.Defn.Define => defn.insts }
    def callsTo(name: nir.Global) = insts.flatten.collect {
      case nir.Inst.Let(
            id,
            nir.Op.Call(_, nir.Val.Global(`name`, _), args),
            _
          ) =>
        (id, args)
    }
    // The compiler-inserted calls; those written in the runtime pass the module
    def inserted(calls: Seq[(nir.Local, Seq[nir.Val])]) =
      calls.filter(_._2.headOption.contains(nir.Val.Null))
    val begins = inserted(callsTo(Lower.RuntimeBlockerBeginName))
    val ends = inserted(callsTo(Lower.RuntimeBlockerEndName))
    assertTrue("no Blocker.begin call generated", begins.nonEmpty)
    assertEquals(begins.size, ends.size)
    begins.foreach { case (_, args) => assertEquals(Seq(nir.Val.Null), args) }
    val beginIds = begins.map(_._1).toSet
    ends.foreach {
      case (_, Seq(nir.Val.Null, nir.Val.Local(attempted, nir.Type.Bool))) =>
        assertTrue(beginIds.contains(attempted))
      case (_, args) => fail(s"unexpected Blocker.end arguments: $args")
    }
  }

  // Issue #122
  @Test def safepointPollDoesNotBreakTailCalls(): Unit =
    for (gc <- Seq(build.GC.immix, build.GC.commix, build.GC.helix))
      lowered(
        entry = "Main",
        sources = Map(
          "Main.scala" ->
            """|object Main {
               |  @noinline def isEven(n: Int): Boolean = if (n == 0) true else isOdd(n - 1)
               |  @noinline def isOdd(n: Int): Boolean = if (n == 0) false else isEven(n - 1)
               |  def main(args: Array[String]): Unit = println(isEven(args.length))
               |}""".stripMargin
        ),
        setupConfig = _.withGC(gc).withMultithreading(true)
      ) { defns =>
        def isCallTo(inst: nir.Inst)(p: nir.Global.Member => Boolean) =
          inst match {
            case nir.Inst.Let(
                  _,
                  nir.Op.Call(_, nir.Val.Global(name: nir.Global.Member, _), _),
                  _
                ) =>
              p(name)
            case _ => false
          }
        def isPoll(inst: nir.Inst) = isCallTo(inst)(_ == Lower.GCYieldName)
        def isMethod(id: String)(name: nir.Global.Member) =
          name.owner == nir.Global.Top("Main$") && (name.sig.unmangled match {
            case nir.Sig.Method(`id`, _, _) => true
            case _                          => false
          })

        for ((caller, callee) <- Seq(
              "isEven" -> "isOdd",
              "isOdd" -> "isEven"
            )) {
          val insts = defns.collectFirst {
            case defn: nir.Defn.Define if isMethod(caller)(defn.name) =>
              defn.insts
          }.get
          val call = insts.indexWhere(isCallTo(_)(isMethod(callee)))
          assertTrue(s"$caller does not call $callee", call >= 0)
          val polls = insts.zipWithIndex.collect {
            case (inst, idx) if isPoll(inst) => idx
          }
          assertTrue(s"$caller does not poll for GC", polls.nonEmpty)
          assertTrue(
            s"$caller polls for GC after the call to $callee",
            polls.forall(_ < call)
          )
        }
      }

  // Issue #122
  @Test def mutualCallsStayInTailPosition(): Unit = codegen(
    entry = "Main",
    sources = Map(
      "Main.scala" ->
        """|object Main {
           |  @noinline def isEven(n: Int): Boolean = if (n == 0) true else isOdd(n - 1)
           |  @noinline def isOdd(n: Int): Boolean = if (n == 0) false else isEven(n - 1)
           |  def main(args: Array[String]): Unit = println(isEven(args.length))
           |}""".stripMargin
    ),
    setupConfig = _.withMultithreading(true)
  ) {
    case (config, _, outfiles) =>
      def defines(line: String, method: String) =
        line.startsWith("define") && line.contains(
          s"Main$$D${method.length}$method"
        )
      val source = outfiles
        .find { path =>
          new String(Files.readAllBytes(path))
            .split("\n")
            .exists(defines(_, "isEven"))
        }
        .getOrElse(throw new AssertionError("Missing definition of isEven"))
      val output = Files.createTempFile("tailcalls", ".ll")
      try {
        val command = Seq(
          config.clang.toAbsolutePath.toString,
          "-O2",
          "-S",
          "-emit-llvm",
          "-Wno-override-module",
          source.toAbsolutePath.toString,
          "-o",
          output.toAbsolutePath.toString
        )
        assertEquals(0, new ProcessBuilder(command: _*).start().waitFor())
        val optimized =
          new String(Files.readAllBytes(output)).split("\n").toIndexedSeq
        for ((caller, callee) <- Seq(
              "isEven" -> "isOdd",
              "isOdd" -> "isEven"
            )) {
          val body = optimized
            .dropWhile(!defines(_, caller))
            .takeWhile(_ != "}")
            .map(_.trim)
            .filter(!_.isEmpty)
          // Instructions executed from the given position until the function returns
          def untilReturn(from: Int): Seq[String] = body(from) match {
            case inst if inst.startsWith("ret ")       => Nil
            case inst if inst.startsWith("br label %") =>
              val label =
                inst.substring("br label %".length).split(",")(0) + ":"
              untilReturn(body.indexWhere(_.startsWith(label)) + 1)
            case inst => inst +: untilReturn(from + 1)
          }
          val call = body.indexWhere { inst =>
            inst.contains("call ") && inst.contains(
              s"Main$$D${callee.length}$callee"
            )
          }
          assertTrue(s"$caller does not call $callee", call >= 0)
          assertTrue(
            s"$caller does not tail call $callee: ${body(call)}",
            body(call).contains("tail call ")
          )
          val trailing = untilReturn(call + 1).filterNot(_.contains(" = phi "))
          assertTrue(
            s"$caller executes after calling $callee: ${trailing.mkString("; ")}",
            trailing.isEmpty
          )
        }
      } finally Files.deleteIfExists(output)
  }

  @Test def helixGCEmitsLoadAndWriteBarriersOnlyForHelix(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|final class Box(var value: AnyRef)
           |class BaseHolder(var value: AnyRef)
           |object ModuleHolder extends BaseHolder(null)
           |sealed trait OffHeapTag
           |case object TagA extends OffHeapTag
           |case object TagB extends OffHeapTag
           |final class TagHolder(var tag: OffHeapTag)
           |final class Pair(val first: AnyRef, val second: AnyRef)
           |object Main {
           |  var sink: AnyRef = null
           |  @noinline def sideEffect(): Unit = { sink = new Box(null) }
           |  @noinline def pureLeafHelper(x: Int): Int = {
           |    val a = x * 3 + 1
           |    val b = if (a > 10) a - 4 else a + 7
           |    b ^ (x >>> 1)
           |  }
           |  @noinline def mutatingLeafHelper(b: Box, v: AnyRef): Unit = {
           |    b.value = v
           |  }
           |  @noinline def allocFresh(v: AnyRef): Box = new Box(v)
           |  @noinline def allocFreshBranch(cond: Boolean, a: AnyRef, b: AnyRef): Box = {
           |    val box = new Box(null)
           |    val chosen = if (cond) a else b
           |    box.value = chosen
           |    box
           |  }
           |  @noinline def allocFreshArray(v: AnyRef): Array[AnyRef] = {
           |    val a = new Array[AnyRef](2)
           |    a(0) = v
           |    a(1) = v
           |    a
           |  }
           |  @noinline def allocFreshDynArray(n: Int, v: AnyRef): Array[AnyRef] = {
           |    val a = new Array[AnyRef](n)
           |    a(0) = v
           |    a
           |  }
           |  @noinline def isBoxEmpty(b: Box): Boolean =
           |    b.value == null
           |  @noinline def maybeUseBox(b: Box): AnyRef = {
           |    val v = b.value
           |    if (v != null) v.toString else null
           |  }
           |  @noinline def extendArray(a: Array[AnyRef], v: AnyRef): Array[AnyRef] = {
           |    val b = java.util.Arrays.copyOf(a, a.length + 1)
           |    b(a.length) = v
           |    b
           |  }
           |  @noinline def makeBox(): Box = new Box(null)
           |  @noinline def initFromFactory(v: AnyRef): Box = {
           |    val b = makeBox()
           |    b.value = v
           |    b
           |  }
           |  @noinline def maybeReuseBox(cond: Boolean, existing: Box): Box =
           |    if (cond) new Box(null) else existing
           |  @noinline def initFromMaybeReuse(
           |      cond: Boolean,
           |      existing: Box,
           |      v: AnyRef
           |  ): Box = {
           |    val b = maybeReuseBox(cond, existing)
           |    b.value = v
           |    b
           |  }
           |  @noinline def readOffHeapTag(h: TagHolder): OffHeapTag =
           |    h.tag
           |  @noinline def writeOffHeapTag(h: TagHolder, t: OffHeapTag): Unit =
           |    h.tag = t
           |  @noinline def writeOffHeapTagToAnyRef(b: Box, t: OffHeapTag): Unit =
           |    b.value = t
           |  @noinline def copyRefs(src: Array[AnyRef], dst: Array[AnyRef]): Unit =
           |    System.arraycopy(src, 0, dst, 0, src.length)
           |  @noinline def swap(b: Box, next: AnyRef): AnyRef = {
           |    val prev = b.value
           |    b.value = next
           |    prev
           |  }
           |  @noinline def setBaseHolder(h: BaseHolder, next: AnyRef): Unit =
           |    h.value = next
           |  @noinline def setArrayElem(a: Array[AnyRef], next: AnyRef): Unit =
           |    a(0) = next
           |  @noinline def readFinalTwice(p: Pair, out: Array[AnyRef]): AnyRef = {
           |    val a = p.first
           |    out(0) = a
           |    val b = p.first
           |    if (a eq b) a else b
           |  }
           |  @noinline def readTwoFinalsOneFlag(p: Pair): Boolean = {
           |    val a = p.first
           |    val b = p.second
           |    a eq b
           |  }
           |  @noinline def readFinalAcrossCall(p: Pair): Boolean = {
           |    val a = p.first
           |    sideEffect()
           |    val b = p.first
           |    a eq b
           |  }
           |  @noinline def readFinalAcrossPureLeaf(p: Pair, x: Int): Int = {
           |    val a = p.first
           |    val r = pureLeafHelper(x)
           |    val b = p.first
           |    if (a eq b) r else r + 1
           |  }
           |  @noinline def initFreshAcrossPureLeaf(v: AnyRef, x: Int): Box = {
           |    val box = new Box(null)
           |    val _ = pureLeafHelper(x)
           |    box.value = v
           |    box
           |  }
           |  @noinline def readFinalAcrossMutatingLeaf(p: Pair, b: Box, v: AnyRef): Boolean = {
           |    val a = p.first
           |    mutatingLeafHelper(b, v)
           |    val c = p.first
           |    a eq c
           |  }
           |  def main(args: Array[String]): Unit = {
           |    val b = allocFresh("a")
           |    val bb = allocFreshBranch(args.length > 0, "x", "y")
           |    val a1 = allocFreshArray(b)
           |    val aDyn = allocFreshDynArray(args.length + 1, b)
           |    val a2 = new Array[AnyRef](2)
           |    copyRefs(a1, a2)
           |    val p = new Pair(b, bb)
           |    val th = new TagHolder(if (args.isEmpty) TagA else TagB)
           |    writeOffHeapTag(th, if (args.length > 1) TagA else TagB)
           |    writeOffHeapTagToAnyRef(b, readOffHeapTag(th))
           |    setBaseHolder(ModuleHolder, b)
           |    setArrayElem(a2, aDyn(0))
           |    println(isBoxEmpty(b))
           |    println(maybeUseBox(b))
           |    println(extendArray(a1, b))
           |    println(initFromFactory(b))
           |    println(initFromMaybeReuse(args.nonEmpty, b, bb))
           |    println(swap(b, "b"))
           |    println(readFinalTwice(p, a2))
           |    println(readTwoFinalsOneFlag(p))
           |    println(readFinalAcrossCall(p))
           |    println(readFinalAcrossPureLeaf(p, args.length))
           |    println(initFreshAcrossPureLeaf(b, args.length))
           |    println(readFinalAcrossMutatingLeaf(p, b, bb))
           |  }
           |}""".stripMargin
    )
    def countHelixCallsIn(insts: Seq[nir.Inst], sym: String): Int =
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }
    def hasHelixCallIn(insts: Seq[nir.Inst], sym: String): Boolean =
      countHelixCallsIn(insts, sym) > 0
    def hasHelixCall(defns: Seq[nir.Defn], sym: String): Boolean =
      defns.exists {
        case d: nir.Defn.Define => hasHelixCallIn(d.insts, sym)
        case _                  => false
      }

    def countHelixStateFieldLoadsIn(
        insts: Seq[nir.Inst],
        fieldIdx: Int
    ): Int = {
      val ptrIds = insts.collect {
        case nir.Inst.Let(
              n,
              nir.Op.Elem(
                _,
                nir.Val.Global(g: nir.Global.Member, _),
                Seq(_, nir.Val.Int(idx))
              ),
              _
            )
            if g.sig.unmangled == nir.Sig.Extern(
              "scalanative_GC_helix_state"
            ) &&
              idx == fieldIdx =>
          n
      }.toSet
      insts.count {
        case nir.Inst.Let(_, nir.Op.Load(_, nir.Val.Local(id, _), _), _) =>
          ptrIds.contains(id)
        case _ => false
      }
    }

    def hasHelixStateFieldLoad(defns: Seq[nir.Defn], fieldIdx: Int): Boolean =
      defns.exists {
        case d: nir.Defn.Define =>
          countHelixStateFieldLoadsIn(d.insts, fieldIdx) > 0
        case _ => false
      }

    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMultithreading(true)
        .withOptimize(true)
        .withSemanticsConfig(_.withStrictExternCallSemantics(true))
    ) { defns =>
      assertTrue(
        "Helix GC must gate LVB on scalanative_GC_helix_state.evacActive fast path",
        hasHelixStateFieldLoad(defns, 0)
      )
      assertTrue(
        "Helix GC must emit LVB slow-path call",
        hasHelixCall(defns, "scalanative_GC_helix_load_barrier")
      )
      assertTrue(
        "Helix GC must emit SATB pre-write barrier slow-path call",
        hasHelixCall(defns, "scalanative_GC_helix_satb_barrier")
      )
      val allocFreshInsts = mainMethod(
        defns,
        "allocFresh",
        Seq(nir.Rt.Object, nir.Type.Ref(nir.Global.Top("Box")))
      )
      assertFalse(
        "Helix GC must elide write barrier on freshly allocated young Classalloc",
        hasHelixCallIn(allocFreshInsts, "scalanative_GC_helix_satb_barrier")
      )
      val allocFreshBranchInsts = mainMethod(
        defns,
        "allocFreshBranch",
        Seq(
          nir.Type.Bool,
          nir.Rt.Object,
          nir.Rt.Object,
          nir.Type.Ref(nir.Global.Top("Box"))
        )
      )
      assertFalse(
        "Helix GC must elide write barrier on fresh young object across if/else diamond",
        hasHelixCallIn(
          allocFreshBranchInsts,
          "scalanative_GC_helix_satb_barrier"
        )
      )
      val allocFreshArrInsts = mainMethod(
        defns,
        "allocFreshArray",
        Seq(nir.Rt.Object, nir.Type.Array(nir.Rt.Object))
      )
      assertFalse(
        "Helix GC must elide write barrier on freshly allocated small Arrayalloc",
        hasHelixCallIn(allocFreshArrInsts, "scalanative_GC_helix_satb_barrier")
      )
      val allocFreshDynArrInsts = mainMethod(
        defns,
        "allocFreshDynArray",
        Seq(nir.Type.Int, nir.Rt.Object, nir.Type.Array(nir.Rt.Object))
      )
      assertFalse(
        "Helix GC must elide SATB on freshly allocated dynamic-length Arrayalloc",
        hasHelixCallIn(
          allocFreshDynArrInsts,
          "scalanative_GC_helix_satb_barrier"
        )
      )
      assertEquals(
        "Dynamic-length Arrayalloc (may be humongous) must still emit branchless card mark",
        1,
        countHelixStateFieldLoadsIn(allocFreshDynArrInsts, 8)
      )
      val isBoxEmptyInsts = mainMethod(
        defns,
        "isBoxEmpty",
        Seq(nir.Type.Ref(nir.Global.Top("Box")), nir.Type.Bool)
      )
      assertFalse(
        "Null-check-only reference load must elide LVB",
        hasHelixCallIn(isBoxEmptyInsts, "scalanative_GC_helix_load_barrier")
      )
      assertEquals(
        "Null-check-only reference load must not load evacActive",
        0,
        countHelixStateFieldLoadsIn(isBoxEmptyInsts, 0)
      )
      val maybeUseBoxInsts = mainMethod(
        defns,
        "maybeUseBox",
        Seq(nir.Type.Ref(nir.Global.Top("Box")), nir.Rt.Object)
      )
      val firstNullCompIdx = maybeUseBoxInsts.indexWhere {
        case nir.Inst.Let(
              _,
              nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, _, nir.Val.Null),
              _
            ) =>
          true
        case nir.Inst.Let(
              _,
              nir.Op.Comp(nir.Comp.Ieq | nir.Comp.Ine, _, nir.Val.Null, _),
              _
            ) =>
          true
        case _ => false
      }
      val firstEvacElemIdx = maybeUseBoxInsts.indexWhere {
        case nir.Inst.Let(
              _,
              nir.Op.Elem(
                _,
                nir.Val.Global(g: nir.Global.Member, _),
                Seq(_, nir.Val.Int(0))
              ),
              _
            )
            if g.sig.unmangled == nir.Sig.Extern(
              "scalanative_GC_helix_state"
            ) =>
          true
        case _ => false
      }
      assertTrue(
        "Nullable reference load compared against null must test null before loading evacActive",
        firstNullCompIdx >= 0 && firstEvacElemIdx > firstNullCompIdx
      )
      val extendArrayInsts = mainMethod(
        defns,
        "extendArray",
        Seq(
          nir.Type.Array(nir.Rt.Object),
          nir.Rt.Object,
          nir.Type.Array(nir.Rt.Object)
        )
      )
      assertFalse(
        "Store into array freshly returned by Arrays.copyOf must elide SATB barrier",
        hasHelixCallIn(extendArrayInsts, "scalanative_GC_helix_satb_barrier")
      )
      assertEquals(
        "Store into dynamic-length array returned by Arrays.copyOf must keep branchless card mark",
        1,
        countHelixStateFieldLoadsIn(extendArrayInsts, 8)
      )
      val initFromFactoryInsts = mainMethod(
        defns,
        "initFromFactory",
        Seq(nir.Rt.Object, nir.Type.Ref(nir.Global.Top("Box")))
      )
      assertFalse(
        "Store into fresh small young object returned by factory must elide SATB barrier",
        hasHelixCallIn(
          initFromFactoryInsts,
          "scalanative_GC_helix_satb_barrier"
        )
      )
      assertEquals(
        "Store into fresh small young object returned by factory must elide card mark",
        0,
        countHelixStateFieldLoadsIn(initFromFactoryInsts, 8) +
          countHelixStateFieldLoadsIn(initFromFactoryInsts, 7)
      )
      val initFromMaybeReuseInsts = mainMethod(
        defns,
        "initFromMaybeReuse",
        Seq(
          nir.Type.Bool,
          nir.Type.Ref(nir.Global.Top("Box")),
          nir.Rt.Object,
          nir.Type.Ref(nir.Global.Top("Box"))
        )
      )
      assertTrue(
        "Store into conditionally reused object must keep SATB barrier",
        hasHelixCallIn(
          initFromMaybeReuseInsts,
          "scalanative_GC_helix_satb_barrier"
        )
      )
      assertEquals(
        "Store into conditionally reused object must keep branchless card mark",
        1,
        countHelixStateFieldLoadsIn(initFromMaybeReuseInsts, 8)
      )
      val readOffHeapTagInsts = mainMethod(
        defns,
        "readOffHeapTag",
        Seq(
          nir.Type.Ref(nir.Global.Top("TagHolder")),
          nir.Type.Ref(nir.Global.Top("OffHeapTag"))
        )
      )
      assertFalse(
        "Closed-world off-heap-only sealed trait load must elide LVB",
        hasHelixCallIn(readOffHeapTagInsts, "scalanative_GC_helix_load_barrier")
      )
      val writeOffHeapTagInsts = mainMethod(
        defns,
        "writeOffHeapTag",
        Seq(
          nir.Type.Ref(nir.Global.Top("TagHolder")),
          nir.Type.Ref(nir.Global.Top("OffHeapTag")),
          nir.Type.Unit
        )
      )
      assertFalse(
        "Closed-world off-heap-only field store must elide SATB",
        hasHelixCallIn(
          writeOffHeapTagInsts,
          "scalanative_GC_helix_satb_barrier"
        )
      )
      assertEquals(
        "Closed-world off-heap-only field store must elide card mark",
        0,
        countHelixStateFieldLoadsIn(writeOffHeapTagInsts, 8) +
          countHelixStateFieldLoadsIn(writeOffHeapTagInsts, 7)
      )
      val writeOffHeapToAnyRefInsts = mainMethod(
        defns,
        "writeOffHeapTagToAnyRef",
        Seq(
          nir.Type.Ref(nir.Global.Top("Box")),
          nir.Type.Ref(nir.Global.Top("OffHeapTag")),
          nir.Type.Unit
        )
      )
      assertTrue(
        "Storing off-heap value into AnyRef slot must still emit SATB for old value",
        hasHelixCallIn(
          writeOffHeapToAnyRefInsts,
          "scalanative_GC_helix_satb_barrier"
        )
      )
      assertEquals(
        "Storing closed-world off-heap value into AnyRef slot must elide card mark",
        0,
        countHelixStateFieldLoadsIn(writeOffHeapToAnyRefInsts, 8) +
          countHelixStateFieldLoadsIn(writeOffHeapToAnyRefInsts, 7)
      )
      val moduleHolderLoadDefn = defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name == nir.Global
                .Top("ModuleHolder$")
                .member(nir.Sig.Generated("load")) =>
            d.insts
        }
        .getOrElse(sys.error("missing ModuleHolder$.load"))
      assertFalse(
        "Module$.load reading pinned static root slot must elide LVB",
        hasHelixCallIn(
          moduleHolderLoadDefn,
          "scalanative_GC_helix_load_barrier"
        )
      )
      assertEquals(
        "Module$.load reading pinned static root slot must not load evacActive",
        0,
        countHelixStateFieldLoadsIn(moduleHolderLoadDefn, 0)
      )
      val swapInsts = mainMethod(
        defns,
        "swap",
        Seq(nir.Type.Ref(nir.Global.Top("Box")), nir.Rt.Object, nir.Rt.Object)
      )
      assertEquals(
        "Heap-guaranteed class field store must use branchless cardTableBias (field 8)",
        1,
        countHelixStateFieldLoadsIn(swapInsts, 8)
      )
      assertTrue(
        "Helix biased card-mark store must use Monotonic (relaxed) atomicity for CAS(0->2) race freedom",
        swapInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Store(
                  nir.Type.Byte,
                  _,
                  nir.Val.Byte(1),
                  Some(nir.MemoryOrder.Monotonic)
                ),
                _
              ) =>
            true
          case _ => false
        }
      )
      assertEquals(
        "Heap-guaranteed class field store must not emit guarded cardTable (field 7) path",
        0,
        countHelixStateFieldLoadsIn(swapInsts, 7)
      )
      val setBaseHolderInsts = mainMethod(
        defns,
        "setBaseHolder",
        Seq(
          nir.Type.Ref(nir.Global.Top("BaseHolder")),
          nir.Rt.Object,
          nir.Type.Unit
        )
      )
      assertEquals(
        "Superclass of a module must NOT use branchless cardTableBias (field 8)",
        0,
        countHelixStateFieldLoadsIn(setBaseHolderInsts, 8)
      )
      assertEquals(
        "Superclass of a module must fall back to guarded cardTable (field 7)",
        1,
        countHelixStateFieldLoadsIn(setBaseHolderInsts, 7)
      )
      assertTrue(
        "Helix guarded card-mark store must use Monotonic (relaxed) atomicity for CAS(0->2) race freedom",
        setBaseHolderInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Store(
                  nir.Type.Byte,
                  _,
                  nir.Val.Byte(1),
                  Some(nir.MemoryOrder.Monotonic)
                ),
                _
              ) =>
            true
          case _ => false
        }
      )
      val setArrayElemInsts = mainMethod(
        defns,
        "setArrayElem",
        Seq(nir.Type.Array(nir.Rt.Object), nir.Rt.Object, nir.Type.Unit)
      )
      assertEquals(
        "Heap-guaranteed reference array store must use branchless cardTableBias (field 8)",
        1,
        countHelixStateFieldLoadsIn(setArrayElemInsts, 8)
      )
      val readFinalTwiceInsts = mainMethod(
        defns,
        "readFinalTwice",
        Seq(
          nir.Type.Ref(nir.Global.Top("Pair")),
          nir.Type.Array(nir.Rt.Object),
          nir.Rt.Object
        )
      )
      assertEquals(
        "Repeated final val reference reads in a safepoint-free region must coalesce to 1 LVB",
        1,
        countHelixCallsIn(
          readFinalTwiceInsts,
          "scalanative_GC_helix_load_barrier"
        )
      )
      val readTwoFinalsInsts = mainMethod(
        defns,
        "readTwoFinalsOneFlag",
        Seq(nir.Type.Ref(nir.Global.Top("Pair")), nir.Type.Bool)
      )
      assertEquals(
        "Distinct reference loads in one safepoint-free interval must share 1 evacActive load",
        1,
        countHelixStateFieldLoadsIn(readTwoFinalsInsts, 0)
      )
      val readAcrossCallInsts = mainMethod(
        defns,
        "readFinalAcrossCall",
        Seq(nir.Type.Ref(nir.Global.Top("Pair")), nir.Type.Bool)
      )
      assertEquals(
        "An intervening call must invalidate cached final val & evacActive state",
        2,
        countHelixCallsIn(
          readAcrossCallInsts,
          "scalanative_GC_helix_load_barrier"
        )
      )
      assertEquals(
        "An intervening call must reload evacActive after returning",
        2,
        countHelixStateFieldLoadsIn(readAcrossCallInsts, 0)
      )
      val pureLeafInsts = mainMethod(
        defns,
        "pureLeafHelper",
        Seq(nir.Type.Int, nir.Type.Int)
      )
      assertFalse(
        "Helix straight-line leaf helper must omit redundant method-entry GCYield",
        hasHelixCallIn(pureLeafInsts, "scalanative_GC_yield")
      )
      val readAcrossPureLeafInsts = mainMethod(
        defns,
        "readFinalAcrossPureLeaf",
        Seq(nir.Type.Ref(nir.Global.Top("Pair")), nir.Type.Int, nir.Type.Int)
      )
      assertEquals(
        "Non-inlined leaf call reloads evacActive instead of spilling callee-saved registers",
        2,
        countHelixStateFieldLoadsIn(readAcrossPureLeafInsts, 0)
      )
      val initAcrossPureLeafInsts = mainMethod(
        defns,
        "initFreshAcrossPureLeaf",
        Seq(nir.Rt.Object, nir.Type.Int, nir.Type.Ref(nir.Global.Top("Box")))
      )
      assertFalse(
        "Safepoint-free leaf call must preserve fresh young SATB elision",
        hasHelixCallIn(
          initAcrossPureLeafInsts,
          "scalanative_GC_helix_satb_barrier"
        )
      )
      assertEquals(
        "Safepoint-free leaf call must preserve fresh young card-mark elision",
        0,
        countHelixStateFieldLoadsIn(initAcrossPureLeafInsts, 8) +
          countHelixStateFieldLoadsIn(initAcrossPureLeafInsts, 7)
      )
      val readAcrossMutLeafInsts = mainMethod(
        defns,
        "readFinalAcrossMutatingLeaf",
        Seq(
          nir.Type.Ref(nir.Global.Top("Pair")),
          nir.Type.Ref(nir.Global.Top("Box")),
          nir.Rt.Object,
          nir.Type.Bool
        )
      )
      assertEquals(
        "Mutating safepoint-free leaf call reloads evacActive cleanly without callee-saved spills",
        2,
        countHelixStateFieldLoadsIn(readAcrossMutLeafInsts, 0)
      )
      assertEquals(
        "Mutating safepoint-free leaf call must conservatively invalidate cached final field",
        2,
        countHelixCallsIn(
          readAcrossMutLeafInsts,
          "scalanative_GC_helix_load_barrier"
        )
      )
      // Under strictExternCallSemantics (PR #5540), scalanative_GC_helix_*
      // helpers must NOT switch the mutator to Unmanaged mid-arraycopy.
      val arrayCopyDefns = defns.collect {
        case d: nir.Defn.Define
            if hasHelixCallIn(d.insts, "scalanative_GC_helix_arraycopy_refs") =>
          d
      }
      assertTrue(
        "Expected scalanative_GC_helix_arraycopy_refs call in lowered program",
        arrayCopyDefns.nonEmpty
      )
      arrayCopyDefns.foreach { d =>
        assertFalse(
          s"${d.name.show} must not switch mutator state around Helix arraycopy_refs",
          hasHelixCallIn(d.insts, "scalanative_GC_set_mutator_thread_state")
        )
      }
    }

    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.immix).withMultithreading(true)
    ) { defns =>
      assertFalse(
        "Immix GC must not emit Helix evacActive gate",
        hasHelixStateFieldLoad(defns, 0)
      )
      assertFalse(
        "Immix GC must not emit Helix LVB",
        hasHelixCall(defns, "scalanative_GC_helix_load_barrier")
      )
      assertFalse(
        "Immix GC must not emit Helix SATB barrier",
        hasHelixCall(defns, "scalanative_GC_helix_satb_barrier")
      )
    }

    // Programs forging custom off-heap objects via scalanative_object_set_rtti
    // (e.g. CustomGCRootsTest) must fall back from branchless cardTableBias
    // (field 8) to bounds-checked cardTable (field 7).
    val customOffHeapSources = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |@extern object CustomHeader {
           |  @name("scalanative_object_set_rtti")
           |  def setRtti(obj: Ptr[Byte], cls: Ptr[Byte]): Unit = extern
           |}
           |final class Node(var next: AnyRef)
           |object Main {
           |  @noinline def setNext(n: Node, v: AnyRef): Unit = n.next = v
           |  def main(args: Array[String]): Unit = {
           |    val buf = stackalloc[Byte](64)
           |    if (args.length < 0) CustomHeader.setRtti(buf, buf)
           |    val n = new Node(null)
           |    setNext(n, args)
           |  }
           |}""".stripMargin
    )
    lowered(
      entry = "Main",
      sources = customOffHeapSources,
      setupConfig = _.withGC(build.GC.helix)
        .withMultithreading(true)
        .withOptimize(true)
    ) { defns =>
      val setNextInsts = mainMethod(
        defns,
        "setNext",
        Seq(nir.Type.Ref(nir.Global.Top("Node")), nir.Rt.Object, nir.Type.Unit)
      )
      assertEquals(
        "Custom off-heap object forging must disable branchless cardTableBias (field 8)",
        0,
        countHelixStateFieldLoadsIn(setNextInsts, 8)
      )
      assertEquals(
        "Custom off-heap object forging must fall back to guarded cardTable (field 7)",
        1,
        countHelixStateFieldLoadsIn(setNextInsts, 7)
      )
    }

    // Double card table (JEP 522) STW pointer-swap soundness:
    // `cardTableBias` (field 8) must be cached within a safepoint-free block
    // (1 load for 2 consecutive stores) and reloaded after any safepoint call
    // (2 loads across a safepoint-capable call).
    val doubleCardSources = Map(
      "Main.scala" ->
        """|final class Pair(var a: AnyRef, var b: AnyRef)
           |object Main {
           |  @noinline def safepointHook(x: Int): AnyRef = new Array[AnyRef](x)
           |  @noinline def setTwoNoSafepoint(p: Pair, x: AnyRef, y: AnyRef): Unit = {
           |    p.a = x
           |    p.b = y
           |  }
           |  @noinline def setTwoAcrossSafepoint(p: Pair, x: AnyRef, n: Int): Unit = {
           |    p.a = x
           |    p.b = safepointHook(n)
           |  }
           |  def main(args: Array[String]): Unit = {
           |    val p = new Pair(null, null)
           |    setTwoNoSafepoint(p, args, args)
           |    setTwoAcrossSafepoint(p, args, args.length + 1)
           |  }
           |}""".stripMargin
    )
    lowered(
      entry = "Main",
      sources = doubleCardSources,
      setupConfig = _.withGC(build.GC.helix)
        .withMultithreading(true)
        .withOptimize(true)
    ) { defns =>
      val pairTy = nir.Type.Ref(nir.Global.Top("Pair"))
      val noSpInsts = mainMethod(
        defns,
        "setTwoNoSafepoint",
        Seq(pairTy, nir.Rt.Object, nir.Rt.Object, nir.Type.Unit)
      )
      assertEquals(
        "Safepoint-free consecutive stores must cache cardTableBias (1 load)",
        1,
        countHelixStateFieldLoadsIn(noSpInsts, 8)
      )
      val acrossSpInsts = mainMethod(
        defns,
        "setTwoAcrossSafepoint",
        Seq(pairTy, nir.Rt.Object, nir.Type.Int, nir.Type.Unit)
      )
      assertEquals(
        "Stores separated by a safepoint-capable call must reload cardTableBias (2 loads)",
        2,
        countHelixStateFieldLoadsIn(acrossSpInsts, 8)
      )
    }

    // Safepoint-free natural-loop header state preservation (single-threaded
    // mode has no backedge GCYield): a loop with zero allocations/calls reuses
    // the pre-loop cached evacActive flag (1 load total), while a loop with an
    // allocation must conservatively reload evacActive inside the loop (2 loads).
    val loopBarrierSources = Map(
      "Main.scala" ->
        """|final class Node(val item: AnyRef)
           |object Main {
           |  var lastNode: Node = null
           |  @noinline def scanSafepointFree(arr: Array[AnyRef], seed: Node): Int = {
           |    val first = seed.item
           |    var i = 0
           |    var hits = 0
           |    while (i < arr.length) {
           |      if (arr(i) eq first) hits += 1
           |      i += 1
           |    }
           |    hits
           |  }
           |  @noinline def scanWithAlloc(arr: Array[AnyRef], seed: Node): Int = {
           |    val first = seed.item
           |    var i = 0
           |    var hits = 0
           |    while (i < arr.length) {
           |      val tmp = new Node(arr(i))
           |      lastNode = tmp
           |      if (tmp.item eq first) hits += 1
           |      i += 1
           |    }
           |    hits
           |  }
           |  def main(args: Array[String]): Unit = {
           |    val n = new Node(args)
           |    val arr = new Array[AnyRef](args.length + 1)
           |    arr(0) = args
           |    println(scanSafepointFree(arr, n))
           |    println(scanWithAlloc(arr, n))
           |  }
           |}""".stripMargin
    )
    lowered(
      entry = "Main",
      sources = loopBarrierSources,
      setupConfig = _.withGC(build.GC.helix)
        .withMultithreading(false)
        .withOptimize(true)
    ) { defns =>
      val nodeTy = nir.Type.Ref(nir.Global.Top("Node"))
      val arrTy = nir.Type.Array(nir.Rt.Object)
      val sfLoopInsts = mainMethod(
        defns,
        "scanSafepointFree",
        Seq(arrTy, nodeTy, nir.Type.Int)
      )
      assertEquals(
        "Safepoint-free natural loop must reuse pre-loop cached evacActive (1 load)",
        1,
        countHelixStateFieldLoadsIn(sfLoopInsts, 0)
      )
      val allocLoopInsts = mainMethod(
        defns,
        "scanWithAlloc",
        Seq(arrTy, nodeTy, nir.Type.Int)
      )
      assertEquals(
        "Loop containing an allocation must reload evacActive at loop header (2 loads)",
        2,
        countHelixStateFieldLoadsIn(allocLoopInsts, 0)
      )
    }
  }
}
