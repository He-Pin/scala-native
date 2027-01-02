package scala.scalanative.codegen

import org.junit.Assert._
import org.junit.Test

import scala.scalanative.{build, linker, nir}

class HelixLoweringTest extends CodeGenSpec {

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
        case nir.Inst.Let(
              _,
              nir.Op.Load(_, nir.Val.Local(id, _), _, _, _),
              _
            ) =>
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

    val EvacIdx = HelixBarriers.GCHelixStateEvacIdx.value
    val MarkingIdx = HelixBarriers.GCHelixStateMarkingIdx.value
    val CardTableIdx = HelixBarriers.GCHelixStateCardTableIdx.value
    val CardTableBiasIdx = HelixBarriers.GCHelixStateCardTableBiasIdx.value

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
        hasHelixStateFieldLoad(defns, EvacIdx)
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
        "Dynamic-length Arrayalloc (pre-dirtied on non-TLAB alloc) must elide post-write card mark",
        0,
        countHelixStateFieldLoadsIn(allocFreshDynArrInsts, CardTableBiasIdx) +
          countHelixStateFieldLoadsIn(allocFreshDynArrInsts, CardTableIdx)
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
        case nir.Inst.Let(
              _,
              nir.Op.Comp(
                nir.Comp.Ieq | nir.Comp.Ine,
                nir.Type.Int,
                _,
                nir.Val.Int(0)
              ),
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
        "Store into dynamic-length array returned by Arrays.copyOf (pre-dirtied on non-TLAB alloc) must elide card mark",
        0,
        countHelixStateFieldLoadsIn(extendArrayInsts, CardTableBiasIdx) +
          countHelixStateFieldLoadsIn(extendArrayInsts, CardTableIdx)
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
        countHelixStateFieldLoadsIn(initFromFactoryInsts, CardTableBiasIdx) +
          countHelixStateFieldLoadsIn(initFromFactoryInsts, CardTableIdx)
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
        countHelixStateFieldLoadsIn(initFromMaybeReuseInsts, CardTableBiasIdx)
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
        countHelixStateFieldLoadsIn(writeOffHeapTagInsts, CardTableBiasIdx) +
          countHelixStateFieldLoadsIn(writeOffHeapTagInsts, CardTableIdx)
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
        countHelixStateFieldLoadsIn(
          writeOffHeapToAnyRefInsts,
          CardTableBiasIdx
        ) +
          countHelixStateFieldLoadsIn(writeOffHeapToAnyRefInsts, CardTableIdx)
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
        countHelixStateFieldLoadsIn(moduleHolderLoadDefn, EvacIdx)
      )
      val swapInsts = mainMethod(
        defns,
        "swap",
        Seq(nir.Type.Ref(nir.Global.Top("Box")), nir.Rt.Object, nir.Rt.Object)
      )
      assertEquals(
        "Heap-guaranteed class field store must use branchless cardTableBias",
        1,
        countHelixStateFieldLoadsIn(swapInsts, CardTableBiasIdx)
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
                  Some(nir.MemoryOrder.Monotonic),
                  _,
                  _
                ),
                _
              ) =>
            true
          case _ => false
        }
      )
      assertEquals(
        "Heap-guaranteed class field store must not emit guarded cardTable path",
        0,
        countHelixStateFieldLoadsIn(swapInsts, CardTableIdx)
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
        "Superclass of an AllocImmortal non-constant module should use branchless cardTableBias",
        1,
        countHelixStateFieldLoadsIn(setBaseHolderInsts, CardTableBiasIdx)
      )
      assertEquals(
        "Superclass of an AllocImmortal non-constant module must not fall back to guarded cardTable",
        0,
        countHelixStateFieldLoadsIn(setBaseHolderInsts, CardTableIdx)
      )
      assertTrue(
        "Helix card-mark store on runtime module superclass must use Monotonic (relaxed) atomicity",
        setBaseHolderInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Store(
                  nir.Type.Byte,
                  _,
                  nir.Val.Byte(1),
                  Some(nir.MemoryOrder.Monotonic),
                  _,
                  _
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
        "Heap-guaranteed reference array store must use branchless cardTableBias",
        1,
        countHelixStateFieldLoadsIn(setArrayElemInsts, CardTableBiasIdx)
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
        countHelixStateFieldLoadsIn(initAcrossPureLeafInsts, CardTableBiasIdx) +
          countHelixStateFieldLoadsIn(initAcrossPureLeafInsts, CardTableIdx)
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
        "Custom off-heap object forging must disable branchless cardTableBias",
        0,
        countHelixStateFieldLoadsIn(setNextInsts, CardTableBiasIdx)
      )
      assertEquals(
        "Custom off-heap object forging must fall back to guarded cardTable",
        1,
        countHelixStateFieldLoadsIn(setNextInsts, CardTableIdx)
      )
      assertTrue(
        "Helix guarded card-mark store must use Monotonic (relaxed) atomicity for CAS(0->2) race freedom",
        setNextInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Store(
                  nir.Type.Byte,
                  _,
                  nir.Val.Byte(1),
                  Some(nir.MemoryOrder.Monotonic),
                  _,
                  _
                ),
                _
              ) =>
            true
          case _ => false
        }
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
        countHelixStateFieldLoadsIn(noSpInsts, CardTableBiasIdx)
      )
      val acrossSpInsts = mainMethod(
        defns,
        "setTwoAcrossSafepoint",
        Seq(pairTy, nir.Rt.Object, nir.Type.Int, nir.Type.Unit)
      )
      assertEquals(
        "Stores separated by a safepoint-capable call must reload cardTableBias (2 loads)",
        2,
        countHelixStateFieldLoadsIn(acrossSpInsts, CardTableBiasIdx)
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

    // #5823 nir.Op.Lambda stack-allocated & heap-allocated capture barriers:
    // non-escaping capturing lambdas allocated on the stack via
    // LambdaEscapeAnalysis must NEVER emit unchecked cardTableBias stores
    // (field 8), and fresh heap-allocated lambdas must elide SATB/card init
    // barriers.
    val lambdaBarrierSources = Map(
      "Main.scala" ->
        """|object Main {
           |  var sink: AnyRef => Int = null
           |  @noinline def run(f: AnyRef => Int, x: AnyRef): Int = f(x)
           |  @noinline def useStackLambda(cap: AnyRef, x: AnyRef): Int =
           |    run(y => if (y eq cap) 1 else 0, x)
           |  @noinline def makeHeapLambda(cap: AnyRef): AnyRef => Int =
           |    y => if (y eq cap) 1 else 0
           |  def main(args: Array[String]): Unit = {
           |    val a: AnyRef = new Object()
           |    val b: AnyRef = new Object()
           |    println(useStackLambda(a, b))
           |    sink = makeHeapLambda(a)
           |    println(sink(b))
           |  }
           |}""".stripMargin
    )
    lowered(
      entry = "Main",
      sources = lambdaBarrierSources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withOptimize(true)
        .withMultithreading(true)
    ) { defns =>
      val stackInsts = mainMethod(
        defns,
        "useStackLambda",
        Seq(nir.Rt.Object, nir.Rt.Object, nir.Type.Int)
      )
      val hasStackSlot = stackInsts.exists {
        case nir.Inst.Let(_, _: nir.Op.Stackalloc, _) => true
        case _                                        => false
      }
      assertTrue(
        "Expected LambdaEscapeAnalysis to stack-allocate non-escaping capturing lambda",
        hasStackSlot
      )
      assertEquals(
        "Stack-allocated capturing lambda must NEVER emit unchecked cardTableBias stores",
        0,
        countHelixStateFieldLoadsIn(stackInsts, CardTableBiasIdx)
      )
      assertEquals(
        "Stack-allocated capturing lambda must elide cardTable writes on capture init",
        0,
        countHelixStateFieldLoadsIn(stackInsts, CardTableIdx)
      )
      assertEquals(
        "Stack-allocated capturing lambda must elide SATB pre-write barriers on capture init",
        0,
        countHelixStateFieldLoadsIn(stackInsts, MarkingIdx)
      )
      assertFalse(
        "Stack-allocated capturing lambda must not call SATB slow path",
        hasHelixCallIn(stackInsts, "scalanative_GC_helix_satb_barrier") ||
          hasHelixCallIn(
            stackInsts,
            "scalanative_GC_helix_satb_barrier_wide"
          ) ||
          hasHelixCallIn(stackInsts, "scalanative_GC_helix_satb_fast") ||
          hasHelixCallIn(stackInsts, "scalanative_GC_helix_satb_wide_fast")
      )
      assertFalse(
        "Stack-allocated capturing lambda must not call card slow path",
        hasHelixCallIn(stackInsts, "scalanative_GC_helix_card_fast")
      )

      val fn1Ty = nir.Type.Ref(nir.Global.Top("scala.Function1"))
      val heapInsts = mainMethod(
        defns,
        "makeHeapLambda",
        Seq(nir.Rt.Object, fn1Ty)
      )
      assertEquals(
        "Fresh heap-allocated capturing lambda must elide cardTableBias on capture init",
        0,
        countHelixStateFieldLoadsIn(heapInsts, CardTableBiasIdx)
      )
      assertEquals(
        "Fresh heap-allocated capturing lambda must elide SATB on capture init",
        0,
        countHelixStateFieldLoadsIn(heapInsts, MarkingIdx)
      )
      assertFalse(
        "Fresh heap-allocated capturing lambda must not call SATB or card slow paths on capture init",
        hasHelixCallIn(heapInsts, "scalanative_GC_helix_satb_barrier") ||
          hasHelixCallIn(heapInsts, "scalanative_GC_helix_satb_barrier_wide") ||
          hasHelixCallIn(heapInsts, "scalanative_GC_helix_satb_fast") ||
          hasHelixCallIn(heapInsts, "scalanative_GC_helix_satb_wide_fast") ||
          hasHelixCallIn(heapInsts, "scalanative_GC_helix_card_fast")
      )
    }

    // AllocImmortal runtime module singletons:
    // Non-constant `object` singletons are allocated via
    // `scalanative_GC_helix_alloc_immortal` into permanently pinned Old/Humongous
    // regions (never in Young or Old Evacuation CSet).
    // 1. Loads of a field whose static type is a runtime module elide LVB (0 evacActive loads).
    // 2. Storing a runtime module into a heap AnyRef field keeps SATB (overwritten
    //    slot may be a heap ref) while eliding post-write Card Mark (0 cardTableBias/cardTable).
    // 3. Storing a heap ref into the runtime module's own `var` field uses the
    //    branchless 2-instruction `cardTableBias` fast path (field 8 >= 1, checked field 7 == 0).
    // 4. Single-threaded builds lower `<module>.load` via `scalanative_GC_helix_alloc_immortal`.
    val immortalModuleSources = Map(
      "Main.scala" ->
        """|object RuntimeMod {
           |  var holder: AnyRef = new Object()
           |}
           |object CloneableMod extends Cloneable {
           |  var tag: Int = 1
           |  override def clone(): AnyRef = super.clone()
           |}
           |final class Box(
           |    var mod: RuntimeMod.type,
           |    var any: AnyRef,
           |    var cmod: CloneableMod.type
           |)
           |object Main {
           |  @noinline def readMod(b: Box): RuntimeMod.type = b.mod
           |  @noinline def readAny(b: Box): AnyRef = b.any
           |  @noinline def readCloneableMod(b: Box): CloneableMod.type = b.cmod
           |  @noinline def storeModIntoAny(b: Box, m: RuntimeMod.type): Unit = {
           |    b.any = m
           |  }
           |  @noinline def storeCloneableModIntoAny(
           |      b: Box,
           |      m: CloneableMod.type
           |  ): Unit = {
           |    b.any = m
           |  }
           |  @noinline def writeModVar(v: AnyRef): Unit = {
           |    RuntimeMod.holder = v
           |  }
           |  def main(args: Array[String]): Unit = {
           |    val cloned = CloneableMod.clone().asInstanceOf[CloneableMod.type]
           |    val b = new Box(RuntimeMod, new Object(), cloned)
           |    val m = readMod(b)
           |    storeModIntoAny(b, m)
           |    storeCloneableModIntoAny(b, readCloneableMod(b))
           |    writeModVar(new Object())
           |    println(readAny(b) eq RuntimeMod)
           |    println(RuntimeMod.holder != null)
           |  }
           |}""".stripMargin
    )
    lowered(
      entry = "Main",
      sources = immortalModuleSources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withOptimize(true)
        .withMultithreading(true)
    ) { defns =>
      val boxTy = nir.Type.Ref(nir.Global.Top("Box"))
      val modTy = nir.Type.Ref(nir.Global.Top("RuntimeMod$"))
      val cmodTy = nir.Type.Ref(nir.Global.Top("CloneableMod$"))
      val readModInsts = mainMethod(defns, "readMod", Seq(boxTy, modTy))
      assertEquals(
        "Loading a field of AllocImmortal runtime module type must elide LVB",
        0,
        countHelixStateFieldLoadsIn(readModInsts, 0)
      )
      assertFalse(
        "Loading a field of AllocImmortal runtime module type must not call load_barrier",
        hasHelixCallIn(readModInsts, "scalanative_GC_helix_load_barrier")
      )
      assertFalse(
        "Loading a field of AllocImmortal runtime module type must not call load_barrier_fast",
        hasHelixCallIn(readModInsts, "scalanative_GC_helix_load_barrier_fast")
      )

      // Negative control 1: AnyRef-typed load must still emit LVB even if it holds RuntimeMod.
      val readAnyInsts = mainMethod(defns, "readAny", Seq(boxTy, nir.Rt.Object))
      assertTrue(
        "Loading an AnyRef-typed field must retain LVB even when storing an immortal module",
        countHelixStateFieldLoadsIn(readAnyInsts, 0) >= 1 &&
          hasHelixCallIn(readAnyInsts, "scalanative_GC_helix_load_barrier")
      )

      // Negative control 2: Cloneable module can be cloned into movable Young TLAB via
      // Object.__clone() -> must retain BOTH LVB on typed loads and card mark on stores.
      val readCloneableInsts =
        mainMethod(defns, "readCloneableMod", Seq(boxTy, cmodTy))
      assertTrue(
        "Loading a Cloneable module field must retain LVB (clones live in movable Young TLAB)",
        countHelixStateFieldLoadsIn(readCloneableInsts, 0) >= 1 &&
          hasHelixCallIn(
            readCloneableInsts,
            "scalanative_GC_helix_load_barrier"
          )
      )
      val storeCloneableInsts = mainMethod(
        defns,
        "storeCloneableModIntoAny",
        Seq(boxTy, cmodTy, nir.Type.Unit)
      )
      assertTrue(
        "Storing a Cloneable module into AnyRef must retain post-write card mark",
        countHelixStateFieldLoadsIn(storeCloneableInsts, CardTableBiasIdx) >= 1
      )

      val storeModInsts =
        mainMethod(defns, "storeModIntoAny", Seq(boxTy, modTy, nir.Type.Unit))
      assertTrue(
        "Storing an AllocImmortal runtime module into an AnyRef field must retain SATB gate + slow path for overwritten slot",
        countHelixStateFieldLoadsIn(storeModInsts, MarkingIdx) >= 1 &&
          hasHelixCallIn(storeModInsts, "scalanative_GC_helix_satb_barrier")
      )
      assertEquals(
        "Storing an AllocImmortal runtime module into an AnyRef field must elide unchecked cardTableBias",
        0,
        countHelixStateFieldLoadsIn(storeModInsts, CardTableBiasIdx)
      )
      assertEquals(
        "Storing an AllocImmortal runtime module into an AnyRef field must elide checked cardTable",
        0,
        countHelixStateFieldLoadsIn(storeModInsts, CardTableIdx)
      )
      assertFalse(
        "Storing an AllocImmortal runtime module must not call card slow path",
        hasHelixCallIn(storeModInsts, "scalanative_GC_helix_card_fast")
      )

      val writeModVarInsts =
        mainMethod(defns, "writeModVar", Seq(nir.Rt.Object, nir.Type.Unit))
      assertTrue(
        "Writing a heap ref into a runtime module's own var field must retain SATB for overwritten slot",
        countHelixStateFieldLoadsIn(writeModVarInsts, MarkingIdx) >= 1 &&
          hasHelixCallIn(writeModVarInsts, "scalanative_GC_helix_satb_barrier")
      )
      assertTrue(
        "Writing a heap ref into a runtime module's own var field should use unchecked 2-inst cardTableBias",
        countHelixStateFieldLoadsIn(writeModVarInsts, CardTableBiasIdx) >= 1
      )
      assertEquals(
        "Writing a heap ref into a runtime module's own var field should not fall back to checked cardTable",
        0,
        countHelixStateFieldLoadsIn(writeModVarInsts, CardTableIdx)
      )

      // MT build: RuntimeMod$.load delegates to `__scalanative_loadModule` (which
      // calls `scalanative_GC_helix_alloc_immortal` in module_load.c).
      val mtLoadName =
        nir.Global.Top("RuntimeMod$").member(nir.Sig.Generated("load"))
      val mtLoadDefn = defns.collectFirst {
        case d: nir.Defn.Define if d.name == mtLoadName => d
      }
      assertTrue(
        "Expected RuntimeMod$.load definition in multithreaded build",
        mtLoadDefn.isDefined
      )
      assertTrue(
        "Multithreaded RuntimeMod$.load must delegate to __scalanative_loadModule (AllocImmortal)",
        hasHelixCallIn(mtLoadDefn.get.insts, "__scalanative_loadModule")
      )

      // An access reads the finished instance in place and calls `load` only
      // when there is none. `load` is the only one to publish it, and only
      // where it returns the instance that it found in the slot.
      val ready =
        nir.Global.Top("RuntimeMod$").member(nir.Sig.Generated("ready"))
      def readyLoads(insts: Seq[nir.Inst]): Int = insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Load(
                _,
                nir.Val.Global(`ready`, _),
                Some(nir.MemoryOrder.Acquire),
                _,
                _
              ),
              _
            ) =>
          true
        case _ => false
      }
      def loadCalls(insts: Seq[nir.Inst]): Int = insts.count {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(n, _), _), _) =>
          n == mtLoadName
        case _ => false
      }
      assertEquals("reads of `ready`", 1, readyLoads(writeModVarInsts))
      assertEquals("calls of `load`", 1, loadCalls(writeModVarInsts))
      val publishing = defns.collect {
        case d: nir.Defn.Define =>
          d.insts.collect {
            case nir.Inst.Let(
                  _,
                  nir.Op.Store(_, nir.Val.Global(`ready`, _), v, order, _, _),
                  _
                ) =>
              (d.name, v, order)
          }
      }.flatten
      // The first block that returns, after the check of the type information
      // of the object in the slot, returns that object
      val found = mtLoadDefn.get.insts.collectFirst {
        case nir.Inst.Ret(v) => v
      }.get
      assertEquals(
        "stores to `ready`",
        Seq[(nir.Global, nir.Val, Option[nir.MemoryOrder])](
          (mtLoadName, found, Some(nir.MemoryOrder.Release))
        ),
        publishing
      )
      val (publishBlock, _) = mtLoadDefn.get.insts.span {
        case _: nir.Inst.Ret => false
        case _               => true
      }
      assertFalse(
        "publishes only without having constructed anything",
        hasHelixCallIn(publishBlock, "__scalanative_loadModule")
      )
      assertTrue(
        "publishes before the first return",
        publishBlock.exists {
          case nir.Inst
                .Let(_, nir.Op.Store(_, nir.Val.Global(n, _), _, _, _, _), _) =>
            n == ready
          case _ => false
        }
      )
    }

    // Single-threaded build: RuntimeMod$.load must also allocate via
    // scalanative_GC_helix_alloc_immortal so barrier elision holds in ST mode.
    lowered(
      entry = "Main",
      sources = immortalModuleSources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withOptimize(true)
        .withMultithreading(false)
    ) { defns =>
      val loadName =
        nir.Global.Top("RuntimeMod$").member(nir.Sig.Generated("load"))
      val loadDefn = defns.collectFirst {
        case d: nir.Defn.Define if d.name == loadName => d
      }
      assertTrue(
        "Expected RuntimeMod$.load definition in single-threaded build",
        loadDefn.isDefined
      )
      assertFalse(
        "A single-threaded access calls `load`",
        defns.exists(
          _.name ==
            nir.Global.Top("RuntimeMod$").member(nir.Sig.Generated("ready"))
        )
      )
      assertTrue(
        "Single-threaded RuntimeMod$.load must call scalanative_GC_helix_alloc_immortal",
        hasHelixCallIn(
          loadDefn.get.insts,
          "scalanative_GC_helix_alloc_immortal"
        )
      )
    }
  }

  @Test def helixCompressedReferencesLayoutAndLowering(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import java.util.concurrent.atomic.AtomicReference
           |final class Pair(var a: AnyRef, var b: AnyRef)
           |final class HashNode(
           |    val hash: Int,
           |    var key: AnyRef,
           |    var value: AnyRef,
           |    var next: HashNode
           |)
           |object Main {
           |  var sink: AnyRef = null
           |  @noinline def readNext(n: HashNode): HashNode = n.next
           |  @noinline def writeNext(n: HashNode, nxt: HashNode): Unit = n.next = nxt
           |  @noinline def clearNext(n: HashNode): Unit = n.next = null
           |  @noinline def readKey(n: HashNode): AnyRef = n.key
           |  @noinline def readArr(arr: Array[AnyRef], i: Int): AnyRef = arr(i)
           |  @noinline def writeArr(arr: Array[AnyRef], i: Int, v: AnyRef): Unit =
           |    arr(i) = v
           |  @noinline def readStringChar(s: String, i: Int): Char = s.charAt(i)
           |  @noinline def atomicSwap(
           |      ref: AtomicReference[AnyRef],
           |      expect: AnyRef,
           |      update: AnyRef
           |  ): AnyRef = {
           |    val cur = ref.getAcquire()
           |    if (cur eq expect) {
           |      if (ref.compareAndSet(expect, update)) ref.getAndSet(cur)
           |      else { ref.lazySet(update); cur }
           |    } else {
           |      ref.lazySet(update)
           |      cur
           |    }
           |  }
           |  @noinline def runLambda(f: AnyRef => Int, x: AnyRef): Int = f(x)
           |  @noinline def stackLambda(cap: AnyRef, x: AnyRef): Int =
           |    runLambda(y => if (y eq cap) 1 else 0, x)
           |  def main(args: Array[String]): Unit = {
           |    val p = new Pair(args, "lit")
           |    val n = new HashNode(1, if (args.isEmpty) p else "static-key", "v", null)
           |    writeNext(n, n)
           |    clearNext(n)
           |    val arr = new Array[AnyRef](4)
           |    writeArr(arr, 0, readNext(n))
           |    sink = readArr(arr, 0)
           |    val ar = new AtomicReference[AnyRef](p)
           |    println(atomicSwap(ar, p, readKey(n)))
           |    println(readStringChar("hello", args.length))
           |    println(stackLambda(p, args))
           |    val boxedI: AnyRef = java.lang.Integer.valueOf(args.length)
           |    val boxedL: AnyRef = java.lang.Long.valueOf(args.length.toLong)
           |    sink = boxedI
           |    sink = boxedL
           |  }
           |}""".stripMargin
    )

    def hasHelixCallIn(insts: Seq[nir.Inst], sym: String): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }

    def hasHelixPinIn(insts: Seq[nir.Inst]): Boolean =
      hasHelixCallIn(insts, "scalanative_GC_helix_pin_ref_reg") ||
        hasHelixCallIn(insts, "scalanative_GC_helix_pin_ref_reg_nonnull")

    def countStateFieldLoads(insts: Seq[nir.Inst], fieldIdx: Int): Int = {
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
            ) && idx == fieldIdx =>
          n
      }.toSet
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Load(_, nir.Val.Local(id, _), _, _, _),
              _
            ) =>
          ptrIds.contains(id)
        case _ => false
      }
    }

    val HeapDecodeBaseIdx = HelixBarriers.GCHelixStateHeapDecodeBaseIdx.value
    val StaticDecodeBaseIdx =
      HelixBarriers.GCHelixStateStaticDecodeBaseIdx.value

    // 1. Default 64-bit Helix (< 31 GiB) enables 32-bit compressed references.
    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) {
      case (config, optimized) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val meta: Metadata = new Metadata(optimized, config, proxies)

        assertTrue(
          "Helix 64-bit default heap must enable compressed references",
          meta.usesCompressedRefs
        )

        val pairCls =
          optimized.infos(nir.Global.Top("Pair")).asInstanceOf[linker.Class]
        val nodeCls =
          optimized.infos(nir.Global.Top("HashNode")).asInstanceOf[linker.Class]
        val strCls =
          optimized.infos(nir.Rt.StringName).asInstanceOf[linker.Class]

        // 8B header + 4B + 4B = 16B (vs 24B wide)
        assertEquals("Compressed Pair size", 16L, meta.layout(pairCls).size)
        // 8B header + 4B Int + 4B + 4B + 4B = 24B (vs 40B wide)
        assertEquals("Compressed HashNode size", 24L, meta.layout(nodeCls).size)
        // String stays 32B with wide `value` marked by WideRefOffsetBit
        assertEquals("String size unchanged", 32L, meta.layout(strCls).size)
        assertTrue(
          "String must stay in wideRefClasses",
          meta.usesWideRefFields(nir.Rt.StringName)
        )
        val strOffsets = meta.layout(strCls).referenceOffsetsValue match {
          case nir.Val.Const(nir.Val.ArrayValue(_, vals)) =>
            vals.collect { case nir.Val.Int(v) => v }
          case other =>
            fail(s"Unexpected String reference offsets: $other"); Nil
        }
        val strStrong = strOffsets.takeWhile(_ != -1)
        assertTrue(
          "String strong ref offsets must carry WideRefOffsetBit (0x40000000)",
          strStrong.nonEmpty &&
            strStrong.forall(o =>
              (o & CompressedReferences.WideRefOffsetBit) != 0
            )
        )

        // Stack-allocated capturing lambda shape must stay wide 64-bit so
        // conservative stack scanning sees wide pointers.
        val stackLambdaClasses = meta.stackAllocatedLambdas.valuesIterator
          .filter(_.isAllocated)
          .flatMap { lm =>
            val buf = scala.collection.mutable.ArrayBuffer.empty[linker.Class]
            lm.foreachValue(buf += _)
            buf
          }
          .toSeq
        assertTrue(
          "Expected stack-allocated capturing lambda",
          stackLambdaClasses.nonEmpty
        )
        stackLambdaClasses.foreach { lcls =>
          assertTrue(
            s"Stack-allocated lambda ${lcls.name.id} must use wide reference fields",
            meta.usesWideRefFields(lcls.name)
          )
          lcls.parent.foreach { shape =>
            if (shape.name != nir.Rt.Object.name) {
              assertTrue(
                s"Stack-allocated lambda shape ${shape.name.id} must use wide reference fields",
                meta.usesWideRefFields(shape.name)
              )
            }
          }
        }
    }

    // 2. Verify lowered IR: branchless heap-only vs general decode/encode,
    //    4B ObjectArray access, constant 0 null store, wide String barrier,
    //    and compressed AtomicRef lowering.
    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) { defns =>
      val nodeTy = nir.Type.Ref(nir.Global.Top("HashNode"))
      val arrTy = nir.Type.Array(nir.Rt.Object)

      val readNextInsts = mainMethod(defns, "readNext", Seq(nodeTy, nodeTy))
      assertTrue(
        "Compressed HashNode.next load must load 32-bit Int slot",
        readNextInsts.exists {
          case nir.Inst.Let(_, nir.Op.Load(nir.Type.Int, _, _, nir.MemoryAccess.Field, _), _) => true
          case _                                                                              => false
        }
      )
      assertTrue(
        "Heap-only HashNode.next decode must load heapDecodeBase",
        countStateFieldLoads(readNextInsts, HeapDecodeBaseIdx) >= 1
      )
      assertEquals(
        "Heap-only HashNode.next decode must elide staticDecodeBase",
        0,
        countStateFieldLoads(readNextInsts, StaticDecodeBaseIdx)
      )
      assertFalse(
        "Program without off-heap dynamic objects must elide decompress_offheap",
        hasHelixCallIn(readNextInsts, "scalanative_GC_helix_decompress_offheap")
      )

      val readKeyInsts =
        mainMethod(defns, "readKey", Seq(nodeTy, nir.Rt.Object))
      assertTrue(
        "General AnyRef decode must load both heapDecodeBase and staticDecodeBase",
        countStateFieldLoads(readKeyInsts, HeapDecodeBaseIdx) >= 1 &&
          countStateFieldLoads(readKeyInsts, StaticDecodeBaseIdx) >= 1
      )
      assertFalse(
        "General AnyRef decode without SafeZone/set_rtti must stay branchless (no decompress_offheap)",
        hasHelixCallIn(readKeyInsts, "scalanative_GC_helix_decompress_offheap")
      )

      val clearNextInsts =
        mainMethod(defns, "clearNext", Seq(nodeTy, nir.Type.Unit))
      assertTrue(
        "Storing null into compressed field must emit constant Int(0)",
        clearNextInsts.exists {
          case nir.Inst
                .Let(_, nir.Op.Store(nir.Type.Int, _, nir.Val.Int(0), _, nir.MemoryAccess.Field, _), _) =>
            true
          case _ => false
        }
      )
      assertEquals(
        "Storing null into compressed field must not load heapDecodeBase",
        0,
        countStateFieldLoads(clearNextInsts, HeapDecodeBaseIdx)
      )
      val writeNextInsts =
        mainMethod(defns, "writeNext", Seq(nodeTy, nodeTy, nir.Type.Unit))
      assertTrue(
        "Compressed readNext must emit pin_ref_reg at decode boundary",
        hasHelixPinIn(readNextInsts)
      )
      assertTrue(
        "Compressed writeNext must emit pin_ref_reg at encode boundary",
        hasHelixPinIn(writeNextInsts)
      )
      assertFalse(
        "Compressed clearNext (null literal store) must not emit pin_ref_reg",
        hasHelixPinIn(clearNextInsts)
      )

      // 2a. Verify Wave 1.4 compressed-ref fast paths:
      //   - pre-decode `enc == 0` check before heapDecodeBase on nullable loads
      //   - single cached heapDecodeBase across multi-field safepoint-free reads
      //   - ThinLTO-safe pin_ref_reg elision for intra-block safepoint-free
      //     dereferences and fresh/loaded encodes, while preserving pin_ref_reg
      //     across safepoint calls and escaping returns.
      val optSources = Map(
        "Main.scala" ->
          """|import scala.scalanative.runtime.{Intrinsics, toRawPtr}
             |import scala.scalanative.unsafe.stackalloc
             |final class Leaf(var tag: Int, var a: Leaf, var b: Leaf)
             |final class FinalHolder(val item: Leaf)
             |object Main {
             |  var sink: Leaf = null
             |  @noinline def sideEffect(): Unit = { sink = new Leaf(0, null, null) }
             |  @noinline def checkNullableThenUse(x: Leaf): Int = {
             |    val a = x.a
             |    if (a != null) a.tag else -1
             |  }
             |  @noinline def readTwoFieldsTagSum(x: Leaf): Int = {
             |    x.a.tag + x.b.tag
             |  }
             |  @noinline def storeFreshChild(x: Leaf): Unit = {
             |    val freshChild = new Leaf(7, null, null)
             |    x.a = freshChild
             |  }
             |  @noinline def copyChildSameBlock(x: Leaf, y: Leaf): Unit = {
             |    val c = x.a
             |    y.b = c
             |  }
             |  @noinline def keepPinAcrossCall(x: Leaf, y: Leaf): Unit = {
             |    val c = x.a
             |    sideEffect()
             |    y.b = c
             |  }
             |  @noinline def keepPinForEscapingRawFieldPtr(x: Leaf): Int = {
             |    val r = x.a
             |    val p = Intrinsics.classFieldRawPtr(r, "tag")
             |    sideEffect()
             |    Intrinsics.loadInt(p)
             |  }
             |  @noinline def keepPinForCachedFinalFieldAcrossCall(h: FinalHolder): Int = {
             |    val a = h.item
             |    val t1 = a.tag
             |    val b = h.item
             |    sideEffect()
             |    t1 + b.tag
             |  }
             |  @noinline def keepEncodePinForStackReload(p: Leaf, dst: Leaf): Unit = {
             |    val slot = stackalloc[Leaf]()
             |    !slot = p
             |    sideEffect()
             |    val reloaded = !slot
             |    dst.a = reloaded
             |  }
             |  @noinline def keepPinForLaunderedInttoptrStore(x: Leaf): Int = {
             |    val slot = stackalloc[Byte](64)
             |    val addr = Intrinsics.castRawPtrToLong(toRawPtr(slot))
             |    val laundered = Intrinsics
             |      .castRawPtrToObject(Intrinsics.castLongToRawPtr(addr))
             |      .asInstanceOf[Leaf]
             |    val c = x.a
             |    laundered.b = c
             |    sideEffect()
             |    laundered.b.tag
             |  }
             |  def main(args: Array[String]): Unit = {
             |    val leaf = new Leaf(1, new Leaf(2, null, null), new Leaf(3, null, null))
             |    val holder = new FinalHolder(leaf)
             |    println(checkNullableThenUse(leaf))
             |    println(readTwoFieldsTagSum(leaf))
             |    storeFreshChild(leaf)
             |    copyChildSameBlock(leaf, leaf)
             |    keepPinAcrossCall(leaf, leaf)
             |    println(keepPinForEscapingRawFieldPtr(leaf))
             |    println(keepPinForCachedFinalFieldAcrossCall(holder))
             |    keepEncodePinForStackReload(leaf, leaf)
             |    println(keepPinForLaunderedInttoptrStore(leaf))
             |  }
             |}""".stripMargin
      )
      lowered(
        entry = "Main",
        sources = optSources,
        setupConfig = _.withGC(build.GC.helix)
          .withMode(build.Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
      ) { optDefns =>
        val leafTy = nir.Type.Ref(nir.Global.Top("Leaf"))
        val checkNullInsts =
          mainMethod(
            optDefns,
            "checkNullableThenUse",
            Seq(leafTy, nir.Type.Int)
          )
        val encZeroCmpIdx = checkNullInsts.indexWhere {
          case nir.Inst.Let(
                _,
                nir.Op.Comp(nir.Comp.Ieq, nir.Type.Int, _, nir.Val.Int(0)),
                _
              ) =>
            true
          case _ => false
        }
        val firstHeapBaseElemIdx = checkNullInsts.indexWhere {
          case nir.Inst.Let(
                _,
                nir.Op.Elem(
                  _,
                  nir.Val.Global(g: nir.Global.Member, _),
                  Seq(_, nir.Val.Int(idx))
                ),
                _
              )
              if g.sig.unmangled == nir.Sig.Extern(
                "scalanative_GC_helix_state"
              ) && idx == HeapDecodeBaseIdx =>
            true
          case _ => false
        }
        assertTrue(
          "Compressed nullable load compared against null must test `enc == 0` BEFORE loading heapDecodeBase",
          encZeroCmpIdx >= 0 && firstHeapBaseElemIdx > encZeroCmpIdx
        )

        val twoFieldsInsts =
          mainMethod(optDefns, "readTwoFieldsTagSum", Seq(leafTy, nir.Type.Int))
        assertEquals(
          "Compressed heap loads must reload heapDecodeBase from L1-hot HelixBarrierState instead of pinning a callee-saved spill register across ops",
          2,
          countStateFieldLoads(twoFieldsInsts, HeapDecodeBaseIdx)
        )
        assertFalse(
          "Intra-block safepoint-free compressed dereferences must elide pin_ref_reg",
          hasHelixPinIn(twoFieldsInsts)
        )

        val storeFreshInsts =
          mainMethod(optDefns, "storeFreshChild", Seq(leafTy, nir.Type.Unit))
        assertFalse(
          "Encoding a freshly allocated object before any safepoint must elide pin_ref_reg",
          hasHelixPinIn(storeFreshInsts)
        )
        assertFalse(
          "Encoding a provably non-null fresh allocation must elide the `addr != 0` null mask",
          storeFreshInsts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op.Comp(nir.Comp.Ine, nir.Type.Size, _, nir.Val.Size(0)),
                  _
                ) =>
              true
            case _ => false
          }
        )

        val copyChildInsts = mainMethod(
          optDefns,
          "copyChildSameBlock",
          Seq(leafTy, leafTy, nir.Type.Unit)
        )
        assertFalse(
          "Copying a compressed field in one safepoint-free block must elide both decode & encode pin_ref_reg",
          hasHelixPinIn(copyChildInsts)
        )

        val keepPinInsts = mainMethod(
          optDefns,
          "keepPinAcrossCall",
          Seq(leafTy, leafTy, nir.Type.Unit)
        )
        val keepPinCount = keepPinInsts.count {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
                _
              ) =>
            n.sig.unmangled == nir.Sig.Extern(
              "scalanative_GC_helix_pin_ref_reg"
            ) ||
              n.sig.unmangled == nir.Sig.Extern(
                "scalanative_GC_helix_pin_ref_reg_nonnull"
              )
          case _ => false
        }
        assertTrue(
          "Compressed reference live across a safepoint call MUST keep pin_ref_reg",
          keepPinCount >= 2
        )

        val rawFieldPtrInsts = mainMethod(
          optDefns,
          "keepPinForEscapingRawFieldPtr",
          Seq(leafTy, nir.Type.Int)
        )
        assertTrue(
          "Compressed ref whose derived Op.Field raw pointer crosses a safepoint MUST keep decode pin_ref_reg",
          hasHelixPinIn(rawFieldPtrInsts)
        )

        val finalHolderTy = nir.Type.Ref(nir.Global.Top("FinalHolder"))
        val cachedFinalInsts = mainMethod(
          optDefns,
          "keepPinForCachedFinalFieldAcrossCall",
          Seq(finalHolderTy, nir.Type.Int)
        )
        assertTrue(
          "Second final-field read crossing a safepoint MUST NOT reuse an unpinned earlier intra-block load",
          hasHelixPinIn(cachedFinalInsts)
        )

        val stackReloadInsts = mainMethod(
          optDefns,
          "keepEncodePinForStackReload",
          Seq(leafTy, leafTy, nir.Type.Unit)
        )
        assertTrue(
          "Encoding a ref reloaded from stackalloc after a safepoint MUST keep encode pin_ref_reg",
          hasHelixPinIn(stackReloadInsts)
        )

        val launderedInsts = mainMethod(
          optDefns,
          "keepPinForLaunderedInttoptrStore",
          Seq(leafTy, nir.Type.Int)
        )
        assertTrue(
          "Storing a decoded ref into an Inttoptr-laundered receiver MUST keep decode pin_ref_reg",
          hasHelixPinIn(launderedInsts)
        )
      }

      val readArrInsts =
        mainMethod(defns, "readArr", Seq(arrTy, nir.Type.Int, nir.Rt.Object))
      assertTrue(
        "Compressed ObjectArray load must index 4-byte Int elements",
        readArrInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Elem(
                  nir.Type
                    .StructValue(Seq(_, nir.Type.ArrayValue(nir.Type.Int, _))),
                  _,
                  _
                ),
                _
              ) =>
            true
          case _ => false
        }
      )

      val strCharInsts = mainMethod(
        defns,
        "readStringChar",
        Seq(nir.Rt.String, nir.Type.Int, nir.Type.Char)
      )
      assertTrue(
        "Loading wide String.value under compressed refs must call load_barrier_wide",
        hasHelixCallIn(
          strCharInsts,
          "scalanative_GC_helix_load_barrier_wide"
        ) ||
          hasHelixCallIn(
            strCharInsts,
            "scalanative_GC_helix_load_barrier_wide_fast"
          )
      )

      val atomicRefTy =
        nir.Type.Ref(
          nir.Global.Top("java.util.concurrent.atomic.AtomicReference")
        )
      val atomicSwapInsts = mainMethod(
        defns,
        "atomicSwap",
        Seq(atomicRefTy, nir.Rt.Object, nir.Rt.Object, nir.Rt.Object)
      )
      assertFalse(
        "AtomicReference.getAcquire with known Acquire order must inline native atomic load instead of calling atomic_load_ref",
        hasHelixCallIn(atomicSwapInsts, "scalanative_GC_helix_atomic_load_ref")
      )
      assertTrue(
        "Inlined AtomicReference.getAcquire under compressed Helix must emit atomic 32-bit Acquire load",
        atomicSwapInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op
                  .Load(nir.Type.Int, _, Some(nir.MemoryOrder.Acquire), _, _),
                _
              ) =>
            true
          case _ => false
        }
      )
      assertTrue(
        "Inlined AtomicReference.getAcquire must guard non-null pin_ref_reg_nonnull with an enc == 0 null branch",
        atomicSwapInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Comp(nir.Comp.Ieq, nir.Type.Int, _, nir.Val.Int(0)),
                _
              ) =>
            true
          case _ => false
        } && hasHelixCallIn(
          atomicSwapInsts,
          "scalanative_GC_helix_pin_ref_reg_nonnull"
        )
      )
      assertFalse(
        "AtomicReference.lazySet with known Release order must inline native atomic store instead of calling atomic_store_ref",
        hasHelixCallIn(atomicSwapInsts, "scalanative_GC_helix_atomic_store_ref")
      )
      assertTrue(
        "Inlined AtomicReference.lazySet under compressed Helix must emit atomic 32-bit Release store",
        atomicSwapInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op
                  .Store(
                    nir.Type.Int,
                    _,
                    _,
                    Some(nir.MemoryOrder.Release),
                    _,
                    _
                  ),
                _
              ) =>
            true
          case _ => false
        }
      )
      assertTrue(
        "AtomicReference.getAndSet under compressed Helix must call scalanative_GC_helix_atomic_exchange_ref",
        hasHelixCallIn(
          atomicSwapInsts,
          "scalanative_GC_helix_atomic_exchange_ref"
        )
      )
      assertTrue(
        "AtomicReference.compareAndSet under compressed Helix must call scalanative_GC_helix_atomic_cas_ref",
        hasHelixCallIn(atomicSwapInsts, "scalanative_GC_helix_atomic_cas_ref")
      )
    }

    // 2b. When scalanative_object_set_rtti is reachable, general AnyRef loads/stores
    //     emit cold off-heap compress/decompress fallbacks.
    val offHeapCompressedSources = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |@extern object CustomHeader {
           |  @name("scalanative_object_set_rtti")
           |  def setRtti(obj: Ptr[Byte], cls: Ptr[Byte]): Unit = extern
           |}
           |final class Holder(var value: AnyRef)
           |object Main {
           |  @noinline def loadVal(h: Holder): AnyRef = h.value
           |  @noinline def storeVal(h: Holder, v: AnyRef): Unit = h.value = v
           |  @noinline def storeLiteral(h: Holder): Unit = h.value = "literal"
           |  @noinline def storeClass(h: Holder): Unit = h.value = classOf[Holder]
           |  @noinline def storeFresh(h: Holder): Unit = h.value = new Holder(h)
           |  def main(args: Array[String]): Unit = {
           |    val buf = stackalloc[Byte](64)
           |    if (args.length < 0) CustomHeader.setRtti(buf, buf)
           |    val h = new Holder(null)
           |    storeLiteral(h)
           |    storeClass(h)
           |    storeFresh(h)
           |    storeVal(h, args)
           |    println(loadVal(h))
           |  }
           |}""".stripMargin
    )
    lowered(
      entry = "Main",
      sources = offHeapCompressedSources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) { defns =>
      val holderTy = nir.Type.Ref(nir.Global.Top("Holder"))
      val loadValInsts =
        mainMethod(defns, "loadVal", Seq(holderTy, nir.Rt.Object))
      val storeValInsts =
        mainMethod(
          defns,
          "storeVal",
          Seq(holderTy, nir.Rt.Object, nir.Type.Unit)
        )
      assertTrue(
        "Off-heap dynamic objects must enable cold decompress_offheap fallback",
        hasHelixCallIn(loadValInsts, "scalanative_GC_helix_decompress_offheap")
      )
      assertTrue(
        "Off-heap dynamic objects must enable cold compress_offheap fallback",
        hasHelixCallIn(storeValInsts, "scalanative_GC_helix_compress_offheap")
      )

      def singleStore(name: String): Seq[nir.Inst] =
        mainMethod(defns, name, Seq(holderTy, nir.Type.Unit))
      // Where a literal lies is known when the program is linked.
      for (name <- Seq("storeLiteral", "storeClass")) {
        val insts = singleStore(name)
        assertFalse(
          s"$name must not check for an off-heap reference",
          hasHelixCallIn(insts, "scalanative_GC_helix_compress_offheap")
        )
        assertFalse(s"$name must not pin", hasHelixPinIn(insts))
        assertEquals(
          s"$name must encode against the static base",
          1,
          countStateFieldLoads(insts, StaticDecodeBaseIdx)
        )
        assertEquals(
          s"$name must not use the heap base",
          0,
          countStateFieldLoads(insts, HeapDecodeBaseIdx)
        )
      }
      // The stored object was just allocated: it is in the heap and not null.
      // `h`, read back into the new object, still needs the general encode.
      val storeFreshInsts = singleStore("storeFresh")
      val offHeapCalls = storeFreshInsts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(
            "scalanative_GC_helix_compress_offheap"
          )
        case _ => false
      }
      assertTrue(
        s"a fresh object must not be checked for being off-heap, found $offHeapCalls checks",
        offHeapCalls <= 1
      )
    }

    // 3. Adaptive Shift=4 (`maxHeapSize = 48 GiB`): keeps 32-bit compressed
    //    references, bumps alignment to 16B (including every ClassBase RTTI
    //    offset), and emits shift-by-4 decode/encode IR.
    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withGarbageCollectorConfig(_.withMaxHeapSize(build.MemorySize.gb(48)))
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) {
      case (config, optimized) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val meta: Metadata = new Metadata(optimized, config, proxies)

        assertTrue(
          "48 GiB Helix heap must adaptively enable compressed references",
          meta.usesCompressedRefs
        )
        assertEquals(
          "48 GiB Helix heap must adaptively select Shift=4",
          4,
          meta.compressedRefShift
        )
        assertEquals(
          "Shift=4 compressed refs require 16-byte static/object alignment",
          16,
          meta.compressedRefAlignBytes
        )
        assertTrue(
          "Shift=4 compileOptions must pass -DSCALANATIVE_HELIX_COMPRESSED_SHIFT=4",
          CompressedReferences
            .compileOptions(config.compilerConfig)
            .contains("-DSCALANATIVE_HELIX_COMPRESSED_SHIFT=4")
        )
        meta.classBase.members.foreach { cls =>
          val rttiName = meta.rtti(cls).name
          val off = meta.classBase.offsetOf(rttiName).getOrElse {
            fail(s"Missing ClassBase offset for ${cls.name.id}"); -1L
          }
          assertEquals(
            s"ClassBase RTTI ${cls.name.id} offset ($off) must be 16-byte aligned under Shift=4",
            0L,
            off % 16L
          )
        }
        // Static cached primitive boxes (#5836) live in GlobalObjects (off-heap):
        // must be 16-byte aligned per element under Shift=4 and NEVER treated
        // as guaranteed heap-only by Helix compressed-ref analysis.
        assertTrue(
          "Expected Integer and Long in meta.boxCaches",
          meta.boxCaches.exists(
            _._1.name == nir.Global.Top("java.lang.Integer")
          ) &&
            meta.boxCaches.exists(_._1.name == nir.Global.Top("java.lang.Long"))
        )
        val shift4Analysis = meta.helixLoweringAnalysis
        meta.boxCaches.foreach {
          case (cls, _) =>
            val stride = MemoryLayout.sizeOf(Lower.cachedBox(cls, 0).ty)
            assertEquals(
              s"Cached box ${cls.name.id} stride ($stride) must be 16-byte aligned under Shift=4",
              0L,
              stride % 16L
            )
            assertFalse(
              s"Static cached box ${cls.name.id} must NOT be marked guaranteed heap-only",
              shift4Analysis.isGuaranteedHeapOnlyType(cls.ty)
            )
            assertFalse(
              s"Box class ${cls.name.id} (can be heap-allocated outside cache) must NOT be off-heap-only",
              shift4Analysis.isOffHeapOnlyType(cls.ty)
            )
        }
    }

    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withGarbageCollectorConfig(_.withMaxHeapSize(build.MemorySize.gb(48)))
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) { defns =>
      val nodeTy = nir.Type.Ref(nir.Global.Top("HashNode"))
      val readNextInsts = mainMethod(defns, "readNext", Seq(nodeTy, nodeTy))
      assertTrue(
        "Shift=4 compressed decode must shift left by 4",
        readNextInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Bin(nir.Bin.Shl, nir.Type.Size, _, nir.Val.Size(4)),
                _
              ) =>
            true
          case _ => false
        }
      )
      val writeNextInsts =
        mainMethod(defns, "writeNext", Seq(nodeTy, nodeTy, nir.Type.Unit))
      assertTrue(
        "Shift=4 compressed encode must shift right by 4",
        writeNextInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Bin(nir.Bin.Lshr, nir.Type.Size, _, nir.Val.Size(4)),
                _
              ) =>
            true
          case _ => false
        }
      )
    }

    // 4. Explicit maxHeapSize > ~62 GiB (e.g. 64 GiB) AND explicit
    //    `withCompressedReferences(false)` both revert to wide 64-bit layouts.
    for (cfgUpdate <- Seq[build.NativeConfig => build.NativeConfig](
          _.withGarbageCollectorConfig(
            _.withMaxHeapSize(build.MemorySize.gb(64))
          ),
          _.withGarbageCollectorConfig(_.withCompressedReferences(false))
        )) {
      optimize(
        entry = "Main",
        sources = sources,
        setupConfig = cfg =>
          cfgUpdate(
            cfg
              .withGC(build.GC.helix)
              .withMode(build.Mode.releaseFast)
              .withMultithreading(true)
              .withOptimize(true)
          )
      ) {
        case (config, optimized) =>
          implicit val platform: PlatformInfo = PlatformInfo(config)
          val proxies =
            GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
          implicit val meta: Metadata = new Metadata(optimized, config, proxies)

          assertFalse(
            "Wide config must disable compressed references",
            meta.usesCompressedRefs
          )
          val pairCls =
            optimized.infos(nir.Global.Top("Pair")).asInstanceOf[linker.Class]
          val nodeCls =
            optimized
              .infos(nir.Global.Top("HashNode"))
              .asInstanceOf[linker.Class]
          assertEquals("Wide Pair size", 24L, meta.layout(pairCls).size)
          assertEquals("Wide HashNode size", 40L, meta.layout(nodeCls).size)
      }
    }
  }

  @Test def helixCompressedConstantsMatchCHeader(): Unit = {
    import java.nio.file.{Files, Paths}
    val relHeader =
      "nativelib/src/main/resources/scala-native/gc/helix/HelixConstants.h"
    val headerPath = Iterator
      .iterate(Paths.get("").toAbsolutePath)(_.getParent)
      .takeWhile(_ != null)
      .map(_.resolve(relHeader))
      .find(Files.exists(_))
      .getOrElse {
        fail(
          s"Could not locate $relHeader from ${Paths.get("").toAbsolutePath}"
        )
        throw new AssertionError()
      }
    val text = new String(Files.readAllBytes(headerPath), "UTF-8")

    def parseHexDefine(macroName: String): Int = {
      val rx =
        s"""(?m)^#define\\s+$macroName\\s+\\(\\((?:u?int32_t)\\)0x([0-9A-Fa-f]+)U?\\)""".r
      rx.findFirstMatchIn(text) match {
        case Some(m) => java.lang.Integer.parseUnsignedInt(m.group(1), 16)
        case None    =>
          fail(s"Macro $macroName not found in $headerPath")
          0
      }
    }

    assertEquals(
      "HELIX_COMPRESSED_HEAP_MIN_ENC mismatch between Scala and HelixConstants.h",
      CompressedReferences.HeapMinEnc,
      parseHexDefine("HELIX_COMPRESSED_HEAP_MIN_ENC")
    )
    assertEquals(
      "HELIX_COMPRESSED_STATIC_TAG mismatch between Scala and HelixConstants.h",
      CompressedReferences.StaticTag,
      parseHexDefine("HELIX_COMPRESSED_STATIC_TAG")
    )
    assertEquals(
      "HELIX_COMPRESSED_OFFHEAP_TAG mismatch between Scala and HelixConstants.h",
      CompressedReferences.OffheapTag,
      parseHexDefine("HELIX_COMPRESSED_OFFHEAP_TAG")
    )
    val zeroBasedMinRx =
      """(?m)^#define\s+HELIX_COMPRESSED_HEAP_MIN_ADDR\s+\(\(uintptr_t\)1U << (\d+)U\)""".r
    assertEquals(
      "HELIX_COMPRESSED_HEAP_MIN_ADDR mismatch between Scala and HelixConstants.h",
      Some(CompressedReferences.ZeroBasedHeapMinAddress),
      zeroBasedMinRx.findFirstMatchIn(text).map(m => 1L << m.group(1).toInt)
    )
    assertEquals(
      "HELIX_REF_OFFSET_WIDE_BIT mismatch between Scala and HelixConstants.h",
      CompressedReferences.WideRefOffsetBit,
      parseHexDefine("HELIX_REF_OFFSET_WIDE_BIT")
    )
    val defaultShiftRx =
      """(?m)^#define\s+SCALANATIVE_HELIX_COMPRESSED_SHIFT\s+(\d+)U?""".r
    val cDefaultShift = defaultShiftRx
      .findFirstMatchIn(text)
      .map(_.group(1).toInt)
      .getOrElse {
        fail(s"SCALANATIVE_HELIX_COMPRESSED_SHIFT not found in $headerPath")
        -1
      }
    assertEquals(
      "Default shift mismatch between Scala and HelixConstants.h",
      CompressedReferences.DefaultShift,
      cDefaultShift
    )
  }

  @Test def helixZoneAllocatedTypedRefArrayDisablesHeapOnlyDecode(): Unit = {
    val Version = """3\.(\d+)\..*""".r
    val supported =
      scala.scalanative.buildinfo.ScalaNativeBuildInfo.scalaVersion match {
        case Version(minor) => minor.toInt >= 9
        case _              => false
      }
    org.junit.Assume.assumeTrue("safe zones need Scala 3.9", supported)

    val sources = Map(
      "Main.scala" ->
        """import scala.language.experimental.captureChecking
          |import scala.scalanative.memory.SafeZone
          |import scala.scalanative.runtime.SafeZoneAllocator.allocate
          |final class Box(var arr: Array[String])
          |object Main {
          |  @noinline def readBox(b: Box): Array[String] = b.arr
          |  def main(args: Array[String]): Unit = {
          |    SafeZone { sz ?=>
          |      val a = allocate(sz, new Array[String](4))
          |      val b = new Box(a)
          |      println(readBox(b).length)
          |    }
          |  }
          |}
          |""".stripMargin
    )
    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) {
      case (config, optimized) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val meta: Metadata = new Metadata(optimized, config, proxies)
        val analysis =
          HelixLoweringAnalysis.analyze(_ => false, _ => true)

        assertTrue(
          "Zone-allocated Array[String] must set hasZoneAllocatedRefArray",
          analysis.hasZoneAllocatedRefArray
        )
        assertTrue(
          "Zone-allocated Array[String] must set hasOffHeapDynamicObjects",
          analysis.hasOffHeapDynamicObjects
        )
        val strArrTy = nir.Type.Array(nir.Rt.String)
        val strArrCls = nir.Type.arrayClassName(nir.Rt.String)
        assertFalse(
          "Zone-allocated Array[String] type must not be heap-only",
          analysis.isGuaranteedHeapOnlyType(strArrTy)
        )
        assertFalse(
          "Zone-allocated synthetic Array[String] class must not be heap-only",
          analysis.isGuaranteedHeapOnlyType(nir.Type.Ref(strArrCls))
        )
        assertFalse(
          "Zone-allocated ObjectArray class must not be heap-only",
          analysis.isGuaranteedHeapOnlyType(nir.Rt.ObjectArray)
        )
    }

    // Negative direction: a program without SafeZone array allocation keeps
    // `hasZoneAllocatedRefArray == false` & `hasOffHeapDynamicObjects == false`
    // even though `Lower.injects` always injects `ObjectArray$.alloc(Int, SafeZone)`.
    val noZoneSources = Map(
      "Main.scala" ->
        """final class Box(var arr: Array[String])
          |object Main {
          |  @noinline def makeHeap(): Array[String] = new Array[String](4)
          |  @noinline def readBox(b: Box): Array[String] = b.arr
          |  def main(args: Array[String]): Unit = {
          |    val b = new Box(makeHeap())
          |    println(readBox(b).length)
          |  }
          |}
          |""".stripMargin
    )
    optimize(
      entry = "Main",
      sources = noZoneSources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) {
      case (config, optimized) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val meta: Metadata = new Metadata(optimized, config, proxies)
        val analysis =
          HelixLoweringAnalysis.analyze(_ => false, _ => true)

        assertFalse(
          "Program without SafeZone array alloc must keep hasZoneAllocatedRefArray == false",
          analysis.hasZoneAllocatedRefArray
        )
        assertFalse(
          "Program without SafeZone/set_rtti must keep hasOffHeapDynamicObjects == false",
          analysis.hasOffHeapDynamicObjects
        )
        assertTrue(
          "Heap-only Array[String] without SafeZone must stay heap-only",
          analysis.isGuaranteedHeapOnlyType(nir.Type.Array(nir.Rt.String))
        )
    }
  }

  @Test def helixStrictArrayIsAndAsClearSafepointStateAndRetainPin(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """import scala.scalanative.runtime.Intrinsics
          |trait T
          |final class TImplA extends T
          |final class TImplB extends T
          |final class Holder(var x: AnyRef)
          |final class FlagBox(var flag: Boolean)
          |final class RefBox(var v: AnyRef, var fb: FlagBox)
          |object Main {
          |  // Primitive Long sink emits ZERO SATB barriers and ZERO card marks,
          |  // so the reference store after Op.Is/Op.As is the SOLE reference
          |  // store in each method under test (non-vacuous oracle).
          |  var sinkAddr: Long = 0L
          |  @noinline def testTraitArrayIs(arg: AnyRef, v: AnyRef): Holder = {
          |    val h = new Holder(null)
          |    sinkAddr = Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(h))
          |    val matched = arg.isInstanceOf[Array[T]]
          |    h.x = if (matched) v else arg
          |    h
          |  }
          |  @noinline def testTraitArrayAs(arg: AnyRef, v: AnyRef): Holder = {
          |    val h = new Holder(null)
          |    sinkAddr = Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(h))
          |    val arr = arg.asInstanceOf[Array[T]]
          |    h.x = if (arr != null) v else arg
          |    h
          |  }
          |  @noinline def testLeafArrayIsKeepsFresh(arg: AnyRef, v: AnyRef): Holder = {
          |    val h = new Holder(null)
          |    sinkAddr = Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(h))
          |    val matched = arg.isInstanceOf[Array[String]]
          |    h.x = if (matched) v else arg
          |    h
          |  }
          |  @noinline def testPinAcrossTraitArrayIs(b: RefBox, arg: AnyRef): Unit = {
          |    val fb = b.fb
          |    b.fb = null
          |    val ok = arg.isInstanceOf[Array[T]]
          |    fb.flag = ok
          |  }
          |  @noinline def testPinAcrossTraitArrayAs(b: RefBox): Int = {
          |    val arr = b.v.asInstanceOf[Array[T]]
          |    arr.length
          |  }
          |  @noinline def testPinElidedAcrossLeafArrayIs(b: RefBox, arg: AnyRef): Unit = {
          |    val fb = b.fb
          |    b.fb = null
          |    val ok = arg.isInstanceOf[Array[String]]
          |    fb.flag = ok
          |  }
          |  def main(args: Array[String]): Unit = {
          |    val ta: AnyRef = new Array[TImplA](args.length + 1)
          |    val tb: AnyRef = new Array[TImplB](args.length + 2)
          |    val ss: AnyRef = new Array[String](args.length + 1)
          |    val pick: AnyRef = if (args.length > 0) ta else tb
          |    val h1 = testTraitArrayIs(pick, ss)
          |    val h2 = testTraitArrayAs(pick, ss)
          |    val h3 = testLeafArrayIsKeepsFresh(pick, ss)
          |    val fb1 = new FlagBox(args.length > 0)
          |    val fb2 = new FlagBox(args.length > 1)
          |    val box1 = new RefBox(pick, if (args.length > 0) fb1 else fb2)
          |    val box2 = new RefBox(if (args.length > 2) ss else pick, fb2)
          |    testPinAcrossTraitArrayIs(box1, pick)
          |    val r4 = testPinAcrossTraitArrayAs(box2)
          |    testPinElidedAcrossLeafArrayIs(box2, pick)
          |    println(s"${h1.x} ${h2.x} ${h3.x} ${fb1.flag} ${fb2.flag} $r4 $sinkAddr")
          |  }
          |}
          |""".stripMargin
    )
    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withSemanticsConfig(_.withStrictArrayCasts(true))
    ) { defns =>
      def hasHelixCallIn(insts: Seq[nir.Inst], sym: String): Boolean =
        insts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
                _
              ) =>
            n.sig.unmangled == nir.Sig.Extern(sym)
          case _ => false
        }

      def countStateFieldLoads(insts: Seq[nir.Inst], fieldIdx: Int): Int = {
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
              ) && idx == fieldIdx =>
            n
        }.toSet
        insts.count {
          case nir.Inst.Let(
                _,
                nir.Op.Load(_, nir.Val.Local(id, _), _, _, _),
                _
              ) =>
            ptrIds.contains(id)
          case _ => false
        }
      }

      val CardTableBiasIdx = HelixBarriers.GCHelixStateCardTableBiasIdx.value
      val HeapDecodeBaseIdx = HelixBarriers.GCHelixStateHeapDecodeBaseIdx.value
      val holderTy = nir.Type.Ref(nir.Global.Top("Holder"))
      val refBoxTy = nir.Type.Ref(nir.Global.Top("RefBox"))

      // Positive control: leaf Array[String] test emits 0 SATB / 0 card marks
      // on `h.x = ...`, proving `sinkAddr` itself emits ZERO barriers.
      val leafFreshInsts = mainMethod(
        defns,
        "testLeafArrayIsKeepsFresh",
        Seq(nir.Rt.Object, nir.Rt.Object, holderTy)
      )
      assertFalse(
        "Exact leaf Array[String] type test must not emit isAssignableFrom call",
        leafFreshInsts.exists {
          case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _) =>
            g == Lower.isAssignableFrom
          case _ => false
        }
      )
      assertFalse(
        "Store to fresh Holder after leaf isInstanceOf[Array[String]] must still elide SATB",
        hasHelixCallIn(leafFreshInsts, "scalanative_GC_helix_satb_barrier")
      )
      assertEquals(
        "Store to fresh Holder after leaf isInstanceOf[Array[String]] must still elide card mark",
        0,
        countStateFieldLoads(leafFreshInsts, CardTableBiasIdx)
      )

      val isInsts = mainMethod(
        defns,
        "testTraitArrayIs",
        Seq(nir.Rt.Object, nir.Rt.Object, holderTy)
      )
      assertTrue(
        "Non-exact Array[T] isInstanceOf must actually emit isAssignableFrom call (causal non-vacuity)",
        isInsts.exists {
          case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _) =>
            g == Lower.isAssignableFrom
          case _ => false
        }
      )
      assertTrue(
        "Store to fresh Holder after isInstanceOf[Array[T]] (may call isAssignableFrom) must emit SATB barrier",
        hasHelixCallIn(isInsts, "scalanative_GC_helix_satb_barrier")
      )
      assertTrue(
        "Store to fresh Holder after isInstanceOf[Array[T]] must emit card mark",
        countStateFieldLoads(isInsts, CardTableBiasIdx) >= 1
      )

      val asInsts = mainMethod(
        defns,
        "testTraitArrayAs",
        Seq(nir.Rt.Object, nir.Rt.Object, holderTy)
      )
      assertTrue(
        "Non-exact Array[T] asInstanceOf under strictArrayCasts must actually emit isAssignableFrom call (causal non-vacuity)",
        asInsts.exists {
          case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _) =>
            g == Lower.isAssignableFrom
          case _ => false
        }
      )
      assertTrue(
        "Store to fresh Holder after asInstanceOf[Array[T]] (may call isAssignableFrom) must emit SATB barrier",
        hasHelixCallIn(asInsts, "scalanative_GC_helix_satb_barrier")
      )
      assertTrue(
        "Store to fresh Holder after asInstanceOf[Array[T]] must emit card mark",
        countStateFieldLoads(asInsts, CardTableBiasIdx) >= 1
      )

      // Same-block pin-elision control: leaf Array[String] elides pin, while
      // non-exact Array[T] Op.Is and Op.As MUST retain GCHelixPinRefReg.
      // Assert each method actually performs a compressed-ref decode
      // (`HeapDecodeBaseIdx >= 1`) so optimizer reordering/folding cannot make
      // the test vacuous.
      val pinLeafInsts = mainMethod(
        defns,
        "testPinElidedAcrossLeafArrayIs",
        Seq(refBoxTy, nir.Rt.Object, nir.Type.Unit)
      )
      assertTrue(
        "testPinElidedAcrossLeafArrayIs must actually decode b.fb (non-vacuous)",
        countStateFieldLoads(pinLeafInsts, HeapDecodeBaseIdx) >= 1
      )
      assertFalse(
        "Same-block compressed-ref load live across leaf isInstanceOf[Array[String]] must elide GCHelixPinRefReg",
        hasHelixCallIn(pinLeafInsts, "scalanative_GC_helix_pin_ref_reg") ||
          hasHelixCallIn(
            pinLeafInsts,
            "scalanative_GC_helix_pin_ref_reg_nonnull"
          )
      )

      val pinIsInsts = mainMethod(
        defns,
        "testPinAcrossTraitArrayIs",
        Seq(refBoxTy, nir.Rt.Object, nir.Type.Unit)
      )
      assertTrue(
        "testPinAcrossTraitArrayIs must actually decode b.fb (non-vacuous)",
        countStateFieldLoads(pinIsInsts, HeapDecodeBaseIdx) >= 1
      )
      assertTrue(
        "Same-block compressed-ref load live across isInstanceOf[Array[T]] must retain GCHelixPinRefReg",
        hasHelixCallIn(pinIsInsts, "scalanative_GC_helix_pin_ref_reg") ||
          hasHelixCallIn(pinIsInsts, "scalanative_GC_helix_pin_ref_reg_nonnull")
      )

      val pinAsInsts = mainMethod(
        defns,
        "testPinAcrossTraitArrayAs",
        Seq(refBoxTy, nir.Type.Int)
      )
      assertTrue(
        "testPinAcrossTraitArrayAs must actually decode b.v (non-vacuous)",
        countStateFieldLoads(pinAsInsts, HeapDecodeBaseIdx) >= 1
      )
      assertTrue(
        "Same-block compressed-ref load fed into asInstanceOf[Array[T]] must retain GCHelixPinRefReg",
        hasHelixCallIn(pinAsInsts, "scalanative_GC_helix_pin_ref_reg") ||
          hasHelixCallIn(pinAsInsts, "scalanative_GC_helix_pin_ref_reg_nonnull")
      )
    }
  }

  @Test def helixCompressedArrayValueSnapshotDisablesFreshElision(): Unit = {
    import scala.concurrent.Await
    import scala.concurrent.duration._
    import scala.scalanative.build.BuildThreads.Implicits.global

    val sources = Map(
      "Main.scala" ->
        """import scala.scalanative.runtime.{Intrinsics, ObjectArray}
          |object Main {
          |  var sinkAddr: Long = 0L
          |  @noinline def allocAndStore(c: String, flag: Boolean): Array[String] = {
          |    val arr = new Array[String](129)
          |    sinkAddr = Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(arr))
          |    if (flag) arr(0) = c
          |    arr
          |  }
          |  def main(args: Array[String]): Unit = {
          |    if (args.length == -999) {
          |      // Keep `ObjectArray.snapshot` linked so the lowered program matches
          |      // real `Val.ArrayValue` linkage including its yieldpoint loop.
          |      println(ObjectArray.snapshot(0, Intrinsics.castObjectToRawPtr(classOf[Array[String]]), null))
          |    }
          |    val r = allocAndStore("z", args.length >= 0)
          |    println(s"${r(0)} $sinkAddr")
          |  }
          |}
          |""".stripMargin
    )

    def hasHelixCallIn(insts: Seq[nir.Inst], sym: String): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }

    def hasHelixPinIn(insts: Seq[nir.Inst]): Boolean =
      hasHelixCallIn(insts, "scalanative_GC_helix_pin_ref_reg") ||
        hasHelixCallIn(insts, "scalanative_GC_helix_pin_ref_reg_nonnull")

    def countStateFieldLoads(insts: Seq[nir.Inst], fieldIdx: Int): Int = {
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
            ) && idx == fieldIdx =>
          n
      }.toSet
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Load(_, nir.Val.Local(id, _), _, _, _),
              _
            ) =>
          ptrIds.contains(id)
        case _ => false
      }
    }

    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withBaseName("Main")
        .withEmitTextualIR(true)
        .withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) {
      case (config, optimized) =>
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val platform: PlatformInfo = PlatformInfo(config)
        implicit val metadata: Metadata =
          new Metadata(optimized, config, proxies)
        implicit val logger: build.Logger = config.logger
        val CardTableBiasIdx = HelixBarriers.GCHelixStateCardTableBiasIdx.value
        val sig =
          Seq(nir.Rt.String, nir.Type.Bool, nir.Type.Array(nir.Rt.String))

        // Positive control: unzoned `Op.Arrayalloc(String, Val.Int(129), None)`
        // returns a fresh Young array, so `arr(0) = c` elides both SATB & Card.
        val baseGenerated = Generate(
          build.ScalaNative.encodedMainClass(config),
          optimized.defns ++ proxies
        )
        val baseLowered =
          Await.result(llvm.CodeGen.lower(baseGenerated), 1.minute)
        val baseInsts = mainMethod(baseLowered, "allocAndStore", sig)
        assertFalse(
          "Fresh Val.Int Arrayalloc positive control must elide SATB barrier",
          hasHelixCallIn(baseInsts, "scalanative_GC_helix_satb_barrier")
        )
        assertEquals(
          "Fresh Val.Int Arrayalloc positive control must elide card mark",
          0,
          countStateFieldLoads(baseInsts, CardTableBiasIdx)
        )

        // Rewrite `Op.Arrayalloc(String, Val.Int(129), None)` -> `Val.ArrayValue`
        // (same NIR shape produced by `ServiceLoader` / `GenReflectiveInstantisation`
        // / `JavaSeqLiteral`) which lowers through `ObjectArray.snapshot`'s
        // yieldpoint-bearing compressed-ref copy loop.
        var replaced = 0
        val snapshotDefns = optimized.defns.map {
          case d @ nir.Defn.Define(_, nir.Global.Member(top, mSig), _, _, _)
              if top == nir.Global.Top("Main$") &&
                mSig.unmangled == nir.Sig.Method("allocAndStore", sig) =>
            val newInsts = d.insts.map {
              case let @ nir.Inst.Let(
                    id,
                    nir.Op.Arrayalloc(ty, nir.Val.Int(129), None),
                    unw
                  ) =>
                replaced += 1
                nir.Inst.Let(
                  id,
                  nir.Op.Arrayalloc(
                    ty,
                    nir.Val.ArrayValue(
                      ty,
                      Seq.fill(20)(nir.Val.String("x"))
                    ),
                    None
                  ),
                  unw
                )(let.pos, let.scopeId)
              case other => other
            }
            d.copy(insts = newInsts)(d.pos)
          case other => other
        }
        assertEquals(
          "Must rewrite exactly one Op.Arrayalloc(..., Val.Int(129), None) to Val.ArrayValue",
          1,
          replaced
        )

        val snapGenerated = Generate(
          build.ScalaNative.encodedMainClass(config),
          snapshotDefns ++ proxies
        )
        val snapLowered =
          Await.result(llvm.CodeGen.lower(snapGenerated), 1.minute)
        assertTrue(
          "Linked program must contain lowered ObjectArray.snapshot with a GC yieldpoint",
          snapLowered.exists {
            case d: nir.Defn.Define if d.name == Lower.typedArraySnapshot =>
              hasHelixCallIn(d.insts, "scalanative_GC_yield")
            case _ => false
          }
        )
        val snapInsts = mainMethod(snapLowered, "allocAndStore", sig)
        assertTrue(
          "Compressed Val.ArrayValue Arrayalloc must actually lower through ObjectArray.snapshot (non-vacuous)",
          snapInsts.exists {
            case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _) =>
              g == Lower.typedArraySnapshot || Lower.allArraySnapshot.exists(
                _ == g
              )
            case _ => false
          }
        )
        assertTrue(
          "Store to compressed Val.ArrayValue array (yieldpoint snapshot loop) must emit SATB barrier",
          hasHelixCallIn(snapInsts, "scalanative_GC_helix_satb_barrier")
        )
        assertTrue(
          "Store to compressed Val.ArrayValue array must emit card mark",
          countStateFieldLoads(snapInsts, CardTableBiasIdx) >= 1
        )
    }
  }

  @Test def helixLateCompressedRefsReplacePinsWithHelperCalls(): Unit = {
    import HelixBarriers.{
      GCHelixPinRefRegName, GCHelixPinRefRegNonNullName, LateRefHelper
    }
    // Either register pin: the plain one or the one for a non-null reference
    val pinNames: Set[nir.Global] =
      Set(GCHelixPinRefRegName, GCHelixPinRefRegNonNullName)

    val sources = Map(
      "Main.scala" ->
        """|object Main {
           |  def main(args: Array[String]): Unit = ()
           |}
           |""".stripMargin
    )

    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) {
      case (config, optimized) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val meta: Metadata = new Metadata(optimized, config, proxies)
        implicit val pos: nir.SourcePosition = nir.SourcePosition.NoPosition
        implicit val scopeId: nir.ScopeId = nir.ScopeId.TopLevel
        assertTrue(
          "Helix 64-bit default heap must enable compressed references",
          meta.usesCompressedRefs
        )

        def callees(insts: Seq[nir.Inst]): Seq[nir.Global] = insts.collect {
          case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _) => g
        }
        def lateCallees(insts: Seq[nir.Inst]): Seq[LateRefHelper] =
          callees(insts).flatMap(LateRefHelper.get(_))
        def convs(insts: Seq[nir.Inst]): Seq[nir.Conv] = insts.collect {
          case nir.Inst.Let(_, nir.Op.Conv(conv, _, _), _) => conv
        }
        def lowering(
            late: Boolean,
            zeroBased: Boolean = false
        ): HelixCompressedLowering =
          new HelixCompressedLowering(
            meta,
            () => meta.helixLoweringAnalysis,
            lateCompressedRefsOverride = Some(late),
            zeroBasedRefsOverride = Some(zeroBased)
          )
        def decode(
            late: Boolean,
            needsPin: Boolean,
            knownNonNull: Boolean
        ): (nir.Val, Seq[nir.Inst]) = {
          implicit val fresh: nir.Fresh = nir.Fresh()
          val buf = new nir.InstructionBuilder()
          val enc = nir.Val.Local(fresh(), nir.Type.Int)
          buf.label(fresh(), Seq(enc))
          val res = lowering(late).genDecodeCompressedRef(
            buf,
            enc,
            nir.Rt.Object,
            nir.Next.None,
            knownNonNull = knownNonNull,
            needsPin = needsPin
          )
          (res, buf.toSeq)
        }
        def encode(
            late: Boolean,
            needsPin: Boolean,
            knownNonNull: Boolean
        ): (nir.Val, Seq[nir.Inst]) = {
          implicit val fresh: nir.Fresh = nir.Fresh()
          val buf = new nir.InstructionBuilder()
          val ref = nir.Val.Local(fresh(), nir.Rt.Object)
          buf.label(fresh(), Seq(ref))
          val res = lowering(late).genEncodeCompressedRef(
            buf,
            ref,
            ref,
            nir.Rt.Object,
            nir.Next.None,
            needsPin = needsPin,
            knownNonNull = knownNonNull
          )
          (res, buf.toSeq)
        }

        for (knownNonNull <- Seq(false, true)) {
          // Without the gate a pinned boundary keeps its register pin.
          val (pinnedDec, pinnedDecInsts) =
            decode(late = false, needsPin = true, knownNonNull)
          assertEquals(nir.Rt.Object, pinnedDec.ty)
          assertEquals(
            "Pinned decode must keep exactly one GCHelixPinRefReg without the late gate",
            1,
            callees(pinnedDecInsts).count(pinNames)
          )
          assertTrue(lateCallees(pinnedDecInsts).isEmpty)
          assertTrue(convs(pinnedDecInsts).contains(nir.Conv.Inttoptr))

          val (pinnedEnc, pinnedEncInsts) =
            encode(late = false, needsPin = true, knownNonNull)
          assertEquals(nir.Type.Int, pinnedEnc.ty)
          assertEquals(
            "Pinned encode must keep exactly one GCHelixPinRefReg without the late gate",
            1,
            callees(pinnedEncInsts).count(pinNames)
          )
          assertTrue(lateCallees(pinnedEncInsts).isEmpty)
          assertTrue(convs(pinnedEncInsts).contains(nir.Conv.Ptrtoint))

          // With the gate the same boundary is one helper call: no pin, and no
          // 32-bit/64-bit arithmetic left in the caller for LLVM to move apart.
          val (lateDec, lateDecInsts) =
            decode(late = true, needsPin = true, knownNonNull)
          assertEquals(nir.Rt.Object, lateDec.ty)
          assertFalse(
            "Late decode must not emit GCHelixPinRefReg",
            callees(lateDecInsts).exists(pinNames)
          )
          val Seq(decHelper) = lateCallees(lateDecInsts): @unchecked
          assertTrue(decHelper.isDecode)
          assertEquals(knownNonNull, decHelper.nonNull)
          assertEquals(Seq(decHelper.name), callees(lateDecInsts))
          assertFalse(
            "Late decode must leave the int-to-pointer step to the helper",
            convs(lateDecInsts).contains(nir.Conv.Inttoptr)
          )

          val (lateEnc, lateEncInsts) =
            encode(late = true, needsPin = true, knownNonNull)
          assertEquals(nir.Type.Int, lateEnc.ty)
          assertFalse(
            "Late encode must not emit GCHelixPinRefReg",
            callees(lateEncInsts).exists(pinNames)
          )
          val Seq(encHelper) = lateCallees(lateEncInsts): @unchecked
          assertFalse(encHelper.isDecode)
          assertEquals(knownNonNull, encHelper.nonNull)
          assertEquals(decHelper.shape, encHelper.shape)
          assertEquals(Seq(encHelper.name), callees(lateEncInsts))
          assertFalse(
            "Late encode must leave the pointer-to-int step to the helper",
            convs(lateEncInsts).contains(nir.Conv.Ptrtoint)
          )

          // A boundary that never needed a pin is lowered in place either way.
          for (late <- Seq(false, true)) {
            val (_, decInsts) = decode(late, needsPin = false, knownNonNull)
            assertFalse(callees(decInsts).exists(pinNames))
            assertTrue(lateCallees(decInsts).isEmpty)
            assertTrue(convs(decInsts).contains(nir.Conv.Inttoptr))
            val (_, encInsts) = encode(late, needsPin = false, knownNonNull)
            assertFalse(callees(encInsts).exists(pinNames))
            assertTrue(lateCallees(encInsts).isEmpty)
            assertTrue(convs(encInsts).contains(nir.Conv.Ptrtoint))
          }
        }

        // Every helper body is the plain decode/encode: no pin, no helper call.
        LateRefHelper.all.foreach { helper =>
          val defn = lowering(late = true).lateRefHelperDefn(helper)
          val what = helper.name.toString
          assertEquals(what, helper.name, defn.name)
          assertEquals(what, helper.sig, defn.ty)
          assertEquals(what, LateRefHelper.attrs, defn.attrs)
          defn.insts.head match {
            case nir.Inst.Label(_, Seq(param)) =>
              assertEquals(what, helper.sig.args.head, param.ty)
            case other => fail(s"$what: unexpected entry $other")
          }
          val rets = defn.insts.collect { case nir.Inst.Ret(v) => v.ty }
          assertTrue(what, rets.nonEmpty)
          assertTrue(what, rets.forall(_ == helper.sig.ret))
          assertFalse(
            s"$what must not pin",
            callees(defn.insts).exists(pinNames)
          )
          assertTrue(
            s"$what must not call another late helper",
            lateCallees(defn.insts).isEmpty
          )
          val expectedConv =
            if (helper.isDecode) nir.Conv.Inttoptr else nir.Conv.Ptrtoint
          if (helper.shape != LateRefHelper.Any)
            assertTrue(what, convs(defn.insts).contains(expectedConv))

          // A zero-based reference is the shifted address: no base to load, no
          // test for null, and one path for objects of the heap and of the
          // executable. Only an entry of the off-heap table takes another.
          val zeroBased =
            lowering(late = true, zeroBased = true).lateRefHelperDefn(helper)
          val ops = zeroBased.insts.collect {
            case nir.Inst.Let(_, op, _) => op
          }
          val shifts = ops.collect {
            case nir.Op.Bin(bin, _, _, nir.Val.Size(n)) => (bin, n)
          }
          val shift = meta.compressedRefShift.toLong
          val expectedShift =
            (if (helper.isDecode) nir.Bin.Shl else nir.Bin.Lshr) -> shift
          assertTrue(what, convs(zeroBased.insts).contains(expectedConv))
          assertEquals(what, 1, shifts.count(_ == expectedShift))
          if (helper.shape != LateRefHelper.Any) {
            assertEquals(what, Seq(expectedShift), shifts)
            assertFalse(what, ops.exists(_.isInstanceOf[nir.Op.Load]))
            assertTrue(
              what,
              zeroBased.insts.forall {
                case _: nir.Inst.If => false
                case _              => true
              }
            )
          } else if (helper.isDecode) {
            assertFalse(what, ops.exists(_.isInstanceOf[nir.Op.Load]))
          }
        }
    }
  }

  @Test def helixMutatorHotPathFastPaths(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import java.lang.ref.WeakReference
           |import scala.scalanative.runtime.fromRawPtr
           |import scala.scalanative.runtime.Intrinsics
           |import scala.scalanative.libc.stdatomic.{AtomicRef, memory_order}
           |final class Box(var v: AnyRef)
           |object Main {
           |  @noinline def readWeak(wr: WeakReference[AnyRef]): AnyRef =
           |    wr.get()
           |  @noinline def checkWeakRefersTo(
           |      wr: WeakReference[AnyRef],
           |      target: AnyRef
           |  ): Boolean =
           |    wr.refersTo(target)
           |  @noinline def dynAtomicLoad(
           |      b: Box,
           |      ord: memory_order
           |  ): AnyRef =
           |    new AtomicRef(fromRawPtr[AnyRef](Intrinsics.classFieldRawPtr(b, "v"))).load(ord)
           |  @noinline def dynAtomicStore(
           |      b: Box,
           |      v: AnyRef,
           |      ord: memory_order
           |  ): Unit =
           |    new AtomicRef(fromRawPtr[AnyRef](Intrinsics.classFieldRawPtr(b, "v"))).store(v, ord)
           |  def main(args: Array[String]): Unit = {
           |    val b = new Box(args)
           |    val wr = new WeakReference[AnyRef](b)
           |    println(readWeak(wr))
           |    println(checkWeakRefersTo(wr, b))
           |    val ord =
           |      if (args.length > 0) memory_order.memory_order_acquire
           |      else memory_order.memory_order_seq_cst
           |    println(dynAtomicLoad(b, ord))
           |    val sord =
           |      if (args.length > 0) memory_order.memory_order_release
           |      else memory_order.memory_order_seq_cst
           |    dynAtomicStore(b, b, sord)
           |  }
           |}""".stripMargin
    )

    def hasHelixCallIn(insts: Seq[nir.Inst], sym: String): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }

    def countStateFieldLoads(insts: Seq[nir.Inst], fieldIdx: Int): Int = {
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
            ) && idx == fieldIdx =>
          n
      }.toSet
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Load(_, nir.Val.Local(id, _), _, _, _),
              _
            ) =>
          ptrIds.contains(id)
        case _ => false
      }
    }

    val EvacIdx = HelixBarriers.GCHelixStateEvacIdx.value
    val MarkingIdx = HelixBarriers.GCHelixStateMarkingIdx.value
    val WeakFlagsIdx = HelixBarriers.GCHelixStateWeakProcFlagsIdx.value
    def hasPackedWeakStateCheck(insts: Seq[nir.Inst], mask: Int): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Bin(nir.Bin.And, nir.Type.Int, _, nir.Val.Int(m)),
              _
            ) if m == mask =>
          true
        case _ => false
      }

    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) { defns =>
      val weakRefTy =
        nir.Type.Ref(nir.Global.Top("java.lang.ref.WeakReference"))
      val readWeakInsts =
        mainMethod(defns, "readWeak", Seq(weakRefTy, nir.Rt.Object))
      assertTrue(
        "Inlined WeakReference.get() must check evacActive, markingActive, and weakProcFlags",
        hasPackedWeakStateCheck(readWeakInsts, 0x00ffffff) || (
          countStateFieldLoads(readWeakInsts, EvacIdx) >= 1 &&
          countStateFieldLoads(readWeakInsts, MarkingIdx) >= 1 &&
          countStateFieldLoads(readWeakInsts, WeakFlagsIdx) >= 1
        )
      )
      assertTrue(
        "Inlined WeakReference.get() fast path must emit 32-bit Acquire load under compressed Helix",
        readWeakInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op
                  .Load(nir.Type.Int, _, Some(nir.MemoryOrder.Acquire), _, _),
                _
              ) =>
            true
          case _ => false
        }
      )
      assertTrue(
        "Inlined WeakReference.get() fast path must guard non-null pin_ref_reg_nonnull with an enc == 0 null branch",
        readWeakInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Comp(nir.Comp.Ieq, nir.Type.Int, _, nir.Val.Int(0)),
                _
              ) =>
            true
          case _ => false
        } && hasHelixCallIn(
          readWeakInsts,
          "scalanative_GC_helix_pin_ref_reg_nonnull"
        )
      )
      assertTrue(
        "Inlined WeakReference.get() must preserve slow-path call to scalanative_GC_helix_weak_ref_get",
        hasHelixCallIn(readWeakInsts, "scalanative_GC_helix_weak_ref_get")
      )

      val refersToInsts = mainMethod(
        defns,
        "checkWeakRefersTo",
        Seq(weakRefTy, nir.Rt.Object, nir.Type.Bool)
      )
      assertTrue(
        "Inlined WeakReference.refersTo() must check evacActive and weakProcFlags without markingActive",
        hasPackedWeakStateCheck(refersToInsts, 0x00ff00ff) || (
          countStateFieldLoads(refersToInsts, EvacIdx) >= 1 &&
          countStateFieldLoads(refersToInsts, WeakFlagsIdx) >= 1 &&
          countStateFieldLoads(refersToInsts, MarkingIdx) == 0
        )
      )
      assertTrue(
        "Inlined WeakReference.refersTo() fast path must emit 32-bit Acquire load under compressed Helix",
        refersToInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op
                  .Load(nir.Type.Int, _, Some(nir.MemoryOrder.Acquire), _, _),
                _
              ) =>
            true
          case _ => false
        }
      )
      assertTrue(
        "Inlined WeakReference.refersTo() must preserve slow-path call to scalanative_GC_helix_weak_ref_refers_to",
        hasHelixCallIn(
          refersToInsts,
          "scalanative_GC_helix_weak_ref_refers_to"
        )
      )

      val boxTy = nir.Type.Ref(nir.Global.Top("Box"))
      val dynLoadInsts = mainMethod(
        defns,
        "dynAtomicLoad",
        Seq(boxTy, nir.Type.Int, nir.Rt.Object)
      )
      assertTrue(
        "Dynamic memory-order atomic load must fall back to scalanative_GC_helix_atomic_load_ref",
        hasHelixCallIn(dynLoadInsts, "scalanative_GC_helix_atomic_load_ref")
      )

      val dynStoreInsts = mainMethod(
        defns,
        "dynAtomicStore",
        Seq(boxTy, nir.Rt.Object, nir.Type.Int, nir.Type.Unit)
      )
      assertTrue(
        "Dynamic memory-order atomic store must fall back to scalanative_GC_helix_atomic_store_ref",
        hasHelixCallIn(dynStoreInsts, "scalanative_GC_helix_atomic_store_ref")
      )
    }
  }

  @Test def helixDefinitelyNonNullFinalFieldsAndSameBlockDeref(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.annotation.safePublish
           |import scala.scalanative.runtime.fromRawPtr
           |import scala.scalanative.unsafe.Ptr
           |final class Payload(val n: Int)
           |final class AstNode(
           |    val left: Payload,
           |    val maybeRight: Payload,
           |    var mutPayload: Payload
           |)
           |final class SafeNode @noinline() (
           |    @safePublish val safeLeft: Payload
           |)
           |final class PtrBoxHolder(val p: Ptr[Byte])
           |abstract class BaseHolder(val item: Payload)
           |final class SubHolder(item: Payload, val extra: Int)
           |    extends BaseHolder(item)
           |object SafeMod {
           |  val s: String = "ok"
           |}
           |object ThrowingMod {
           |  val a: Int = 1 / Main.zero
           |  val s: String = "ok"
           |}
           |object Main {
           |  var zero: Int = 0
           |  @noinline def readFinalNonNull(a: AstNode): Payload = a.left
           |  @noinline def derefFinalNonNull(a: AstNode): Int = a.left.n
           |  @noinline def readSafePubNonNull(s: SafeNode): Payload = s.safeLeft
           |  @noinline def readBaseNonNull(h: BaseHolder): Payload = h.item
           |  @noinline def readNullableFinal(a: AstNode): Payload = a.maybeRight
           |  @noinline def derefNullableSameBlock(a: AstNode): Int = a.maybeRight.n
           |  @noinline def readMutableNonNullInit(a: AstNode): Payload = a.mutPayload
           |  @noinline def readPtrBoxHolder(h: PtrBoxHolder): Ptr[Byte] = h.p
           |  @noinline def readSafeMod(): String = SafeMod.s
           |  @noinline def readThrowingMod(): String = ThrowingMod.s
           |  def main(args: Array[String]): Unit = {
           |    zero = args.length
           |    val p1 = new Payload(args.length)
           |    val p2 = if (args.length > 1) new Payload(2) else null
           |    val node = new AstNode(p1, p2, p1)
           |    val safeNode = new SafeNode(p1)
           |    val sub: BaseHolder = new SubHolder(p1, 3)
           |    val ptrH = new PtrBoxHolder(fromRawPtr[Byte](null))
           |    println(readFinalNonNull(node))
           |    println(derefFinalNonNull(node))
           |    println(readSafePubNonNull(safeNode))
           |    println(readBaseNonNull(sub))
           |    println(readNullableFinal(node))
           |    if (p2 != null) println(derefNullableSameBlock(node))
           |    println(readMutableNonNullInit(node))
           |    println(readPtrBoxHolder(ptrH))
           |    println(readSafeMod())
           |    if (args.length > 0) println(readThrowingMod())
           |  }
           |}""".stripMargin
    )

    def hasHelixCallIn(insts: Seq[nir.Inst], sym: String): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }

    def hasNullEncMask(insts: Seq[nir.Inst]): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Comp(nir.Comp.Ine, nir.Type.Int, _, nir.Val.Int(0)),
              _
            ) =>
          true
        case _ => false
      }

    def hasNullEncBranch(insts: Seq[nir.Inst]): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Comp(nir.Comp.Ieq, nir.Type.Int, _, nir.Val.Int(0)),
              _
            ) =>
          true
        case _ => false
      }

    val astTy = nir.Type.Ref(nir.Global.Top("AstNode"))
    val safeNodeTy = nir.Type.Ref(nir.Global.Top("SafeNode"))
    val payloadTy = nir.Type.Ref(nir.Global.Top("Payload"))
    val baseTy = nir.Type.Ref(nir.Global.Top("BaseHolder"))
    val ptrHolderTy = nir.Type.Ref(nir.Global.Top("PtrBoxHolder"))

    // 1. Single-threaded mode: all pre-escape non-null final fields (including
    //    Interflow-inlined constructors) elide `enc != 0`, EXCEPT:
    //    - pointer-boxed `fromRawPtr(null)` (`Op.Box` returns null on null ptr)
    //    - single-threaded module `<init>` with a throwing op (`1 / zero`)
    //      preceding field initialization (partial singleton visible if caught)
    //    - nullable or mutable fields.
    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(false)
        .withOptimize(true)
    ) { defns =>
      val readNN = mainMethod(defns, "readFinalNonNull", Seq(astTy, payloadTy))
      assertFalse(
        "ST definitely non-null final field must elide branchless enc != 0 mask",
        hasNullEncMask(readNN)
      )
      assertFalse(
        "ST definitely non-null final field must not emit null-check branch",
        hasNullEncBranch(readNN)
      )
      assertTrue(
        "Escaping definitely non-null final field must emit pin_ref_reg_nonnull",
        hasHelixCallIn(readNN, "scalanative_GC_helix_pin_ref_reg_nonnull")
      )

      val derefNN =
        mainMethod(defns, "derefFinalNonNull", Seq(astTy, nir.Type.Int))
      assertFalse(
        "Dereferenced definitely non-null final field must elide enc != 0 mask",
        hasNullEncMask(derefNN)
      )
      assertFalse(
        "Dereferenced definitely non-null final field must elide enc == 0 null branch",
        hasNullEncBranch(derefNN)
      )
      val derefNullPtrChecks = derefNN.count {
        case nir.Inst.Let(
              _,
              nir.Op.Comp(nir.Comp.Ine, nir.Type.Ptr, _, nir.Val.Null),
              _
            ) =>
          true
        case _ => false
      }
      assertEquals(
        "derefFinalNonNull(a: AstNode) should check only nullable parameter `a`, eliding null guard on `a.left`",
        1,
        derefNullPtrChecks
      )

      val baseNN = mainMethod(defns, "readBaseNonNull", Seq(baseTy, payloadTy))
      assertFalse(
        "ST definitely non-null base final field with safe subclass ctor must elide enc != 0 mask",
        hasNullEncMask(baseNN)
      )

      val nullableFinal =
        mainMethod(defns, "readNullableFinal", Seq(astTy, payloadTy))
      assertTrue(
        "Nullable final field MUST retain enc != 0 mask",
        hasNullEncMask(nullableFinal)
      )

      val derefNullable =
        mainMethod(defns, "derefNullableSameBlock", Seq(astTy, nir.Type.Int))
      assertTrue(
        "Same-block dereferenced nullable compressed field must use pre-decode enc == 0 check",
        hasNullEncBranch(derefNullable)
      )
      assertTrue(
        "Same-block dereferenced nullable compressed field without pin must emit llvm.assume",
        hasHelixCallIn(derefNullable, "llvm.assume")
      )
      assertFalse(
        "Same-block dereferenced nullable compressed field must elide redundant branchless enc != 0 mask",
        hasNullEncMask(derefNullable)
      )

      val mutField =
        mainMethod(defns, "readMutableNonNullInit", Seq(astTy, payloadTy))
      assertTrue(
        "Mutable `var` field (non-final) MUST retain enc != 0 mask",
        hasNullEncMask(mutField)
      )

      val ptrBoxField =
        mainMethod(defns, "readPtrBoxHolder", Seq(ptrHolderTy, nir.Rt.BoxedPtr))
      assertTrue(
        "Final Ptr field initialized with Box(Ptr, null) MUST retain enc != 0 null mask",
        hasNullEncMask(ptrBoxField)
      )

      val safeMod = mainMethod(defns, "readSafeMod", Seq(nir.Rt.String))
      assertFalse(
        "Safe module final String field initialized without throwing ops must elide enc != 0 mask",
        hasNullEncMask(safeMod)
      )

      val throwingMod = mainMethod(defns, "readThrowingMod", Seq(nir.Rt.String))
      assertTrue(
        "Module final field initialized AFTER a throwing integer division MUST retain enc != 0 mask",
        hasNullEncMask(throwingMod)
      )
    }

    // 2. Multithreaded default `Relaxed` mode: unannotated non-module `final`
    //    fields have NO constructor release fence and MUST retain `enc != 0`
    //    for JMM memory safety under data-racy publication, while `@safePublish`
    //    fields initialized inside non-inlined `<init>`, synchronized module
    //    singletons, and same-block dereferences keep their fast paths.
    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) { defns =>
      val readUnannotated =
        mainMethod(defns, "readFinalNonNull", Seq(astTy, payloadTy))
      assertTrue(
        "MT Relaxed unannotated final field MUST retain enc != 0 mask to avoid bogus heapDecodeBase under data races",
        hasNullEncMask(readUnannotated)
      )

      val readSafePub =
        mainMethod(defns, "readSafePubNonNull", Seq(safeNodeTy, payloadTy))
      assertFalse(
        "MT Relaxed @safePublish final field initialized inside @noinline <init> must elide enc != 0 mask",
        hasNullEncMask(readSafePub)
      )
      val safeNodeCtor = defns.collectFirst {
        case d: nir.Defn.Define
            if d.name.owner == nir.Global.Top(
              "SafeNode"
            ) && d.name.sig.isCtor =>
          d
      }
      assertTrue(
        "SafeNode.<init> must stay out-of-line and emit a Release fence to justify MT @safePublish mask elision",
        safeNodeCtor.exists(_.insts.exists {
          case nir.Inst.Let(_, nir.Op.Fence(nir.MemoryOrder.Release), _) => true
          case _ => false
        })
      )

      val safeMod = mainMethod(defns, "readSafeMod", Seq(nir.Rt.String))
      assertFalse(
        "MT synchronized module final field must elide enc != 0 mask",
        hasNullEncMask(safeMod)
      )

      val derefNullable =
        mainMethod(defns, "derefNullableSameBlock", Seq(astTy, nir.Type.Int))
      assertTrue(
        "MT same-block dereference must still use enc == 0 null branch + llvm.assume",
        hasNullEncBranch(derefNullable) &&
          hasHelixCallIn(derefNullable, "llvm.assume")
      )

      val mtMutField =
        mainMethod(defns, "readMutableNonNullInit", Seq(astTy, payloadTy))
      assertTrue(
        "MT mutable `var` field MUST retain enc != 0 mask",
        hasNullEncMask(mtMutField)
      )

      val mtPtrBoxField =
        mainMethod(defns, "readPtrBoxHolder", Seq(ptrHolderTy, nir.Rt.BoxedPtr))
      assertTrue(
        "MT final Ptr field initialized with Box(Ptr, null) MUST retain enc != 0 mask",
        hasNullEncMask(mtPtrBoxField)
      )

      val mtThrowingMod =
        mainMethod(defns, "readThrowingMod", Seq(nir.Rt.String))
      assertTrue(
        "MT throwing module final field MUST retain enc != 0 mask",
        hasNullEncMask(mtThrowingMod)
      )
    }
  }

  @Test def helixBoxedPtrRoutesToAllocAndSetsConservativeFlag(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import java.util.concurrent.atomic.AtomicReferenceFieldUpdater
           |import scala.scalanative.runtime.{AtomicFieldUpdater, Intrinsics, fromRawPtr}
           |import scala.scalanative.unsafe._
           |final class PtrHolder(var p: Ptr[Byte])
           |final class CasNode(@volatile var next: AnyRef, @volatile var prev: AnyRef)
           |object Main {
           |  val nextUpdater: AtomicReferenceFieldUpdater[CasNode, AnyRef] =
           |    AtomicReferenceFieldUpdater.newUpdater(
           |      classOf[CasNode],
           |      classOf[AnyRef],
           |      "next"
           |    )
           |  val prevUpdater: AtomicReferenceFieldUpdater[CasNode, AnyRef] =
           |    AtomicReferenceFieldUpdater.newUpdater(
           |      classOf[CasNode],
           |      classOf[AnyRef],
           |      "prev"
           |    )
           |  private val legacyNextFn: AnyRef => Ptr[AnyRef] = obj =>
           |    fromRawPtr[AnyRef](
           |      Intrinsics.classFieldRawPtr(obj.asInstanceOf[CasNode], "next")
           |    )
           |  private val legacyPrevFn: AnyRef => Ptr[AnyRef] = obj =>
           |    fromRawPtr[AnyRef](
           |      Intrinsics.classFieldRawPtr(obj.asInstanceOf[CasNode], "prev")
           |    )
           |  val legacyNextUpdater: AtomicReferenceFieldUpdater[CasNode, AnyRef] =
           |    AtomicFieldUpdater.createReferenceFieldUpdater[CasNode, AnyRef](legacyNextFn)
           |  val legacyPrevUpdater: AtomicReferenceFieldUpdater[CasNode, AnyRef] =
           |    AtomicFieldUpdater.createReferenceFieldUpdater[CasNode, AnyRef](legacyPrevFn)
           |  var anySink: AnyRef = null
           |  var longSink: Long = 0L
           |  @noinline def readPtr(p: Ptr[Byte]): Byte = !p
           |  @noinline def stackOnlyPtr(b: Array[Byte], off: Int): Byte =
           |    readPtr(b.at(off))
           |  @noinline def storePtrField(h: PtrHolder, b: Array[Byte], off: Int): Unit =
           |    h.p = b.at(off)
           |  @noinline def boxPtrArray(b: Array[Byte], off: Int): Array[Ptr[Byte]] = {
           |    val arr = new Array[Ptr[Byte]](1)
           |    arr(0) = b.at(off)
           |    arr
           |  }
           |  @noinline def upcastPtrToAnyRef(b: Array[Byte], off: Int): AnyRef = {
           |    val o: AnyRef = b.at(off)
           |    anySink = o
           |    o
           |  }
           |  @noinline def capturePtrInClosure(b: Array[Byte], off: Int): () => Byte = {
           |    val p = b.at(off)
           |    () => !p
           |  }
           |  @noinline def ptrArraySnapshot(b: Array[Byte]): Array[Ptr[Byte]] =
           |    Array(b.at(0), b.at(1))
           |  @noinline def ptrToRawLong(b: Array[Byte], off: Int): Long = {
           |    val r = Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(b.at(off)))
           |    longSink = r
           |    r
           |  }
           |  @noinline def mayThrow(flag: Boolean): Unit =
           |    if (flag) throw new RuntimeException("boom")
           |  @noinline def ptrEscapeViaTryCatch(b: Array[Byte], off: Int, flag: Boolean): AnyRef = {
           |    val p = b.at(off)
           |    val res: AnyRef =
           |      try {
           |        mayThrow(flag)
           |        p
           |      } catch {
           |        case _: Throwable => "fallback"
           |      }
           |    res
           |  }
           |  @noinline def escapingFnReturningPtr(b: Array[Byte]): AnyRef => AnyRef =
           |    (x: AnyRef) => if (x != null) b.at(0) else b.at(1)
           |  @noinline def casNext(
           |      u: AtomicReferenceFieldUpdater[CasNode, AnyRef],
           |      n: CasNode,
           |      exp: AnyRef,
           |      upd: AnyRef
           |  ): Boolean =
           |    u.compareAndSet(n, exp, upd) && nextUpdater.compareAndSet(n, exp, upd) &&
           |      prevUpdater.compareAndSet(n, exp, upd)
           |  def main(args: Array[String]): Unit = {
           |    val b = new Array[Byte](64)
           |    val h = new PtrHolder(null)
           |    val n = new CasNode(null, null)
           |    println(stackOnlyPtr(b, args.length))
           |    storePtrField(h, b, args.length)
           |    println(h.p)
           |    println(boxPtrArray(b, args.length)(0))
           |    println(upcastPtrToAnyRef(b, args.length))
           |    println(capturePtrInClosure(b, args.length)())
           |    println(ptrArraySnapshot(b)(1))
           |    println(ptrToRawLong(b, args.length))
           |    println(ptrEscapeViaTryCatch(b, args.length, args.length > 0))
           |    val fn = escapingFnReturningPtr(b)
           |    anySink = fn(b)
           |    val legacyU =
           |      if (args.length > 0) legacyNextUpdater else legacyPrevUpdater
           |    val fieldBindingU =
           |      if (args.length > 0) nextUpdater else prevUpdater
           |    println(legacyU.compareAndSet(n, null, b))
           |    println(casNext(fieldBindingU, n, null, b))
           |  }
           |}""".stripMargin
    )

    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) {
      case (config, optimized) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val meta: Metadata = new Metadata(optimized, config, proxies)
        val ptrCls = optimized
          .infos(nir.Rt.BoxedPtr.name)
          .asInstanceOf[linker.Class]
        assertTrue(
          "BoxedPtr layout must report hasConservativeFields == true",
          meta.layout(ptrCls).hasConservativeFields
        )
        val flags = RuntimeTypeInformation.Flags(ptrCls)
        assertTrue(
          "BoxedPtr RTTI flags must carry HasConservativeFields (1 << 9)",
          (flags & RuntimeTypeInformation.Flags.HasConservativeFields) != 0
        )
    }

    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
    ) { defns =>
      val ptrTypeGlobal =
        nir.Rt.BoxedPtr.name.member(nir.Sig.Generated("type"))
      def allocCallsForBoxedPtr(sym: String): Int =
        defns.collect {
          case d: nir.Defn.Define =>
            d.insts.count {
              case nir.Inst.Let(
                    _,
                    nir.Op.Call(
                      _,
                      nir.Val.Global(n: nir.Global.Member, _),
                      nir.Val.Global(rttiG, _) +: _
                    ),
                    _
                  ) =>
                n.sig.unmangled == nir.Sig.Extern(sym) &&
                  rttiG == ptrTypeGlobal
              case _ => false
            }
        }.sum
      assertTrue(
        "Allocating boxed unsafe.Ptr under Helix must route through scalanative_GC_helix_alloc_raw_ptr_box into a dedicated non-mixing Young region",
        allocCallsForBoxedPtr("scalanative_GC_helix_alloc_raw_ptr_box") > 0
      )
      assertEquals(
        "Allocating boxed unsafe.Ptr under Helix must NEVER bypass isolation via scalanative_GC_alloc_small",
        0,
        allocCallsForBoxedPtr("scalanative_GC_alloc_small") +
          HelixBarriers.HelixSmallAllocSizes
            .map(sz =>
              allocCallsForBoxedPtr(s"scalanative_GC_helix_alloc_small_$sz")
            )
            .sum
      )

      def hasRegisterCall(insts: Seq[nir.Inst]): Boolean =
        insts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
                _
              ) =>
            n.sig.unmangled == nir.Sig.Extern(
              "scalanative_GC_helix_register_raw_ptr_owner"
            )
          case _ => false
        }

      // Non-vacuous CFG guard verification: confirm that a load of
      // `HelixBarrierState.heapSize` feeds `Comp.Ult(_, _, _, heapSize)` whose
      // `Inst.If` true-edge jumps directly into a basic block calling
      // `scalanative_GC_helix_register_raw_ptr_owner`.
      val HeapSizeIdx = HelixBarriers.GCHelixStateHeapSizeIdx.value
      def hasGuardedRegister(insts: Seq[nir.Inst]): Boolean = {
        val heapSizePtrIds = insts.collect {
          case nir.Inst.Let(
                id,
                nir.Op.Elem(
                  _,
                  nir.Val.Global(g: nir.Global.Member, _),
                  Seq(_, nir.Val.Int(idx))
                ),
                _
              )
              if g.sig.unmangled == nir.Sig.Extern(
                "scalanative_GC_helix_state"
              ) && idx == HeapSizeIdx =>
            id
        }.toSet
        val heapSizeValIds = insts.collect {
          case nir.Inst.Let(id, nir.Op.Load(_, nir.Val.Local(p, _), _, _, _), _)
              if heapSizePtrIds.contains(p) =>
            id
        }.toSet
        val ultCondIds = insts.collect {
          case nir.Inst.Let(
                id,
                nir.Op.Comp(nir.Comp.Ult, _, _, nir.Val.Local(sz, _)),
                _
              ) if heapSizeValIds.contains(sz) =>
            id
        }.toSet
        val regTargetLabels = insts.collect {
          case nir.Inst.If(
                nir.Val.Local(cond, _),
                nir.Next.Label(thenLbl, _),
                _
              ) if ultCondIds.contains(cond) =>
            thenLbl
        }.toSet
        var inTargetBlock = false
        var matched = false
        insts.foreach {
          case nir.Inst.Label(lbl, _) =>
            inTargetBlock = regTargetLabels.contains(lbl)
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
                _
              )
              if inTargetBlock && n.sig.unmangled == nir.Sig.Extern(
                "scalanative_GC_helix_register_raw_ptr_owner"
              ) =>
            matched = true
          case _: nir.Inst.Cf =>
            inTargetBlock = false
          case _ => ()
        }
        matched
      }

      val byteArrTy = nir.Type.Array(nir.Type.Byte)
      val stackOnlyInsts = mainMethod(
        defns,
        "stackOnlyPtr",
        Seq(byteArrTy, nir.Type.Int, nir.Type.Byte)
      )
      assertFalse(
        "Stack-only non-escaping BoxedPtr must NOT emit scalanative_GC_helix_register_raw_ptr_owner",
        hasRegisterCall(stackOnlyInsts)
      )
      val boxToPtrDefns = defns.collect {
        case d: nir.Defn.Define
            if d.name.show
              .contains("Boxes$") && d.name.show.contains("boxToPtr") =>
          d
      }
      assertTrue(
        "Boxes.boxToPtr itself must NOT eagerly register unescaped BoxedPtrs",
        boxToPtrDefns.forall(d => !hasRegisterCall(d.insts))
      )

      val holderTy = nir.Type.Ref(nir.Global.Top("PtrHolder"))
      val fieldStoreInsts = mainMethod(
        defns,
        "storePtrField",
        Seq(holderTy, byteArrTy, nir.Type.Int, nir.Type.Unit)
      )
      assertTrue(
        "Storing BoxedPtr into a heap field must guard scalanative_GC_helix_register_raw_ptr_owner with a CFG-linked heapSize Ult check",
        hasGuardedRegister(fieldStoreInsts)
      )

      val ptrArrTy = nir.Type.Array(nir.Rt.BoxedPtr)
      val arrayStoreInsts = mainMethod(
        defns,
        "boxPtrArray",
        Seq(byteArrTy, nir.Type.Int, ptrArrTy)
      )
      assertTrue(
        "Storing BoxedPtr into an Object[] / Array[Ptr] must guard scalanative_GC_helix_register_raw_ptr_owner with a CFG-linked heapSize Ult check",
        hasGuardedRegister(arrayStoreInsts)
      )

      val upcastInsts = mainMethod(
        defns,
        "upcastPtrToAnyRef",
        Seq(byteArrTy, nir.Type.Int, nir.Rt.Object)
      )
      assertTrue(
        "Upcasting BoxedPtr to AnyRef must emit CFG-guarded register_raw_ptr_owner",
        hasGuardedRegister(upcastInsts)
      )

      val closureInsts = mainMethod(
        defns,
        "capturePtrInClosure",
        Seq(
          byteArrTy,
          nir.Type.Int,
          nir.Type.Ref(nir.Global.Top("scala.Function0"))
        )
      )
      assertTrue(
        "Capturing BoxedPtr in a heap closure must emit CFG-guarded register_raw_ptr_owner",
        hasGuardedRegister(closureInsts)
      )

      val snapInsts = mainMethod(
        defns,
        "ptrArraySnapshot",
        Seq(byteArrTy, ptrArrTy)
      )
      assertTrue(
        "Array(b.at(0), b.at(1)) snapshot must emit CFG-guarded register_raw_ptr_owner",
        hasGuardedRegister(snapInsts)
      )

      val ptrToLongInsts = mainMethod(
        defns,
        "ptrToRawLong",
        Seq(byteArrTy, nir.Type.Int, nir.Type.Long)
      )
      assertTrue(
        "Casting BoxedPtr via castObjectToRawPtr/Ptrtoint must emit CFG-guarded register_raw_ptr_owner",
        hasGuardedRegister(ptrToLongInsts)
      )

      val tryCatchInsts = mainMethod(
        defns,
        "ptrEscapeViaTryCatch",
        Seq(byteArrTy, nir.Type.Int, nir.Type.Bool, nir.Rt.Object)
      )
      assertTrue(
        "Escaping BoxedPtr through try/catch AnyRef merge must emit CFG-guarded register_raw_ptr_owner",
        hasGuardedRegister(tryCatchInsts)
      )

      // Confined `Function1[AnyRef, Ptr[AnyRef]]` lambdas (whose sole consumer
      // immediately narrows/unboxes back to `Ptr`, matching legacy 0.5.13/0.5.14
      // AtomicReferenceFieldUpdater.Impl) MUST NOT emit `register_raw_ptr_owner`,
      // whereas an unconfined user `AnyRef => AnyRef` lambda returning a `Ptr`
      // MUST emit CFG-guarded `register_raw_ptr_owner`. Meanwhile, new
      // AtomicReferenceFieldUpdater.newUpdater bindings use NativeVarHandle
      // FieldBinding (`pointer(Object): RawPtr`) with zero `boxToPtr` or
      // `register_raw_ptr_owner`.
      val fn1ApplyDefns = defns.collect {
        case d: nir.Defn.Define
            if d.name.owner.id.startsWith("Main$") &&
              d.name.sig.unmangled == nir.Sig.Method(
                "apply",
                Seq(nir.Rt.Object, nir.Rt.Object)
              ) =>
          d
      }
      val boxedPtrRtti =
        nir.Rt.BoxedPtr.name.member(nir.Sig.Generated("type"))
      def hasBoxedPtrAllocOrBox(insts: Seq[nir.Inst]): Boolean =
        insts.exists {
          case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), args), _) =>
            g.show.contains("boxToPtr") || args.exists {
              case nir.Val.Global(argG, _) => argG == boxedPtrRtti
              case _                       => false
            }
          case nir.Inst.Let(_, nir.Op.Call(_, _, args), _) =>
            args.exists {
              case nir.Val.Global(argG, _) => argG == boxedPtrRtti
              case _                       => false
            }
          case _ => false
        }
      val escapingFnDefns =
        fn1ApplyDefns.filter(d => hasGuardedRegister(d.insts))
      val confinedFnDefns = fn1ApplyDefns.filter { d =>
        hasBoxedPtrAllocOrBox(d.insts) && !hasRegisterCall(d.insts)
      }
      assertTrue(
        "Unconfined AnyRef => AnyRef lambda returning BoxedPtr MUST emit CFG-guarded register_raw_ptr_owner",
        escapingFnDefns.nonEmpty
      )
      assertTrue(
        s"Both confined Function1 boxToPtr binding lambdas MUST NOT emit register_raw_ptr_owner (fn1ApplyDefns=${fn1ApplyDefns.map(_.name.show)}, confined=${confinedFnDefns.map(_.name.show)})",
        confinedFnDefns.size >= 2
      )
      val fieldBindingDefns = defns.collect {
        case d: nir.Defn.Define
            if d.name.top.id == "scala.scalanative.runtime.AtomicFieldUpdater$RefImpl" ||
              (d.name.owner.id.startsWith(
                "Main$"
              ) && (d.name.sig.unmangled match {
                case nir.Sig.Method(
                      "pointer",
                      Seq(nir.Rt.Object, nir.Type.Ptr),
                      _
                    ) =>
                  true
                case nir.Sig.Method("casNext", _, _) => true
                case _                               => false
              })) =>
          d
      }
      assertTrue(
        s"AtomicReferenceFieldUpdater FieldBinding / RefImpl / casNext MUST NOT allocate BoxedPtr or call register_raw_ptr_owner (checked=${fieldBindingDefns.map(_.name.show)})",
        fieldBindingDefns.nonEmpty && fieldBindingDefns.forall { d =>
          !hasRegisterCall(d.insts) && !hasBoxedPtrAllocOrBox(d.insts)
        }
      )
    }
  }

  @Test def blockingExternOmitsUnmanagedSafepointPoll(): Unit = {
    lowered(
      entry = "Main",
      sources = Map(
        "Main.scala" ->
          """|import scala.scalanative.unsafe._
             |
             |@extern object BlockingNative {
             |  @blocking def c_pause(ms: CInt): CInt = extern
             |}
             |
             |object Main {
             |  @noinline def doPause(ms: Int): Int = BlockingNative.c_pause(ms)
             |  def main(args: Array[String]): Unit = println(doPause(args.length))
             |}""".stripMargin
      ),
      setupConfig = _.withGC(build.GC.helix)
        .withMultithreading(true)
        .withTargetTriple("x86_64-unknown-linux-gnu")
    ) { defns =>
      val nativeMod = nir.Global.Top("BlockingNative$")
      val externSym = nativeMod.member(nir.Sig.Extern("c_pause"))
      val insts = mainMethod(defns, "doPause", Seq(nir.Type.Int, nir.Type.Int))
      val events = insts.collect {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(`externSym`, _), _),
              _
            ) =>
          "extern"
        case nir.Inst.Let(_, nir.Op.Call(_, Lower.GCYield, _), _) =>
          "yield"
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, Lower.GCSetMutatorThreadState, args),
              _
            ) =>
          args match {
            case Seq(nir.Val.Int(0)) => "managed"
            case Seq(nir.Val.Int(1)) => "unmanaged"
            case _                   => "other"
          }
      }
      assertEquals(
        "Helix @blocking lowering must not emit GCYield while thread state is Unmanaged",
        Seq("unmanaged", "extern", "managed"),
        events.dropWhile(_ == "yield")
      )
    }
  }

  @Test def arraycopySafepointAndIntraMethodPtrToIntWriteBarriers(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.annotation.nooptimize
           |import scala.scalanative.meta.LinktimeInfo
           |import scala.scalanative.runtime.{Intrinsics, RawPtr, RawSize, fromRawPtr}
           |import scala.scalanative.unsafe._
           |import scala.scalanative.unsigned._
           |
           |@extern object HelixTestExterns {
           |  def scalanative_GC_helix_arraycopy_refs(
           |      dst: RawPtr,
           |      src: RawPtr,
           |      count: CSize
           |  ): Unit = extern
           |}
           |
           |final class PrimLongHolder(var raw: Long)
           |
           |object Main {
           |  @noinline def storeAfterArraycopy(
           |      src: RawPtr,
           |      count: CSize,
           |      v: AnyRef
           |  ): Array[AnyRef] = {
           |    val a = new Array[AnyRef](2)
           |    HelixTestExterns.scalanative_GC_helix_arraycopy_refs(
           |      Intrinsics.castObjectToRawPtr(a),
           |      src,
           |      count
           |    )
           |    a(0) = v
           |    a
           |  }
           |
           |  @noinline @nooptimize def storeIntoRefArrayLiteral(
           |      v: AnyRef
           |  ): Array[AnyRef] = {
           |    val arr = Array[AnyRef]("alpha", "beta")
           |    arr(0) = v
           |    arr
           |  }
           |
           |  @noinline def storePtrToIntWord(slot: RawPtr, v: AnyRef): Unit = {
           |    if (LinktimeInfo.is32BitPlatform) {
           |      val addr = Intrinsics.castRawPtrToInt(Intrinsics.castObjectToRawPtr(v))
           |      Intrinsics.storeInt(slot, addr)
           |    } else {
           |      val addr = Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(v))
           |      Intrinsics.storeLong(slot, addr)
           |    }
           |  }
           |
           |  @noinline def storeTaggedPtrToIntSize(
           |      slot: RawPtr,
           |      v: AnyRef,
           |      cond: Boolean
           |  ): Unit = {
           |    val sz =
           |      if (LinktimeInfo.is32BitPlatform) {
           |        val base = Intrinsics.castRawPtrToInt(Intrinsics.castObjectToRawPtr(v))
           |        val tagged = if (cond) (base | 1) & ~1 else base
           |        Intrinsics.castIntToRawSize(tagged)
           |      } else {
           |        val base = Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(v))
           |        val tagged = if (cond) (base | 1L) & ~1L else base
           |        Intrinsics.castLongToRawSize(tagged)
           |      }
           |    Intrinsics.storeRawSize(slot, sz)
           |  }
           |
           |  @noinline @nooptimize def storeNoOptVarAndBoxedPtr(
           |      slot: RawPtr,
           |      v: AnyRef,
           |      cond: Boolean
           |  ): Unit = {
           |    var p: Ptr[Byte] = fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(v))
           |    var sz: RawSize =
           |      if (LinktimeInfo.is32BitPlatform)
           |        Intrinsics.castIntToRawSize(p.toLong.toInt)
           |      else
           |        Intrinsics.castLongToRawSize(p.toLong)
           |    if (cond) {
           |      p = p + 0
           |      sz =
           |        if (LinktimeInfo.is32BitPlatform)
           |          Intrinsics.castIntToRawSize(p.toInt)
           |        else
           |          Intrinsics.castLongToRawSize(p.toLong)
           |    }
           |    Intrinsics.storeRawSize(slot, sz)
           |  }
           |
           |  @noinline @nooptimize def storeFieldLoadedBoxedPtrToLong(
           |      slot: RawPtr,
           |      p: Ptr[Byte]
           |  ): Unit = {
           |    val sz: RawSize =
           |      if (LinktimeInfo.is32BitPlatform)
           |        Intrinsics.castIntToRawSize(p.toInt)
           |      else
           |        Intrinsics.castLongToRawSize(p.toLong)
           |    Intrinsics.storeRawSize(slot, sz)
           |  }
           |
           |  @noinline @nooptimize def storePtrToIntViaStackallocRoundTrip(
           |      slot: RawPtr,
           |      v: AnyRef
           |  ): Unit = {
           |    val stackSlot = Intrinsics.stackalloc[RawSize]()
           |    val sz =
           |      if (LinktimeInfo.is32BitPlatform)
           |        Intrinsics.castIntToRawSize(
           |          Intrinsics.castRawPtrToInt(Intrinsics.castObjectToRawPtr(v))
           |        )
           |      else
           |        Intrinsics.castLongToRawSize(
           |          Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(v))
           |        )
           |    Intrinsics.storeRawSize(stackSlot, sz)
           |    val reloaded = Intrinsics.loadRawSize(stackSlot)
           |    Intrinsics.storeRawSize(slot, reloaded)
           |  }
           |
           |  @noinline def storePtrToIntStackOnly(v: AnyRef): RawSize = {
           |    val stackSlot = Intrinsics.stackalloc[RawSize]()
           |    val sz =
           |      if (LinktimeInfo.is32BitPlatform)
           |        Intrinsics.castIntToRawSize(
           |          Intrinsics.castRawPtrToInt(Intrinsics.castObjectToRawPtr(v))
           |        )
           |      else
           |        Intrinsics.castLongToRawSize(
           |          Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(v))
           |        )
           |    Intrinsics.storeRawSize(stackSlot, sz)
           |    Intrinsics.loadRawSize(stackSlot)
           |  }
           |
           |  @noinline def storePtrToIntTypedPrimField(
           |      h: PrimLongHolder,
           |      v: AnyRef
           |  ): Unit = {
           |    val addr =
           |      if (LinktimeInfo.is32BitPlatform)
           |        Intrinsics.castRawPtrToInt(Intrinsics.castObjectToRawPtr(v)).toLong
           |      else
           |        Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(v))
           |    h.raw = addr
           |  }
           |
           |  @noinline def storePtrDiffAndTagBits(
           |      slotA: RawPtr,
           |      slotB: RawPtr,
           |      a: AnyRef,
           |      b: AnyRef
           |  ): Unit = {
           |    if (LinktimeInfo.is32BitPlatform) {
           |      val pa = Intrinsics.castRawPtrToInt(Intrinsics.castObjectToRawPtr(a))
           |      val pb = Intrinsics.castRawPtrToInt(Intrinsics.castObjectToRawPtr(b))
           |      Intrinsics.storeInt(slotA, pa - pb)
           |      Intrinsics.storeInt(slotB, pa & 3)
           |    } else {
           |      val pa = Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(a))
           |      val pb = Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(b))
           |      Intrinsics.storeLong(slotA, pa - pb)
           |      Intrinsics.storeLong(slotB, pa & 3L)
           |    }
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val slot = Intrinsics.stackalloc[Long]()
           |    val slot2 = Intrinsics.stackalloc[Long]()
           |    val r1 = storeAfterArraycopy(slot, 0.toUSize, args)
           |    val r2 = storeIntoRefArrayLiteral(r1)
           |    storePtrToIntWord(slot, r1)
           |    storeTaggedPtrToIntSize(slot, r2, args.nonEmpty)
           |    storeNoOptVarAndBoxedPtr(slot, r1, args.isEmpty)
           |    storeFieldLoadedBoxedPtrToLong(
           |      slot,
           |      fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(r1))
           |    )
           |    storePtrToIntViaStackallocRoundTrip(slot2, r2)
           |    val h = new PrimLongHolder(0L)
           |    storePtrToIntTypedPrimField(h, r1)
           |    storePtrDiffAndTagBits(slot, slot2, r1, r2)
           |    println((r1(0), r2(0), Intrinsics.castRawSizeToLong(storePtrToIntStackOnly(r1)), h.raw))
           |  }
           |}""".stripMargin
    )

    def hasExternCall(insts: Seq[nir.Inst], sym: String): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }

    def countStateFieldLoads(insts: Seq[nir.Inst], fieldIdx: Int): Int = {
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
            ) && idx == fieldIdx =>
          n
      }.toSet
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Load(_, nir.Val.Local(id, _), _, _, _),
              _
            ) =>
          ptrIds.contains(id)
        case _ => false
      }
    }

    val CardTableIdx = HelixBarriers.GCHelixStateCardTableIdx.value
    val CardTableBiasIdx = HelixBarriers.GCHelixStateCardTableBiasIdx.value
    def firstExternCallIdx(insts: Seq[nir.Inst], sym: String): Int =
      insts.indexWhere {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }
    def lastUnorderedStoreIdx(insts: Seq[nir.Inst], ty: nir.Type): Int =
      insts.lastIndexWhere {
        case nir.Inst.Let(
              _,
              nir.Op.Store(`ty`, _, _, Some(nir.MemoryOrder.Unordered), _, _),
              _
            ) =>
          true
        case _ => false
      }
    def firstCardStoreOrCallIdx(insts: Seq[nir.Inst]): Int =
      insts.indexWhere {
        case nir.Inst.Let(
              _,
              nir.Op.Store(
                nir.Type.Byte,
                _,
                nir.Val.Byte(1),
                Some(nir.MemoryOrder.Monotonic),
                _,
                _
              ),
              _
            ) =>
          true
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern("scalanative_GC_helix_card_fast")
        case _ => false
      }
    def hasAnyCardBarrier(insts: Seq[nir.Inst]): Boolean =
      countStateFieldLoads(insts, CardTableBiasIdx) +
        countStateFieldLoads(insts, CardTableIdx) > 0 ||
        hasExternCall(insts, "scalanative_GC_helix_card_fast")
    def hasAnySatbBarrier(insts: Seq[nir.Inst]): Boolean =
      hasExternCall(insts, "scalanative_GC_helix_satb_barrier") ||
        hasExternCall(insts, "scalanative_GC_helix_satb_barrier_wide")

    def findMainInsts(defns: Seq[nir.Defn], method: String): Seq[nir.Inst] =
      defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name.owner == nir.Global.Top("Main$") &&
                (d.name.sig.unmangled match {
                  case nir.Sig.Method(`method`, _, _) => true
                  case _                              => false
                }) =>
            d.insts
        }
        .getOrElse(sys.error(s"missing Main$$.$method"))

    Seq(
      ("x86_64-unknown-linux-gnu", false, false),
      ("x86_64-unknown-linux-gnu", true, false),
      ("i686-unknown-linux-gnu", false, true)
    ).foreach {
      case (triple, compressed, is32Bit) =>
        optimize(
          entry = "Main",
          sources = sources,
          setupConfig = _.withBaseName("Main")
            .withEmitTextualIR(true)
            .withGC(build.GC.helix)
            .withMultithreading(true)
            .withOptimize(true)
            .withTargetTriple(triple)
            .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
        ) { (config, optimized) =>
          import scala.concurrent.Await
          import scala.concurrent.duration._
          import scala.scalanative.build.BuildThreads.Implicits.global
          val proxies =
            GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
          implicit val platform: PlatformInfo = PlatformInfo(config)
          implicit val metadata: Metadata =
            new Metadata(optimized, config, proxies)
          implicit val logger: build.Logger = config.logger
          val tag = s"(triple=$triple, compressed=$compressed)"

          assertTrue(
            s"Small (<= 80B) inline reference ArrayValue literal stays freshArrayAlloc $tag",
            HelixLoweringAnalysis.isFreshArrayAlloc(
              nir.Op.Arrayalloc(
                nir.Rt.Object,
                nir.Val.ArrayValue(
                  nir.Rt.Object,
                  Seq(nir.Val.Null, nir.Val.Null)
                ),
                None
              )
            )
          )
          assertFalse(
            s"Over-80B reference ArrayValue literal (ObjectArray.snapshot) must NOT be treated as freshArrayAlloc $tag",
            HelixLoweringAnalysis.isFreshArrayAlloc(
              nir.Op.Arrayalloc(
                nir.Rt.Object,
                nir.Val.ArrayValue(
                  nir.Rt.Object,
                  Seq.fill(20)(nir.Val.Null)
                ),
                None
              )
            )
          )
          assertTrue(
            s"Primitive ArrayValue literal must stay freshArrayAlloc $tag",
            HelixLoweringAnalysis.isFreshArrayAlloc(
              nir.Op.Arrayalloc(
                nir.Type.Int,
                nir.Val.ArrayValue(
                  nir.Type.Int,
                  Seq(nir.Val.Int(1), nir.Val.Int(2))
                ),
                None
              )
            )
          )
          assertTrue(
            s"Zero-initialized dynamic ObjectArray must stay freshArrayAlloc $tag",
            HelixLoweringAnalysis.isFreshArrayAlloc(
              nir.Op.Arrayalloc(nir.Rt.Object, nir.Val.Int(2), None)
            )
          )

          // Rewrite `storeIntoRefArrayLiteral`'s reference `Arrayalloc` to a
          // `Val.ArrayValue` snapshot (`ObjectArray.snapshot`) before lowering.
          val patchedDefns = (optimized.defns ++ proxies).map {
            case d: nir.Defn.Define
                if d.name.owner == nir.Global.Top("Main$") &&
                  (d.name.sig.unmangled match {
                    case nir.Sig.Method("storeIntoRefArrayLiteral", _, _) =>
                      true
                    case _ => false
                  }) =>
              var patched = false
              val newInsts = d.insts.map {
                case inst @ nir.Inst.Let(
                      id,
                      nir.Op.Arrayalloc(ty: nir.Type.RefKind, _, None),
                      unwind
                    ) if !patched =>
                  patched = true
                  nir.Inst.Let(
                    id,
                    nir.Op.Arrayalloc(
                      ty,
                      nir.Val.ArrayValue(ty, Seq.fill(20)(nir.Val.Null)),
                      None
                    ),
                    unwind
                  )(inst.pos, inst.scopeId)
                case other => other
              }
              assertTrue(
                s"Must locate reference Op.Arrayalloc in storeIntoRefArrayLiteral $tag",
                patched
              )
              d.copy(insts = newInsts)(d.pos)
            case other => other
          }
          val generated = Generate(
            build.ScalaNative.encodedMainClass(config),
            patchedDefns
          )
          val defns = Await.result(llvm.CodeGen.lower(generated), 1.minute)
          val expectedWideSatb =
            if (compressed) "scalanative_GC_helix_satb_barrier_wide"
            else "scalanative_GC_helix_satb_barrier"
          val wordTy = if (is32Bit) nir.Type.Int else nir.Type.Long

          val afterCopyInsts = findMainInsts(defns, "storeAfterArraycopy")
          assertTrue(
            s"storeAfterArraycopy must contain direct scalanative_GC_helix_arraycopy_refs call $tag",
            hasExternCall(afterCopyInsts, "scalanative_GC_helix_arraycopy_refs")
          )
          assertTrue(
            s"Store into object allocated before arraycopy_refs must emit SATB barrier $tag",
            hasExternCall(afterCopyInsts, "scalanative_GC_helix_satb_barrier")
          )
          assertTrue(
            s"Store into object allocated before arraycopy_refs must emit card mark $tag",
            hasAnyCardBarrier(afterCopyInsts)
          )

          val litInsts = findMainInsts(defns, "storeIntoRefArrayLiteral")
          assertTrue(
            s"Store into reference ArrayValue snapshot must emit SATB barrier $tag",
            hasExternCall(litInsts, "scalanative_GC_helix_satb_barrier")
          )
          assertTrue(
            s"Store into reference ArrayValue snapshot must emit card mark $tag",
            hasAnyCardBarrier(litInsts)
          )

          val ptrWordInsts = findMainInsts(defns, "storePtrToIntWord")
          val ptrWordSatbIdx =
            firstExternCallIdx(ptrWordInsts, expectedWideSatb)
          val ptrWordStoreIdx = lastUnorderedStoreIdx(ptrWordInsts, wordTy)
          val ptrWordCardIdx = firstCardStoreOrCallIdx(ptrWordInsts)
          assertTrue(
            s"Intra-method Ptrtoint -> storeWord must emit SATB < Unordered store < card mark $tag",
            ptrWordSatbIdx >= 0 && ptrWordStoreIdx > ptrWordSatbIdx &&
              ptrWordCardIdx > ptrWordStoreIdx
          )

          val ptrSizeInsts = findMainInsts(defns, "storeTaggedPtrToIntSize")
          val ptrSizeSatbIdx =
            firstExternCallIdx(ptrSizeInsts, expectedWideSatb)
          val ptrSizeStoreIdx =
            lastUnorderedStoreIdx(ptrSizeInsts, nir.Type.Size)
          val ptrSizeCardIdx = firstCardStoreOrCallIdx(ptrSizeInsts)
          assertTrue(
            s"Intra-method tagged Ptrtoint -> SizeCast -> storeRawSize must emit SATB < Unordered store < card mark $tag",
            ptrSizeSatbIdx >= 0 && ptrSizeStoreIdx > ptrSizeSatbIdx &&
              ptrSizeCardIdx > ptrSizeStoreIdx
          )

          val noOptVarInsts = findMainInsts(defns, "storeNoOptVarAndBoxedPtr")
          val noOptSatbIdx = firstExternCallIdx(noOptVarInsts, expectedWideSatb)
          val noOptStoreIdx =
            lastUnorderedStoreIdx(noOptVarInsts, nir.Type.Size)
          val noOptCardIdx = firstCardStoreOrCallIdx(noOptVarInsts)
          assertTrue(
            s"@nooptimize mutable var + Ptr.toLong/toInt -> storeRawSize must emit SATB < Unordered store < card mark $tag",
            noOptSatbIdx >= 0 && noOptStoreIdx > noOptSatbIdx &&
              noOptCardIdx > noOptStoreIdx
          )

          val paramBoxedPtrInsts =
            findMainInsts(defns, "storeFieldLoadedBoxedPtrToLong")
          val paramBoxedSatbIdx =
            firstExternCallIdx(paramBoxedPtrInsts, expectedWideSatb)
          val paramBoxedStoreIdx =
            lastUnorderedStoreIdx(paramBoxedPtrInsts, nir.Type.Size)
          val paramBoxedCardIdx = firstCardStoreOrCallIdx(paramBoxedPtrInsts)
          assertTrue(
            s"External/field-loaded BoxedPtr.toLong/toInt -> storeRawSize must emit SATB < Unordered store < card mark $tag",
            paramBoxedSatbIdx >= 0 && paramBoxedStoreIdx > paramBoxedSatbIdx &&
              paramBoxedCardIdx > paramBoxedStoreIdx
          )

          val stackRoundTripInsts =
            findMainInsts(defns, "storePtrToIntViaStackallocRoundTrip")
          val stackRtSatbIdx =
            firstExternCallIdx(stackRoundTripInsts, expectedWideSatb)
          val stackRtStoreIdx =
            lastUnorderedStoreIdx(stackRoundTripInsts, nir.Type.Size)
          val stackRtCardIdx = firstCardStoreOrCallIdx(stackRoundTripInsts)
          assertTrue(
            s"stackalloc round-trip Ptrtoint -> storeRawSize must emit SATB < final Unordered store < card mark $tag",
            stackRtSatbIdx >= 0 && stackRtStoreIdx > stackRtSatbIdx &&
              stackRtCardIdx > stackRtStoreIdx
          )

          Seq(
            "storePtrToIntStackOnly",
            "storePtrToIntTypedPrimField",
            "storePtrDiffAndTagBits"
          ).foreach { negMethod =>
            val negInsts = findMainInsts(defns, negMethod)
            assertFalse(
              s"$negMethod must NOT emit SATB barrier $tag",
              hasAnySatbBarrier(negInsts)
            )
            assertFalse(
              s"$negMethod must NOT emit card mark (inline or card_fast) $tag",
              hasAnyCardBarrier(negInsts)
            )
          }
        }
    }
  }

  @Test def lvbColdCsetFilterSinksSlotGepAndTracksInPlaceObjectArrayUpdate()
      : Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.runtime.{Intrinsics, ObjectArray, RawPtr, RawSize}
           |
           |final class Holder(var ref: AnyRef)
           |
           |object Main {
           |  @noinline def loadRefField(h: Holder): AnyRef = h.ref
           |
           |  @noinline def storeRefViaPtrToIntOnStack(v: AnyRef): RawSize = {
           |    val slotRaw = Intrinsics.stackalloc[RawSize]()
           |    val asSize = Intrinsics.castLongToRawSize(
           |      Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(v))
           |    )
           |    Intrinsics.storeRawSize(slotRaw, asSize)
           |    Intrinsics.loadRawSize(slotRaw)
           |  }
           |
           |  @noinline def updateObjectArrayInPlace(arr: Array[AnyRef], i: Int, v: AnyRef): Unit =
           |    arr.asInstanceOf[ObjectArray].update(i, v.asInstanceOf[Object])
           |
           |  @noinline def initFreshObjectArrayInPlace(v: AnyRef): Array[AnyRef] = {
           |    val arr = new Array[AnyRef](2)
           |    arr.asInstanceOf[ObjectArray].update(0, v.asInstanceOf[Object])
           |    arr
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val h = new Holder(args)
           |    if (args.length > 0) h.ref = new Holder("updated")
           |    val arr = initFreshObjectArrayInPlace(loadRefField(h))
           |    updateObjectArrayInPlace(arr, 1, h)
           |    println(storeRefViaPtrToIntOnStack(h))
           |  }
           |}""".stripMargin
    )

    def countStateFieldLoads(insts: Seq[nir.Inst], fieldIdx: Int): Int = {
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
        case nir.Inst.Let(
              _,
              nir.Op.Load(_, nir.Val.Local(id, _), _, _, _),
              _
            ) =>
          ptrIds.contains(id)
        case _ => false
      }
    }

    def hasExternCall(insts: Seq[nir.Inst], prefix: String): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled match {
            case nir.Sig.Extern(sym) => sym.startsWith(prefix)
            case _                   => false
          }
        case _ => false
      }

    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMultithreading(true)
        .withOptimize(false)
        .withTargetTriple("x86_64-unknown-linux-gnu")
    ) { defns =>
      val holderRefName = nir.Global
        .Top("Holder")
        .member(nir.Sig.Method("ref", Seq(nir.Rt.Object)))
      val loadInsts = defns
        .collectFirst {
          case d: nir.Defn.Define if d.name == holderRefName => d.insts
        }
        .getOrElse(sys.error(s"missing $holderRefName"))

      if (HelixBarriers.HelixInlineCsetFilterMaxInsts > 0) {
        assertTrue(
          "LVB cold block must load heapBase for inline range filter",
          countStateFieldLoads(
            loadInsts,
            HelixBarriers.GCHelixStateHeapBaseIdx.value
          ) >= 1
        )
        assertTrue(
          "LVB cold block must load heapSize for inline range filter",
          countStateFieldLoads(
            loadInsts,
            HelixBarriers.GCHelixStateHeapSizeIdx.value
          ) >= 1
        )
        assertTrue(
          "LVB cold block must load regionShift for inline csetTable index",
          countStateFieldLoads(
            loadInsts,
            HelixBarriers.GCHelixStateRegionShiftIdx.value
          ) >= 1
        )
        assertTrue(
          "LVB cold block must load csetTable pointer for inline CSet filter",
          countStateFieldLoads(
            loadInsts,
            HelixBarriers.GCHelixStateCSetTableIdx.value
          ) >= 1
        )
      } else {
        assertEquals(
          "With HelixInlineCsetFilterMaxInsts=0, LVB cold block must not inline heapBase load",
          0,
          countStateFieldLoads(
            loadInsts,
            HelixBarriers.GCHelixStateHeapBaseIdx.value
          )
        )
        assertEquals(
          "With HelixInlineCsetFilterMaxInsts=0, LVB cold block must not inline heapSize load",
          0,
          countStateFieldLoads(
            loadInsts,
            HelixBarriers.GCHelixStateHeapSizeIdx.value
          )
        )
        assertEquals(
          "With HelixInlineCsetFilterMaxInsts=0, LVB cold block must not inline regionShift load",
          0,
          countStateFieldLoads(
            loadInsts,
            HelixBarriers.GCHelixStateRegionShiftIdx.value
          )
        )
        assertEquals(
          "With HelixInlineCsetFilterMaxInsts=0, LVB cold block must not inline csetTable load",
          0,
          countStateFieldLoads(
            loadInsts,
            HelixBarriers.GCHelixStateCSetTableIdx.value
          )
        )
      }

      val thisId = loadInsts.head match {
        case nir.Inst.Label(_, Seq(param)) => param.id
        case other => sys.error(s"unexpected entry inst: $other")
      }
      val fieldIdsWithIdx = loadInsts.zipWithIndex.collect {
        case (
              nir.Inst.Let(
                id,
                nir.Op.Elem(_, nir.Val.Local(baseId, _), _),
                _
              ),
              idx
            ) if baseId == thisId =>
          (id, idx)
      }
      assertEquals(
        "Expected hot-block field GEP plus sunk cold-block field GEP in Holder#ref",
        2,
        fieldIdsWithIdx.size
      )
      val (hotFieldId, hotFieldIdx) = fieldIdsWithIdx(0)
      val (coldFieldId, coldFieldIdx) = fieldIdsWithIdx(1)
      if (HelixBarriers.HelixInlineCsetFilterMaxInsts > 0) {
        val csetTableElemIdx = loadInsts.indexWhere {
          case nir.Inst.Let(
                _,
                nir.Op.Elem(
                  _,
                  nir.Val.Global(g: nir.Global.Member, _),
                  Seq(_, nir.Val.Int(idx))
                ),
                _
              ) =>
            g.sig.unmangled == nir.Sig.Extern("scalanative_GC_helix_state") &&
              idx == HelixBarriers.GCHelixStateCSetTableIdx.value
          case _ => false
        }
        assertTrue(
          "Sunk cold-block field GEP must be materialized strictly after csetTable filter",
          csetTableElemIdx >= 0 && coldFieldIdx > csetTableElemIdx
        )
      } else {
        val evacElemIdx = loadInsts.indexWhere {
          case nir.Inst.Let(
                _,
                nir.Op.Elem(
                  _,
                  nir.Val.Global(g: nir.Global.Member, _),
                  Seq(_, nir.Val.Int(idx))
                ),
                _
              ) =>
            g.sig.unmangled == nir.Sig.Extern("scalanative_GC_helix_state") &&
              idx == HelixBarriers.GCHelixStateEvacIdx.value
          case _ => false
        }
        val coldLabelIdx = loadInsts.indexWhere(
          {
            case _: nir.Inst.Label => true
            case _                 => false
          },
          from = evacElemIdx + 1
        )
        assertTrue(
          "Sunk cold-block field GEP must live inside the cold basic block after the evacActive branch",
          evacElemIdx >= 0 && coldLabelIdx > evacElemIdx && coldFieldIdx > coldLabelIdx
        )
      }
      val totalUsesOfHotFieldPtr = loadInsts.count {
        case nir.Inst.Let(_, op, _) =>
          op match {
            case nir.Op.Load(_, nir.Val.Local(p, _), _, _, _) => p == hotFieldId
            case nir.Op.Call(_, _, args)                      =>
              args.exists {
                case nir.Val.Local(p, _) => p == hotFieldId
                case _                   => false
              }
            case _ => false
          }
        case _ => false
      }
      assertEquals(
        "Hot-block field GEP must have single use (sunk re-materialization in cold callL)",
        1,
        totalUsesOfHotFieldPtr
      )
      assertTrue(
        "Cold CSet-hit barrier call must receive sunk coldFieldId",
        loadInsts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), args),
                _
              ) =>
            n.sig.unmangled == nir.Sig.Extern(
              "scalanative_GC_helix_load_barrier"
            ) &&
              args.exists {
                case nir.Val.Local(p, _) => p == coldFieldId
                case _                   => false
              }
          case _ => false
        }
      )

      val stackPtrToIntInsts = mainMethod(
        defns,
        "storeRefViaPtrToIntOnStack",
        Seq(nir.Rt.Object, nir.Type.Size)
      )
      assertFalse(
        "Ptrtoint reference store into stackalloc slot must elide SATB barrier",
        hasExternCall(stackPtrToIntInsts, "scalanative_GC_helix_satb_barrier")
      )
      assertEquals(
        "Ptrtoint reference store into stackalloc slot must elide card mark",
        0,
        countStateFieldLoads(
          stackPtrToIntInsts,
          HelixBarriers.GCHelixStateCardTableIdx.value
        ) + countStateFieldLoads(
          stackPtrToIntInsts,
          HelixBarriers.GCHelixStateCardTableBiasIdx.value
        )
      )

      val objArrUpdateName = nir.Rt.ObjectArray.name.member(
        nir.Sig
          .Method("update", Seq(nir.Type.Int, nir.Rt.Object, nir.Type.Unit))
      )
      val objArrUpdateInsts = defns
        .collectFirst {
          case d: nir.Defn.Define if d.name == objArrUpdateName => d.insts
        }
        .getOrElse(sys.error(s"missing $objArrUpdateName"))
      assertTrue(
        "In-place ObjectArray.update must recognize guaranteed-in-heap base and use branchless cardTableBias",
        countStateFieldLoads(
          objArrUpdateInsts,
          HelixBarriers.GCHelixStateCardTableBiasIdx.value
        ) >= 1
      )
      assertEquals(
        "In-place ObjectArray.update must not fall back to range-checked cardTable",
        0,
        countStateFieldLoads(
          objArrUpdateInsts,
          HelixBarriers.GCHelixStateCardTableIdx.value
        )
      )
    }
  }

  @Test def helixRawToRefConversionLvbAndBarrierVerifierGateA(): Unit = {
    import scala.concurrent.Await
    import scala.concurrent.duration._
    import scala.scalanative.build.BuildThreads.Implicits.global

    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.runtime.{Intrinsics, RawPtr}
           |import scala.scalanative.unsafe._
           |
           |final class RefCell(var value: AnyRef)
           |final class PtrSlot(var p: Ptr[Byte])
           |sealed abstract class ImmortalCode(val code: Int)
           |object ImmortalCodeA extends ImmortalCode(1) { var counter: Int = 1 }
           |object ImmortalCodeB extends ImmortalCode(2) { var counter: Int = 2 }
           |
           |object Main {
           |  var sink: AnyRef = null
           |  @noinline def safepointTick(): Unit = { sink = new RefCell(null) }
           |
           |  @noinline def derefPtrAnyRef(p: Ptr[AnyRef]): AnyRef = !p
           |
           |  @noinline def castLongAddrToRef(addr: Long): AnyRef =
           |    Intrinsics.castRawPtrToObject(Intrinsics.castLongToRawPtr(addr))
           |
           |  @noinline def directRoundTripNoSafepoint(x: AnyRef): AnyRef =
           |    Intrinsics.castRawPtrToObject(Intrinsics.castObjectToRawPtr(x))
           |
           |  @noinline def toRawOpaque(x: AnyRef): RawPtr =
           |    Intrinsics.castObjectToRawPtr(x)
           |
           |  @noinline def roundTripAcrossSafepoint(x: AnyRef): AnyRef = {
           |    val raw: RawPtr = toRawOpaque(x)
           |    safepointTick()
           |    Intrinsics.castRawPtrToObject(raw)
           |  }
           |
           |  @noinline def readCell(c: RefCell): AnyRef = c.value
           |  @noinline def writeCell(c: RefCell, v: AnyRef): Unit = { c.value = v }
           |  @noinline def writeBranch(
           |      cond: Boolean,
           |      c1: RefCell,
           |      c2: RefCell,
           |      v: AnyRef
           |  ): Unit = {
           |    if (cond) c1.value = v else c2.value = v
           |  }
           |  @noinline def escapeBoxedPtr(s: PtrSlot, b: Array[Byte], i: Int): Unit = {
           |    s.p = b.at(i)
           |  }
           |  @noinline def escapeTwoBoxedPtrs(
           |      s1: PtrSlot,
           |      s2: PtrSlot,
           |      b1: Ptr[Byte],
           |      b2: Ptr[Byte]
           |  ): Unit = {
           |    s1.p = b1
           |    s2.p = b2
           |  }
           |  @noinline def observeAcrossSafepoint(r: AnyRef): Unit = {
           |    sink = r
           |    safepointTick()
           |  }
           |  @noinline def storeFreshAfterSafepoint(v: AnyRef): RefCell = {
           |    val c = new RefCell(null)
           |    observeAcrossSafepoint(c)
           |    c.value = v
           |    c
           |  }
           |  @noinline def storeDowncastImmortalAfterSafepoint(
           |      x: AnyRef
           |  ): RefCell = {
           |    val code = x.asInstanceOf[ImmortalCode]
           |    val c = new RefCell(null)
           |    observeAcrossSafepoint(c)
           |    c.value = code
           |    c
           |  }
           |  @noinline def escapeDowncastBoxedPtr(
           |      s: RefCell,
           |      rawObj: AnyRef
           |  ): Unit = {
           |    val p = rawObj.asInstanceOf[Ptr[Byte]]
           |    s.value = p
           |  }
           |  @noinline def deadUnwindBoxedPtrEscape(
           |      s: PtrSlot,
           |      b: Array[Byte],
           |      i: Int
           |  ): Byte = {
           |    val p: Ptr[Byte] = b.at(i)
           |    try {
           |      !p
           |    } catch {
           |      case _: Throwable =>
           |        s.p = p
           |        0.toByte
           |    }
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val slot = stackalloc[AnyRef]()
           |    !slot = args
           |    val a = derefPtrAnyRef(slot)
           |    val addr = Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(a))
           |    val b = castLongAddrToRef(addr)
           |    val c = directRoundTripNoSafepoint(b)
           |    val d = roundTripAcrossSafepoint(c)
           |    val cell = storeFreshAfterSafepoint(d)
           |    val codeArg: AnyRef =
           |      if (args.nonEmpty) ImmortalCodeA else ImmortalCodeB
           |    ImmortalCodeA.counter += 1
           |    ImmortalCodeB.counter += 1
           |    val immortalCell = storeDowncastImmortalAfterSafepoint(codeArg)
           |    writeCell(cell, readCell(cell))
           |    writeBranch(args.nonEmpty, cell, cell, d)
           |    val ps = new PtrSlot(null)
           |    val ps2 = new PtrSlot(null)
           |    val arr8 = new Array[Byte](8)
           |    escapeBoxedPtr(ps, arr8, 0)
           |    escapeTwoBoxedPtrs(ps, ps2, arr8.at(0), arr8.at(1))
           |    val boxedObj: AnyRef = arr8.at(0)
           |    escapeDowncastBoxedPtr(cell, boxedObj)
           |    val deadUnwByte = deadUnwindBoxedPtrEscape(ps, arr8, 0)
           |    println((cell.value, immortalCell.value, ps.p, ps2.p, deadUnwByte))
           |  }
           |}""".stripMargin
    )

    def findDefn(defns: Seq[nir.Defn], method: String): nir.Defn.Define =
      defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name.owner == nir.Global.Top("Main$") &&
                (d.name.sig.unmangled match {
                  case nir.Sig.Method(`method`, _, _) => true
                  case _                              => false
                }) =>
            d
        }
        .getOrElse(sys.error(s"missing Main$$.$method"))

    def hasExternCall(insts: Seq[nir.Inst], sym: String): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }

    def expectRuleFailure(
        expectedRule: String,
        msg: String
    )(runVerify: => Unit): Unit = {
      try {
        runVerify
        fail(s"Expected HelixBarrierVerificationException($expectedRule): $msg")
      } catch {
        case ex: HelixBarrierVerificationException =>
          assertEquals(msg, expectedRule, ex.rule)
      }
    }

    Seq(true, false).foreach { compressed =>
      optimize(
        entry = "Main",
        sources = sources,
        setupConfig = _.withBaseName("Main")
          .withGC(build.GC.helix)
          .withMode(build.Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
          .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
      ) { (config, optimized) =>
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val platform: PlatformInfo = PlatformInfo(config)
        implicit val metadata: Metadata =
          new Metadata(optimized, config, proxies)
        implicit val logger: build.Logger = config.logger

        val origGenerated = Generate(
          build.ScalaNative.encodedMainClass(config),
          optimized.defns ++ proxies
        )
        val loweredDefns =
          Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

        val expectedWideLvb =
          if (compressed) "scalanative_GC_helix_load_barrier_wide"
          else "scalanative_GC_helix_load_barrier"

        // 1. Tag.Class.load (`!ptr` on Ptr[AnyRef]) emits wide LVB with non-null self-heal slot
        val derefLowered = findDefn(loweredDefns, "derefPtrAnyRef")
        assertTrue(
          s"Tag.Class.load (!ptr) must emit $expectedWideLvb (compressed=$compressed)",
          hasExternCall(derefLowered.insts, expectedWideLvb)
        )
        assertTrue(
          s"Tag.Class.load (!ptr) LVB must pass non-null self-healing slot pointer (compressed=$compressed)",
          derefLowered.insts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op.Call(
                    _,
                    nir.Val.Global(n: nir.Global.Member, _),
                    Seq(_, slotArg)
                  ),
                  _
                ) if n.sig.unmangled == nir.Sig.Extern(expectedWideLvb) =>
              slotArg != nir.Val.Null
            case _ => false
          }
        )

        // 2. Inttoptr -> castRawPtrToObject emits wide LVB
        val inttoptrLowered = findDefn(loweredDefns, "castLongAddrToRef")
        assertTrue(
          s"Inttoptr -> AnyRef must emit $expectedWideLvb (compressed=$compressed)",
          hasExternCall(inttoptrLowered.insts, expectedWideLvb)
        )

        // 3. Direct Ref -> Ptr -> Ref without safepoint elides LVB; across safepoint emits wide LVB
        val rtNoSp = findDefn(loweredDefns, "directRoundTripNoSafepoint")
        assertFalse(
          s"Safepoint-free Ref -> Ptr -> Ref round-trip must elide LVB (compressed=$compressed)",
          hasExternCall(rtNoSp.insts, expectedWideLvb) ||
            hasExternCall(rtNoSp.insts, "scalanative_GC_helix_load_barrier")
        )
        val rtAcrossSp = findDefn(loweredDefns, "roundTripAcrossSafepoint")
        assertTrue(
          s"Ref -> Ptr -> Ref crossing a safepoint must emit $expectedWideLvb (compressed=$compressed)",
          hasExternCall(rtAcrossSp.insts, expectedWideLvb)
        )

        // Gate A: 6 Negative Mutation Self-Tests for HelixBarrierVerifier (V1..V6)
        val readOrig = findDefn(origGenerated, "readCell")
        val readLow = findDefn(loweredDefns, "readCell")
        val derefOrig = findDefn(origGenerated, "derefPtrAnyRef")
        val writeOrig = findDefn(origGenerated, "writeCell")
        val writeLow = findDefn(loweredDefns, "writeCell")
        val escOrig = findDefn(origGenerated, "escapeBoxedPtr")
        val escLow = findDefn(loweredDefns, "escapeBoxedPtr")
        val postSpOrig = findDefn(origGenerated, "storeFreshAfterSafepoint")
        val postSpLow = findDefn(loweredDefns, "storeFreshAfterSafepoint")

        // Gate A-V1: Surviving unlowered high-level NIR op
        expectRuleFailure("V1", "Surviving Op.Fieldload must fail V1") {
          HelixBarrierVerifier.verify(readLow, readOrig.insts, readOrig.insts)
        }

        // Gate A-V2 (a): Stripped LVB on Fieldload
        val v2LoadMutant = readLow.insts.map {
          case let @ nir.Inst.Let(
                id,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), args),
                unw
              )
              if n.sig.unmangled == nir.Sig.Extern(
                "scalanative_GC_helix_load_barrier"
              ) =>
            nir.Inst.Let(id, nir.Op.Copy(args.head), unw)(let.pos, let.scopeId)
          case other => other
        }
        expectRuleFailure("V2", "Stripped LVB on Fieldload must fail V2") {
          HelixBarrierVerifier.verify(readLow, readOrig.insts, v2LoadMutant)
        }

        // Gate A-V2 (b): Stripped wide LVB on raw-to-ref Tag.Class.load
        val v2RawToRefMutant = derefLowered.insts.map {
          case let @ nir.Inst.Let(
                id,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), args),
                unw
              ) if n.sig.unmangled == nir.Sig.Extern(expectedWideLvb) =>
            nir.Inst.Let(id, nir.Op.Copy(args.head), unw)(let.pos, let.scopeId)
          case other => other
        }
        expectRuleFailure(
          "V2",
          "Stripped wide LVB on Tag.Class.load must fail V2"
        ) {
          HelixBarrierVerifier.verify(
            derefLowered,
            derefOrig.insts,
            v2RawToRefMutant
          )
        }

        // Gate A-V3: Stripped pre-write Yuasa-SATB call on non-fresh store
        val v3Mutant = writeLow.insts.filterNot {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
                _
              ) =>
            n.sig.unmangled == nir.Sig.Extern(
              "scalanative_GC_helix_satb_barrier"
            )
          case _ => false
        }
        expectRuleFailure(
          "V3",
          "Stripped SATB pre-write barrier must fail V3"
        ) {
          HelixBarrierVerifier.verify(writeLow, writeOrig.insts, v3Mutant)
        }

        // Gate A-V4 (a): Stripped post-write generational card mark
        val v4NoCardMutant = writeLow.insts.filterNot {
          case nir.Inst.Let(
                _,
                nir.Op.Store(nir.Type.Byte, _, nir.Val.Byte(1), _, _, _),
                _
              ) =>
            true
          case _ => false
        }
        expectRuleFailure("V4", "Stripped post-write card mark must fail V4") {
          HelixBarrierVerifier.verify(writeLow, writeOrig.insts, v4NoCardMutant)
        }

        // Gate A-V4 (b): Stripped atomic MemoryOrder on reference store
        val v4NonAtomicMutant = writeLow.insts.map {
          case let @ nir.Inst.Let(
                id,
                nir.Op.Store(ty, ptr, v, Some(_), nir.MemoryAccess.Field, _),
                unw
              ) if ty != nir.Type.Byte =>
            nir.Inst.Let(
              id,
              nir.Op.Store(ty, ptr, v, None, nir.MemoryAccess.Field),
              unw
            )(let.pos, let.scopeId)
          case other => other
        }
        expectRuleFailure(
          "V4",
          "Non-atomic heap reference store must fail V4"
        ) {
          HelixBarrierVerifier.verify(
            writeLow,
            writeOrig.insts,
            v4NonAtomicMutant
          )
        }

        // Gate A-V5: Stripped register_raw_ptr_owner on escaping BoxedPtr
        val v5Mutant = escLow.insts.filterNot {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
                _
              ) =>
            n.sig.unmangled == nir.Sig.Extern(
              "scalanative_GC_helix_register_raw_ptr_owner"
            )
          case _ => false
        }
        expectRuleFailure(
          "V5",
          "Stripped BoxedPtr escape registration must fail V5"
        ) {
          HelixBarrierVerifier.verify(escLow, escOrig.insts, v5Mutant)
        }

        // Gate A-V6: Stripped SATB on store into formerly fresh allocation AFTER safepoint
        val v6Mutant = postSpLow.insts.filterNot {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
                _
              ) =>
            n.sig.unmangled == nir.Sig.Extern(
              "scalanative_GC_helix_satb_barrier"
            )
          case _ => false
        }
        expectRuleFailure(
          "V6",
          "Post-safepoint store into formerly fresh allocation without SATB must fail V6"
        ) {
          HelixBarrierVerifier.verify(postSpLow, postSpOrig.insts, v6Mutant)
        }

        // ---------------------------------------------------------------------
        // Gate A2: 6 Adversarial Formal-Gap Regression Self-Tests
        // ---------------------------------------------------------------------
        val pos = readLow.pos
        val scope = nir.ScopeId.TopLevel

        // 1. Non-RPO `if/else` diamond (`entry -> elseL -> retL -> thenL`): valid
        //    non-RPO passes, while stripping card mark on `thenL` placed AFTER
        //    `retL: ret` MUST fail V4 via CFG fixed-point dataflow.
        val writeBrOrig = findDefn(origGenerated, "writeBranch")
        val writeBrLow = findDefn(loweredDefns, "writeBranch")
        val brBlocks = {
          val buf = scala.collection.mutable.ArrayBuffer
            .empty[scala.collection.mutable.ArrayBuffer[nir.Inst]]
          writeBrLow.insts.foreach {
            case lbl: nir.Inst.Label =>
              buf += scala.collection.mutable.ArrayBuffer[nir.Inst](lbl)
            case inst =>
              buf.last += inst
          }
          buf.map(_.toSeq).toSeq
        }
        val entryBlk = brBlocks.head
        val retBlk = brBlocks
          .find(_.last.isInstanceOf[nir.Inst.Ret])
          .getOrElse(sys.error("missing Ret block in writeBranch"))
        val cardStoreBlk = brBlocks.tail
          .find { b =>
            (b ne retBlk) && b.exists {
              case nir.Inst.Let(
                    _,
                    nir.Op.Store(nir.Type.Byte, _, nir.Val.Byte(1), _, _, _),
                    _
                  ) =>
                true
              case _ => false
            }
          }
          .getOrElse(
            sys.error("missing branch card-store block in writeBranch")
          )
        val middleBlks =
          brBlocks.tail.filterNot(b => (b eq retBlk) || (b eq cardStoreBlk))
        val nonRpoValidInsts =
          (Seq(entryBlk) ++ middleBlks ++ Seq(retBlk, cardStoreBlk)).flatten
        HelixBarrierVerifier.verify(
          writeBrLow,
          writeBrOrig.insts,
          nonRpoValidInsts
        )
        val strippedCardStoreBlk = cardStoreBlk.filterNot {
          case nir.Inst.Let(
                _,
                nir.Op.Store(nir.Type.Byte, _, nir.Val.Byte(1), _, _, _),
                _
              ) =>
            true
          case _ => false
        }
        val nonRpoMissingCardInsts =
          (Seq(entryBlk) ++ middleBlks ++ Seq(
            retBlk,
            strippedCardStoreBlk
          )).flatten
        expectRuleFailure(
          "V4",
          "Non-RPO branch placed after Ret block missing card mark must fail V4"
        ) {
          HelixBarrierVerifier.verify(
            writeBrLow,
            writeBrOrig.insts,
            nonRpoMissingCardInsts
          )
        }

        // 2. Returning pre-LVB `%raw` directly even after calling LVB on `%raw`
        //    (discarding the LVB-resolved return value) MUST fail V2.
        val lvbRawPtrArg = readLow.insts
          .collectFirst {
            case nir.Inst.Let(
                  _,
                  nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), args),
                  _
                )
                if n.sig.unmangled == nir.Sig.Extern(
                  "scalanative_GC_helix_load_barrier"
                ) =>
              args.head
          }
          .getOrElse(sys.error("missing load_barrier rawPtr arg in readCell"))
        val leakId = nir.Local(990001L)
        val v2DiscardedLvbReturnMutant = readLow.insts.flatMap {
          case ret: nir.Inst.Ret =>
            Seq(
              nir.Inst.Let(
                leakId,
                nir.Op.Conv(nir.Conv.Bitcast, readLow.ty.ret, lvbRawPtrArg),
                nir.Next.None
              )(pos, scope),
              nir.Inst.Ret(nir.Val.Local(leakId, readLow.ty.ret))(ret.pos)
            )
          case other => Seq(other)
        }
        expectRuleFailure(
          "V2",
          "Returning pre-LVB raw pointer after discarding LVB output must fail V2"
        ) {
          HelixBarrierVerifier.verify(
            readLow,
            readOrig.insts,
            v2DiscardedLvbReturnMutant
          )
        }

        // 3. Slow-path `scalanative_GC_helix_load_barrier` called without a
        //    Must-dominating `evacActive != 0` branch (even when `evacActive`
        //    is loaded earlier in the method) MUST fail V2.
        var replacedEvacIf = false
        val v2UnguardedSlowLvbMutant = readLow.insts.map {
          case iff @ nir.Inst.If(
                _,
                thenNext @ nir.Next.Label(_, Nil),
                nir.Next.Label(_, Seq(_))
              ) if !replacedEvacIf =>
            replacedEvacIf = true
            nir.Inst.Jump(thenNext)(iff.pos)
          case other => other
        }
        assertTrue(
          "Must locate evacActive branch in readCell",
          replacedEvacIf
        )
        expectRuleFailure(
          "V2",
          "Slow-path load_barrier without Must-dominating evacActive != 0 branch must fail V2"
        ) {
          HelixBarrierVerifier.verify(
            readLow,
            readOrig.insts,
            v2UnguardedSlowLvbMutant
          )
        }

        // 4. Open `doneL(%merged)` phi receiving LVB-resolved value on one edge
        //    and unguarded `%raw` on a non-`evacActive == 0` edge MUST fail V2.
        val thisParam = readLow.insts.head match {
          case nir.Inst.Label(_, params) => params.head
          case other => sys.error(s"unexpected entry inst: $other")
        }
        val fakeCondId = nir.Local(990002L)
        val evacGateLbl = nir.Local(990003L)
        var splitEvacPhi = false
        val v2OpenPhiMutant = readLow.insts.flatMap {
          case iff @ nir.Inst.If(
                evacCond,
                slowNext @ nir.Next.Label(_, Nil),
                doneFastNext @ nir.Next.Label(_, Seq(_))
              ) if !splitEvacPhi =>
            splitEvacPhi = true
            Seq(
              nir.Inst.Let(
                fakeCondId,
                nir.Op.Comp(
                  nir.Comp.Ine,
                  thisParam.ty,
                  thisParam,
                  nir.Val.Null
                ),
                nir.Next.None
              )(pos, scope),
              nir.Inst.If(
                nir.Val.Local(fakeCondId, nir.Type.Bool),
                nir.Next.Label(evacGateLbl, Nil),
                doneFastNext
              )(iff.pos),
              nir.Inst.Label(evacGateLbl, Nil)(pos),
              nir.Inst.If(evacCond, slowNext, doneFastNext)(iff.pos)
            )
          case other => Seq(other)
        }
        assertTrue("Must split evacActive phi in readCell", splitEvacPhi)
        expectRuleFailure(
          "V2",
          "Open doneL(%merged) phi with unguarded raw edge must fail V2"
        ) {
          HelixBarrierVerifier.verify(
            readLow,
            readOrig.insts,
            v2OpenPhiMutant
          )
        }

        // 5. Surviving raw `scalanative_atomic_compare_exchange_strong_intptr`
        //    MUST fail V1, and surviving `scalanative_atomic_store_intptr`
        //    without SATB or Card Mark MUST fail V3 / V4.
        val externOwner = nir.Global.Top("__extern")
        val rawCasGlobal = nir.Val.Global(
          externOwner.member(
            nir.Sig.Extern("scalanative_atomic_compare_exchange_strong_intptr")
          ),
          nir.Type.Ptr
        )
        val rawCasSig = nir.Type.Function(
          Seq(nir.Type.Ptr, nir.Type.Ptr, nir.Type.Size),
          nir.Type.Bool
        )
        val v1RawCasMutant = writeLow.insts.flatMap {
          case ret: nir.Inst.Ret =>
            Seq(
              nir.Inst.Let(
                nir.Local(990004L),
                nir.Op.Call(
                  rawCasSig,
                  rawCasGlobal,
                  Seq(nir.Val.Null, nir.Val.Null, nir.Val.Size(0))
                ),
                nir.Next.None
              )(pos, scope),
              ret
            )
          case other => Seq(other)
        }
        expectRuleFailure(
          "V1",
          "Surviving unlowered atomic_compare_exchange_strong_intptr must fail V1"
        ) {
          HelixBarrierVerifier.verify(writeLow, writeOrig.insts, v1RawCasMutant)
        }

        val rawAtomicStoreGlobal = nir.Val.Global(
          externOwner.member(
            nir.Sig.Extern("scalanative_atomic_store_intptr")
          ),
          nir.Type.Ptr
        )
        val rawAtomicStoreSig = nir.Type.Function(
          Seq(nir.Type.Ptr, nir.Type.Size),
          nir.Type.Unit
        )
        val vParamVal = writeLow.insts.head match {
          case nir.Inst.Label(_, params) => params.last
          case other => sys.error(s"unexpected entry inst: $other")
        }
        var replacedFieldStore = false
        val atomicStoreValidInsts = writeLow.insts.flatMap {
          case let @ nir.Inst.Let(
                id,
                nir.Op.Store(
                  ty,
                  slotPtr,
                  _,
                  Some(_),
                  nir.MemoryAccess.Field,
                  _
                ),
                unw
              ) if ty != nir.Type.Byte && !replacedFieldStore =>
            replacedFieldStore = true
            val castPtrId = nir.Local(990005L)
            val castSizeId = nir.Local(990006L)
            Seq(
              nir.Inst.Let(
                castPtrId,
                nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, vParamVal),
                nir.Next.None
              )(pos, scope),
              nir.Inst.Let(
                castSizeId,
                nir.Op.Conv(
                  nir.Conv.Ptrtoint,
                  nir.Type.Size,
                  nir.Val.Local(castPtrId, nir.Type.Ptr)
                ),
                nir.Next.None
              )(pos, scope),
              nir.Inst.Let(
                id,
                nir.Op.Call(
                  rawAtomicStoreSig,
                  rawAtomicStoreGlobal,
                  Seq(slotPtr, nir.Val.Local(castSizeId, nir.Type.Size))
                ),
                unw
              )(let.pos, let.scopeId)
            )
          case other => Seq(other)
        }
        assertTrue(
          "Must replace field store with atomic_store_intptr",
          replacedFieldStore
        )
        HelixBarrierVerifier.verify(
          writeLow,
          writeOrig.insts,
          atomicStoreValidInsts
        )
        val atomicStoreNoSatbMutant = atomicStoreValidInsts.filterNot {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
                _
              ) =>
            n.sig.unmangled == nir.Sig.Extern(
              "scalanative_GC_helix_satb_barrier"
            )
          case _ => false
        }
        expectRuleFailure(
          "V3",
          "Surviving atomic_store_intptr without SATB barrier must fail V3"
        ) {
          HelixBarrierVerifier.verify(
            writeLow,
            writeOrig.insts,
            atomicStoreNoSatbMutant
          )
        }
        val atomicStoreNoCardMutant = atomicStoreValidInsts.filterNot {
          case nir.Inst.Let(
                _,
                nir.Op.Store(nir.Type.Byte, _, nir.Val.Byte(1), _, _, _),
                _
              ) =>
            true
          case _ => false
        }
        expectRuleFailure(
          "V4",
          "Surviving atomic_store_intptr without post-write card mark must fail V4"
        ) {
          HelixBarrierVerifier.verify(
            writeLow,
            writeOrig.insts,
            atomicStoreNoCardMutant
          )
        }

        // 6. Two escaping `BoxedPtr` values `(%b1, %b2)` where `%b1` is
        //    guarded-registered TWICE (`actualRegisters == expectedEscapes == 2`)
        //    and `%b2` is registered ZERO times MUST fail V5.
        val esc2Orig = findDefn(origGenerated, "escapeTwoBoxedPtrs")
        val esc2Low = findDefn(loweredDefns, "escapeTwoBoxedPtrs")
        val (b1Param, b2Param) = esc2Low.insts.head match {
          case nir.Inst.Label(_, params) if params.size >= 5 =>
            (params(3), params(4))
          case other =>
            sys.error(s"unexpected escapeTwoBoxedPtrs params: $other")
        }
        var hijackedB2RegCast = false
        val v5DupB1SkipB2Mutant = esc2Low.insts.map {
          case let @ nir.Inst.Let(
                id,
                nir.Op.Conv(
                  nir.Conv.Bitcast,
                  nir.Type.Ptr,
                  nir.Val.Local(srcId, _)
                ),
                unw
              ) if srcId == b2Param.id && !hijackedB2RegCast =>
            hijackedB2RegCast = true
            nir.Inst.Let(
              id,
              nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, b1Param),
              unw
            )(let.pos, let.scopeId)
          case other => other
        }
        assertTrue(
          "Must hijack b2 registration Bitcast to b1 in escapeTwoBoxedPtrs",
          hijackedB2RegCast
        )
        expectRuleFailure(
          "V5",
          "Duplicate registration of %b1 while %b2 escapes unregistered must fail V5"
        ) {
          HelixBarrierVerifier.verify(
            esc2Low,
            esc2Orig.insts,
            v5DupB1SkipB2Mutant
          )
        }

        // 6b. A cast of a `BoxedPtr` that cannot succeed jumps to the block that
        //     throws before it registers anything. That block reads the class of
        //     the object and must pass, unless it hands on the object itself.
        def withFailedCast(
            passObject: Boolean,
            passAsSecondParam: Boolean = false
        ): Seq[nir.Inst] = {
          val entry = esc2Low.insts.head
          val pos = entry.pos
          val scope = nir.ScopeId.TopLevel
          def let(id: Long, op: nir.Op): nir.Inst =
            nir.Inst.Let(nir.Local(id), op, nir.Next.None)(pos, scope)
          val failL = nir.Local(990401L)
          val restL = nir.Local(990402L)
          val obj = nir.Val.Local(nir.Local(990403L), nir.Type.Ptr)
          val cls = nir.Val.Local(nir.Local(990404L), nir.Type.Ptr)
          val from = nir.Val.Local(nir.Local(990405L), nir.Type.Ptr)
          val isNull = nir.Val.Local(nir.Local(990406L), nir.Type.Bool)
          val jumpArgs =
            if (passAsSecondParam) Seq(nir.Val.Null, b2Param)
            else Seq(b2Param, nir.Val.Null)
          Seq(
            entry,
            let(
              990406L,
              nir.Op.Comp(nir.Comp.Ieq, nir.Type.Ptr, b2Param, nir.Val.Null)
            ),
            nir.Inst.If(
              isNull,
              nir.Next(restL),
              nir.Next.Label(failL, jumpArgs)
            )(pos),
            nir.Inst.Label(restL, Seq.empty)(pos)
          ) ++ esc2Low.insts.tail ++ Seq(
            nir.Inst.Label(failL, Seq(obj, cls))(pos),
            let(990405L, nir.Op.Load(nir.Type.Ptr, obj)),
            let(
              990407L,
              nir.Op.Call(
                Lower.throwClassCastTy,
                Lower.throwClassCastVal,
                Seq(nir.Val.Null, if (passObject) obj else from, cls)
              )
            ),
            nir.Inst.Unreachable(nir.Next.None)(pos)
          )
        }
        HelixBarrierVerifier.verify(
          esc2Low,
          esc2Orig.insts,
          withFailedCast(passObject = false)
        )
        expectRuleFailure(
          "V5",
          "A failed cast that hands on an unregistered BoxedPtr must fail V5"
        ) {
          HelixBarrierVerifier.verify(
            esc2Low,
            esc2Orig.insts,
            withFailedCast(passObject = true)
          )
        }
        expectRuleFailure(
          "V5",
          "A failed cast that passes an unregistered BoxedPtr via a forwarded second block parameter must fail V5"
        ) {
          HelixBarrierVerifier.verify(
            esc2Low,
            esc2Orig.insts,
            withFailedCast(passObject = false, passAsSecondParam = true)
          )
        }

        // 7. Regression: storing a downcast immortal subtype (`As`/`Bitcast` lowered
        //    to `Op.Copy(%x : Object)`) into a post-safepoint formerly-fresh object
        //    must emit SATB, elide the post-write card mark, and PASS verification
        //    without false-positive V6 (compressed & wide).
        val immDowncastOrig =
          findDefn(origGenerated, "storeDowncastImmortalAfterSafepoint")
        val immDowncastLow =
          findDefn(loweredDefns, "storeDowncastImmortalAfterSafepoint")
        val hasCardMarkByteStore: Seq[nir.Inst] => Boolean = _.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Store(nir.Type.Byte, _, nir.Val.Byte(1), Some(_), _, _),
                _
              ) =>
            true
          case _ => false
        }
        assertTrue(
          s"Positive control: non-immortal post-safepoint store must emit card mark (compressed=$compressed)",
          hasCardMarkByteStore(postSpLow.insts)
        )
        assertTrue(
          s"Post-safepoint immortal downcast store must still emit SATB (compressed=$compressed)",
          hasExternCall(
            immDowncastLow.insts,
            "scalanative_GC_helix_satb_barrier"
          )
        )
        assertFalse(
          s"Post-safepoint immortal downcast store must elide card mark (compressed=$compressed)",
          hasCardMarkByteStore(immDowncastLow.insts)
        )
        HelixBarrierVerifier.verify(
          immDowncastLow,
          immDowncastOrig.insts,
          immDowncastLow.insts
        )

        // 8. Regression: compressed store of a downcast `BoxedPtr` (`As`/`Bitcast`
        //    lowered to `Op.Copy(%rawObj : Object)`) with `register_raw_ptr_owner`
        //    stripped MUST still fail V5 via per-SSA compressed-store provenance
        //    (verified with empty `origInsts` so V5 cannot rely on `origCfg` counts).
        val escDowncastLow = findDefn(loweredDefns, "escapeDowncastBoxedPtr")
        val escDowncastStripped = escDowncastLow.insts.filterNot {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
                _
              ) =>
            n.sig.unmangled == nir.Sig.Extern(
              "scalanative_GC_helix_register_raw_ptr_owner"
            )
          case _ => false
        }
        val noEscapeOrigInsts = Seq(
          nir.Inst.Label(nir.Local(0L), Seq.empty)(
            nir.SourcePosition.NoPosition
          ),
          nir.Inst.Ret(nir.Val.Unit)(nir.SourcePosition.NoPosition)
        )
        expectRuleFailure(
          "V5",
          s"Downcast BoxedPtr stored without register_raw_ptr_owner must fail V5 (compressed=$compressed)"
        ) {
          HelixBarrierVerifier.verify(
            escDowncastLow,
            noEscapeOrigInsts,
            escDowncastStripped
          )
        }

        // 8b. Same store in the shape precise-statepoint mode lowers it to: one
        //     late encode helper taking the value behind a widening `Bitcast` to
        //     `java.lang.Object`. The helper is no safepoint and must not hide
        //     that the value is a `BoxedPtr`.
        if (compressed) {
          import HelixBarriers.LateRefHelper
          val encodedId = escDowncastLow.insts.collectFirst {
            case nir.Inst.Let(
                  _,
                  nir.Op.Store(
                    nir.Type.Int,
                    _,
                    nir.Val.Local(id, _),
                    _,
                    nir.MemoryAccess.Field,
                    _
                  ),
                  _
                ) =>
              id
          }.get
          val boxed = escDowncastLow.insts.collectFirst {
            case nir.Inst.Let(
                  _,
                  nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, v: nir.Val.Local),
                  _
                ) if v.ty == nir.Type.Ref(nir.Rt.BoxedPtr.name) =>
              v
          }.get
          val helper =
            LateRefHelper.encode(LateRefHelper.HeapOnly, nonNull = false)
          val widenedId = nir.Local(990101L)
          def lateEncoded(insts: Seq[nir.Inst]): Seq[nir.Inst] =
            insts.flatMap {
              case let @ nir.Inst.Let(`encodedId`, _, unw) =>
                Seq(
                  nir.Inst.Let(
                    widenedId,
                    nir.Op.Conv(nir.Conv.Bitcast, nir.Rt.Object, boxed),
                    nir.Next.None
                  )(let.pos, let.scopeId),
                  nir.Inst.Let(
                    encodedId,
                    nir.Op.Call(
                      helper.sig,
                      helper.value,
                      Seq(nir.Val.Local(widenedId, nir.Rt.Object))
                    ),
                    unw
                  )(let.pos, let.scopeId)
                )
              case other => Seq(other)
            }
          val escOrig = findDefn(origGenerated, "escapeDowncastBoxedPtr")
          HelixBarrierVerifier.verify(
            escDowncastLow,
            escOrig.insts,
            lateEncoded(escDowncastLow.insts)
          )
          expectRuleFailure(
            "V5",
            "Late-encoded downcast BoxedPtr stored without register_raw_ptr_owner must fail V5"
          ) {
            HelixBarrierVerifier.verify(
              escDowncastLow,
              noEscapeOrigInsts,
              lateEncoded(escDowncastStripped)
            )
          }
        }

        // 9. Regression (compressed): merging an immortal encoded ref with an
        //    untracked non-zero Int at a phi before an un-card-marked store into a
        //    post-safepoint formerly-fresh allocation MUST fail V6.
        if (compressed) {
          val phiBranchL = nir.Local(990101L)
          val phiOtherL = nir.Local(990102L)
          val phiMergeL = nir.Local(990103L)
          val phiMergedVal = nir.Val.Local(nir.Local(990104L), nir.Type.Int)
          val phiCondId = nir.Local(990105L)
          var injectedPhiCount = 0
          val mixedPhiMutant = immDowncastLow.insts.flatMap {
            case let @ nir.Inst.Let(
                  id,
                  nir.Op.Store(
                    nir.Type.Int,
                    slotPtr,
                    encVal,
                    ord,
                    nir.MemoryAccess.Field,
                    _
                  ),
                  unw
                ) =>
              injectedPhiCount += 1
              val p = let.pos
              val s = let.scopeId
              Seq(
                nir.Inst.Let(
                  phiCondId,
                  nir.Op
                    .Comp(nir.Comp.Ine, nir.Type.Int, encVal, nir.Val.Int(0)),
                  nir.Next.None
                )(p, s),
                nir.Inst.If(
                  nir.Val.Local(phiCondId, nir.Type.Bool),
                  nir.Next(phiBranchL),
                  nir.Next(phiOtherL)
                )(p),
                nir.Inst.Label(phiBranchL, Seq.empty)(p),
                nir.Inst.Jump(nir.Next.Label(phiMergeL, Seq(encVal)))(p),
                nir.Inst.Label(phiOtherL, Seq.empty)(p),
                nir.Inst
                  .Jump(nir.Next.Label(phiMergeL, Seq(nir.Val.Int(7))))(p),
                nir.Inst.Label(phiMergeL, Seq(phiMergedVal))(p),
                nir.Inst.Let(
                  id,
                  nir.Op.Store(
                    nir.Type.Int,
                    slotPtr,
                    phiMergedVal,
                    ord,
                    nir.MemoryAccess.Field
                  ),
                  unw
                )(p, s)
              )
            case other => Seq(other)
          }
          assertEquals(
            "Must inject mixed compressed phi at exactly one store in storeDowncastImmortalAfterSafepoint",
            1,
            injectedPhiCount
          )
          expectRuleFailure(
            "V6",
            "Compressed phi merging immortal ref with untracked non-zero Int without card mark must fail V6"
          ) {
            HelixBarrierVerifier.verify(
              immDowncastLow,
              immDowncastOrig.insts,
              mixedPhiMutant
            )
          }

          // 10. Regression (compressed): bitmasking an immortal encoded ref via
          //     `Bin.And(..., 0x7fffffff)` (non-null-mask) can clear the static tag
          //     bit into a movable Young-heap ref and MUST fail V6 without a card mark.
          val maskedId = nir.Local(990201L)
          var injectedAndCount = 0
          val maskedAndMutant = immDowncastLow.insts.flatMap {
            case let @ nir.Inst.Let(
                  id,
                  nir.Op.Store(
                    nir.Type.Int,
                    slotPtr,
                    encVal,
                    ord,
                    nir.MemoryAccess.Field,
                    _
                  ),
                  unw
                ) =>
              injectedAndCount += 1
              val p = let.pos
              val s = let.scopeId
              Seq(
                nir.Inst.Let(
                  maskedId,
                  nir.Op.Bin(
                    nir.Bin.And,
                    nir.Type.Int,
                    encVal,
                    nir.Val.Int(0x7fffffff)
                  ),
                  nir.Next.None
                )(p, s),
                nir.Inst.Let(
                  id,
                  nir.Op.Store(
                    nir.Type.Int,
                    slotPtr,
                    nir.Val.Local(maskedId, nir.Type.Int),
                    ord,
                    nir.MemoryAccess.Field
                  ),
                  unw
                )(p, s)
              )
            case other => Seq(other)
          }
          assertEquals(
            "Must inject non-null-mask Bin.And at exactly one store in storeDowncastImmortalAfterSafepoint",
            1,
            injectedAndCount
          )
          expectRuleFailure(
            "V6",
            "Bin.And masking an immortal compressed ref with 0x7fffffff without card mark must fail V6"
          ) {
            HelixBarrierVerifier.verify(
              immDowncastLow,
              immDowncastOrig.insts,
              maskedAndMutant
            )
          }
        }

        // 11. Regression: an `origCfg` unwind handler block eliminated as
        //     unreachable by `Lower` + `eliminateDeadCode` (e.g. non-nullable
        //     `Fieldload`/`Unbox` unwind whose handler escapes a `BoxedPtr`)
        //     must NOT trigger a false-positive V5 count mismatch, while an
        //     extra escape in a surviving `loweredCfg` block MUST still fail V5.
        val escStoreInstOpt = escOrig.insts.collectFirst {
          case inst @ nir.Inst.Let(
                _,
                nir.Op.Fieldstore(_, _, _, v),
                _
              ) if (v.ty match {
                case nir.Type.Ref(nm, _, _) => nm == nir.Rt.BoxedPtr.name
                case _                      => false
              }) =>
            inst
        }
        assertTrue(
          "Must locate BoxedPtr Fieldstore in escapeBoxedPtr origInsts",
          escStoreInstOpt.isDefined
        )
        val escStoreInst = escStoreInstOpt.get
        val deadHandlerL = nir.Local(990301L)
        val deadExcParam = nir.Val.Local(nir.Local(990302L), nir.Rt.Throwable)
        val deadStoreId = nir.Local(990303L)
        val p0 = escStoreInst.pos
        val s0 = escStoreInst.scopeId
        var attachedDeadUnwind = false
        val origWithDeadUnwindBlock = escOrig.insts.map {
          case let @ nir.Inst.Let(id, op, nir.Next.None)
              if !attachedDeadUnwind && (let eq escStoreInst) =>
            attachedDeadUnwind = true
            nir.Inst.Let(
              id,
              op,
              nir.Next.Unwind(
                deadExcParam,
                nir.Next.Label(deadHandlerL, Seq(deadExcParam))
              )
            )(let.pos, let.scopeId)
          case other => other
        } ++ Seq(
          nir.Inst.Label(deadHandlerL, Seq(deadExcParam))(p0),
          nir.Inst.Let(deadStoreId, escStoreInst.op, nir.Next.None)(p0, s0),
          nir.Inst.Ret(nir.Val.Unit)(p0)
        )
        assertTrue(
          "Must attach dead unwind edge to escapeBoxedPtr origInsts",
          attachedDeadUnwind
        )
        assertTrue(
          "Dead unwind handler label must not exist in lowered escapeBoxedPtr IR",
          escLow.insts.forall {
            case nir.Inst.Label(id, _) => id != deadHandlerL
            case _                     => true
          }
        )
        HelixBarrierVerifier.verify(
          escLow,
          origWithDeadUnwindBlock,
          escLow.insts
        )
        // End-to-end verification of real lowered `try { !p } catch { s.p = p }`
        // where `p = b.at(i)` is non-nullable `!Ptr`.
        val deadUnwOrig = findDefn(origGenerated, "deadUnwindBoxedPtrEscape")
        val deadUnwLow = findDefn(loweredDefns, "deadUnwindBoxedPtrEscape")
        HelixBarrierVerifier.verify(
          deadUnwLow,
          deadUnwOrig.insts,
          deadUnwLow.insts
        )
        val origWithLiveExtraEscape = escOrig.insts.flatMap {
          case let if let eq escStoreInst =>
            Seq(
              let,
              nir.Inst.Let(deadStoreId, escStoreInst.op, nir.Next.None)(p0, s0)
            )
          case other => Seq(other)
        }
        expectRuleFailure(
          "V5",
          "Unregistered extra BoxedPtr escape in a surviving loweredCfg block must still fail V5"
        ) {
          HelixBarrierVerifier.verify(
            escLow,
            origWithLiveExtraEscape,
            escLow.insts
          )
        }
      }
    }
  }

  @Test def helixRttiEmitsInlineRefMapFlagsWithGuards(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |sealed trait TagTrait
           |final class PureVal(var a: Int, var b: Long) extends TagTrait
           |final class PairRefs(var first: AnyRef, var second: AnyRef)
           |final class FiveRefs(
           |    var r0: AnyRef,
           |    var r1: AnyRef,
           |    var r2: AnyRef,
           |    var r3: AnyRef,
           |    var r4: AnyRef
           |)
           |final class SixRefs(
           |    var r0: AnyRef,
           |    var r1: AnyRef,
           |    var r2: AnyRef,
           |    var r3: AnyRef,
           |    var r4: AnyRef,
           |    var r5: AnyRef
           |)
           |final class MixedGap(var a: AnyRef, var pad: Long, var b: AnyRef)
           |object Main {
           |  var sink: AnyRef = null
           |  @noinline def boxPtr(p: Ptr[Byte]): Any = p
           |  @noinline def escape(x: AnyRef): Unit = { sink = x }
           |  @noinline def useAll(
           |      pv: PureVal,
           |      pr: PairRefs,
           |      f5: FiveRefs,
           |      f6: SixRefs,
           |      mg: MixedGap
           |  ): Int = {
           |    escape(pv); escape(pr); escape(f5); escape(f6); escape(mg)
           |    val h1 = pv.a + pv.b.toInt + pr.first.hashCode() + pr.second.hashCode()
           |    val h2 = f5.r0.hashCode() + f5.r1.hashCode() + f5.r2.hashCode() +
           |      f5.r3.hashCode() + f5.r4.hashCode()
           |    val h3 = f6.r0.hashCode() + f6.r1.hashCode() + f6.r2.hashCode() +
           |      f6.r3.hashCode() + f6.r4.hashCode() + f6.r5.hashCode()
           |    val h4 = mg.a.hashCode() + mg.pad.toInt + mg.b.hashCode()
           |    h1 ^ h2 ^ h3 ^ h4
           |  }
           |  def main(args: Array[String]): Unit = {
           |    val pv = new PureVal(1, 2L)
           |    val t: TagTrait = pv
           |    val pr = new PairRefs(t, "hello")
           |    val f5 = new FiveRefs(pr, pv, pr, pv, pr)
           |    val f6 = new SixRefs(f5, pr, pv, pr, pv, f5)
           |    val mg = new MixedGap(f6, 42L, pr)
           |    val oa = new Array[AnyRef](2)
           |    oa(0) = mg
           |    val ia = new Array[Int](2)
           |    ia(0) = useAll(pv, pr, f5, f6, mg)
           |    val bp = boxPtr(stackalloc[Byte](4))
           |    escape(oa); escape(ia); escape(bp.asInstanceOf[AnyRef])
           |    if (bp == null || oa(0) == null || ia(0) == 0) println("empty")
           |  }
           |}
           |""".stripMargin
    )

    for (compressed <- Seq(false, true)) {
      optimize(
        entry = "Main",
        sources = sources,
        setupConfig = _.withGC(build.GC.helix)
          .withMode(build.Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
          .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
      ) {
        case (config, optimized) =>
          implicit val platform: PlatformInfo = PlatformInfo(config)
          val proxies =
            GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
          implicit val meta: Metadata = new Metadata(optimized, config, proxies)
          import RuntimeTypeInformation.Flags

          def classOf(name: String): linker.Class =
            optimized
              .infos(nir.Global.Top(name))
              .asInstanceOf[linker.Class]

          def hasInline(flags: Int): Boolean =
            (flags & (Flags.IsInterface | Flags.IsArray |
              Flags.HasConservativeFields | Flags.HasInlineRefMap)) ==
              Flags.HasInlineRefMap

          def slotMask(flags: Int): Int =
            (flags >>> Flags.InlineRefSlotShift) & 0x1f

          def checkClassKey(cls: linker.Class, flags: Int): Unit =
            assertEquals(
              s"${cls.name.id} (compressed=$compressed) classKey bits 16..31 must be preserved",
              StableHash.classKey(cls),
              flags >>> Flags.ClassKeyShift
            )

          val pureCls = classOf("PureVal")
          val pureFlags = Flags(pureCls)
          assertTrue(
            s"PureVal must carry HasInlineRefMap (compressed=$compressed)",
            hasInline(pureFlags)
          )
          assertEquals(
            s"PureVal slotMask must be 0 (compressed=$compressed)",
            0,
            slotMask(pureFlags)
          )
          checkClassKey(pureCls, pureFlags)

          val pairCls = classOf("PairRefs")
          val pairFlags = Flags(pairCls)
          assertTrue(
            s"PairRefs must carry HasInlineRefMap (compressed=$compressed)",
            hasInline(pairFlags)
          )
          assertEquals(
            s"PairRefs slotMask must be 0b11 (compressed=$compressed)",
            0x3,
            slotMask(pairFlags)
          )
          checkClassKey(pairCls, pairFlags)

          val fiveCls = classOf("FiveRefs")
          val fiveFlags = Flags(fiveCls)
          assertTrue(
            s"FiveRefs must carry HasInlineRefMap (compressed=$compressed)",
            hasInline(fiveFlags)
          )
          assertEquals(
            s"FiveRefs slotMask must be 0x1f (compressed=$compressed)",
            0x1f,
            slotMask(fiveFlags)
          )
          checkClassKey(fiveCls, fiveFlags)

          val sixCls = classOf("SixRefs")
          val sixFlags = Flags(sixCls)
          assertFalse(
            s"SixRefs (>5 slots) must clear HasInlineRefMap (compressed=$compressed)",
            hasInline(sixFlags)
          )
          checkClassKey(sixCls, sixFlags)

          // MixedGap: verify encoded slotMask matches exact (off - headerBytes) / slotBytes.
          val mixedCls = classOf("MixedGap")
          val mixedFlags = Flags(mixedCls)
          val headerBytes =
            MemoryLayout.sizeOf(meta.layouts.ObjectHeader.layout).toInt
          val slotBytes = if (compressed) 4 else platform.sizeOfPtr.toInt
          val expectedMixedSlots =
            meta.layout(mixedCls).strongRefFieldOffsets.map { off =>
              assertEquals(0, (off - headerBytes) % slotBytes)
              (off - headerBytes) / slotBytes
            }
          if (expectedMixedSlots.forall(_ < Flags.InlineRefSlotCount)) {
            val expectedMask =
              expectedMixedSlots.foldLeft(0)((acc, s) => acc | (1 << s))
            assertTrue(
              s"MixedGap must carry HasInlineRefMap (compressed=$compressed)",
              hasInline(mixedFlags)
            )
            assertEquals(expectedMask, slotMask(mixedFlags))
          } else {
            assertFalse(hasInline(mixedFlags))
          }
          checkClassKey(mixedCls, mixedFlags)

          // java.lang.String: wide-ref class in compressed mode must clear bit 10.
          val strCls = classOf("java.lang.String")
          val strFlags = Flags(strCls)
          if (compressed) {
            assertFalse(
              "java.lang.String must NOT set HasInlineRefMap in compressed-ref mode",
              hasInline(strFlags)
            )
          } else {
            assertTrue(
              "java.lang.String should set HasInlineRefMap in uncompressed mode",
              hasInline(strFlags)
            )
            assertTrue(slotMask(strFlags) != 0)
          }
          checkClassKey(strCls, strFlags)

          // BoxedPtr: conservative raw-pointer class must NEVER set HasInlineRefMap.
          val ptrCls = optimized
            .infos(nir.Rt.BoxedPtr.name)
            .asInstanceOf[linker.Class]
          val ptrFlags = Flags(ptrCls)
          assertTrue((ptrFlags & Flags.HasConservativeFields) != 0)
          assertFalse(hasInline(ptrFlags))
          assertEquals(0, ptrFlags & Flags.HasInlineRefMap)
          checkClassKey(ptrCls, ptrFlags)

          // Arrays and traits must NEVER pass HasInlineRefMap.
          val objArrCls = classOf("scala.scalanative.runtime.ObjectArray")
          assertFalse(hasInline(Flags(objArrCls)))
          val intArrCls = classOf("scala.scalanative.runtime.IntArray")
          assertFalse(hasInline(Flags(intArrCls)))
          val tagTrt = optimized
            .infos(nir.Global.Top("TagTrait"))
            .asInstanceOf[linker.Trait]
          assertFalse(hasInline(Flags(tagTrt)))
      }
    }
  }

  @Test def helixOffHeapRawPtrStoreEmitsPinAndRespectsEscapeAnalysis(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.libc.string
           |import scala.scalanative.runtime.{Intrinsics, fromRawPtr}
           |import scala.scalanative.unsafe._
           |
           |@extern object NativeSink {
           |  def registerEvent(p: Ptr[Ptr[Byte]]): Int = extern
           |}
           |final class Holder(var ref: AnyRef)
           |
           |object Main {
           |  @noinline def storeOffHeapPtr(
           |      dst: Ptr[Ptr[Byte]],
           |      obj: AnyRef
           |  ): Unit = {
           |    !dst = fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(obj))
           |  }
           |
           |  @noinline def storePhiEscapingStackalloc(
           |      cond: Boolean,
           |      obj: AnyRef
           |  ): Int = {
           |    val s1 = stackalloc[Ptr[Byte]]()
           |    val s2 = stackalloc[Ptr[Byte]]()
           |    val raw = fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(obj))
           |    val chosen = if (cond) s1 else s2
           |    !s2 = raw
           |    NativeSink.registerEvent(chosen)
           |  }
           |
           |  @noinline def storeMemcpyEscapingStackalloc(
           |      offHeapDst: Ptr[Byte],
           |      obj: AnyRef
           |  ): Unit = {
           |    val s = stackalloc[Ptr[Byte]]()
           |    !s = fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(obj))
           |    string.memcpy(offHeapDst, s.asInstanceOf[Ptr[Byte]], sizeof[Ptr[Byte]])
           |  }
           |
           |  @noinline def storeNonEscapingStackalloc(obj: AnyRef): Long = {
           |    val s = stackalloc[Ptr[Byte]]()
           |    string.memset(s.asInstanceOf[Ptr[Byte]], 0, sizeof[Ptr[Byte]])
           |    !s = fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(obj))
           |    (!s).toLong & 7L
           |  }
           |
           |  @noinline def storeNormalHeapFields(
           |      h: Holder,
           |      arr: Array[AnyRef],
           |      v: AnyRef
           |  ): Unit = {
           |    h.ref = v
           |    arr(0) = v
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val h = new Holder(null)
           |    val arr = new Array[AnyRef](2)
           |    val off = stackalloc[Ptr[Byte]]()
           |    storeOffHeapPtr(off, h)
           |    val r1 = storePhiEscapingStackalloc(args.length > 0, h)
           |    storeMemcpyEscapingStackalloc(off.asInstanceOf[Ptr[Byte]], h)
           |    val r2 = storeNonEscapingStackalloc(h)
           |    storeNormalHeapFields(h, arr, h)
           |    if (r1 == 0 && r2 == 0L && arr(0) == null) println("ok")
           |  }
           |}
           |""".stripMargin
    )

    for (compressed <- Seq(false, true)) {
      optimize(
        entry = "Main",
        sources = sources,
        setupConfig = _.withGC(build.GC.helix)
          .withMode(build.Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
          .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
      ) {
        case (config, optimized) =>
          import scala.concurrent.Await
          import scala.concurrent.ExecutionContext.Implicits.global
          import scala.concurrent.duration._

          implicit val platform: PlatformInfo = PlatformInfo(config)
          val proxies =
            GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
          implicit val meta: Metadata = new Metadata(optimized, config, proxies)
          val origGenerated = Generate(
            build.ScalaNative.encodedMainClass(config),
            optimized.defns ++ proxies
          )
          implicit val logger: build.Logger = config.logger
          val loweredDefns =
            Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

          def pinRawCalls(methodName: String): Int = {
            val defn = loweredDefns
              .collectFirst {
                case d: nir.Defn.Define
                    if d.name.top == nir.Global.Top("Main$") &&
                      (d.name
                        .asInstanceOf[nir.Global.Member]
                        .sig
                        .unmangled match {
                        case nir.Sig.Method(id, _, _) => id == methodName
                        case _                        => false
                      }) =>
                  d
              }
              .getOrElse(sys.error(s"missing lowered method $methodName"))
            defn.insts.count {
              case nir.Inst.Let(
                    _,
                    nir.Op.Call(_, nir.Val.Global(g, _), _),
                    _
                  ) =>
                g.mangle.contains("scalanative_GC_helix_pin_raw_ptr")
              case _ => false
            }
          }

          assertTrue(
            s"storeOffHeapPtr must emit pin_raw_ptr (compressed=$compressed)",
            pinRawCalls("storeOffHeapPtr") >= 1
          )
          assertTrue(
            s"storePhiEscapingStackalloc must emit pin_raw_ptr for second phi-merged stackalloc (compressed=$compressed)",
            pinRawCalls("storePhiEscapingStackalloc") >= 1
          )
          assertTrue(
            s"storeMemcpyEscapingStackalloc must emit pin_raw_ptr for memcpy-escaped stackalloc (compressed=$compressed)",
            pinRawCalls("storeMemcpyEscapingStackalloc") >= 1
          )
          assertEquals(
            s"storeNonEscapingStackalloc must NOT emit pin_raw_ptr (compressed=$compressed)",
            0,
            pinRawCalls("storeNonEscapingStackalloc")
          )
          assertEquals(
            s"storeNormalHeapFields must NOT emit pin_raw_ptr (compressed=$compressed)",
            0,
            pinRawCalls("storeNormalHeapFields")
          )
      }
    }
  }

  @Test def helixPinsObjectAddressesKeptByForeignFunctions(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.annotation.alwaysinline
           |import scala.scalanative.libc.string
           |import scala.scalanative.runtime.{Intrinsics, fromRawPtr}
           |import scala.scalanative.unsafe._
           |import java.util.concurrent.atomic.{AtomicLong, AtomicReference}
           |
           |@extern object Library {
           |  def set_context(connection: Ptr[Byte], context: Ptr[Byte]): Int = extern
           |  def set_data(connection: Ptr[Byte], data: Long): Int = extern
           |  def set_object(connection: Ptr[Byte], context: Context): Int = extern
           |}
           |final class Context(var value: Int)
           |// The only task: the optimizer puts its body in a method of the library
           |final class Task(x: Context, z: Context, sink: AtomicReference[Any]) extends java.util.TimerTask {
           |  def run(): Unit = {
           |    Main.keep(Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(x)))
           |    sink.set(Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(z)))
           |  }
           |}
           |
           |object Main {
           |  @noinline def keep(address: Long): Unit =
           |    Library.set_data(null, address)
           |
           |  @alwaysinline def toPtr(a: AnyRef): Ptr[Byte] =
           |    fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(a))
           |
           |  @noinline def direct(c: Ptr[Byte], x: Context): Int =
           |    Library.set_context(c, fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(x)))
           |
           |  @noinline def viaHelper(c: Ptr[Byte], x: Context): Int =
           |    Library.set_context(c, toPtr(x))
           |
           |  @noinline def chosen(c: Ptr[Byte], x: Context, y: Context): Int = {
           |    val p = if (x.value > y.value) toPtr(x) else toPtr(y)
           |    Library.set_context(c, p)
           |  }
           |
           |  @noinline def boxed(x: Context): Ptr[Byte] = toPtr(x)
           |
           |  @noinline def tagged(c: Ptr[Byte], x: Context): Int =
           |    Library.set_data(c, toPtr(x).toLong | 1L)
           |
           |  @noinline def viaStack(c: Ptr[Byte], x: Context): Int = {
           |    val slot = stackalloc[Ptr[Byte]](2)
           |    slot(1) = toPtr(x)
           |    Library.set_context(c, slot(1))
           |  }
           |
           |  @noinline def viaStackLoop(c: Ptr[Byte], x: Context, n: Int): Int = {
           |    val slots = stackalloc[Ptr[Byte]](4)
           |    var i = 0
           |    while (i < 4) { slots(i) = c; i += 1 }
           |    slots(n) = toPtr(x)
           |    var p = slots
           |    var sum = 0
           |    while (i > 0) { sum += Library.set_context(c, !p); p += 1; i -= 1 }
           |    sum
           |  }
           |
           |  @noinline def inArray(addresses: Array[Long], x: Context): Unit =
           |    addresses(0) = Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(x))
           |
           |  @noinline def inAtomic(address: AtomicLong, x: Context): Unit =
           |    address.set(Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(x)))
           |
           |  @noinline def swapped(ref: AtomicReference[Context], x: Context, y: Context): Boolean =
           |    ref.compareAndSet(x, y)
           |
           |  @noinline def captured(c: Ptr[Byte], x: Context): () => Int = {
           |    val address = Intrinsics.castObjectToRawPtr(x)
           |    () => Library.set_context(c, fromRawPtr[Byte](address))
           |  }
           |
           |  @noinline def asReference(c: Ptr[Byte], x: Context): Int =
           |    Library.set_object(c, x)
           |
           |  @noinline def shifted(c: Ptr[Byte], x: Context): Int =
           |    Library.set_data(c, Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(x)) >>> 3)
           |
           |  @noinline def element(c: Ptr[Byte], a: Array[Byte]): Int =
           |    Library.set_context(c, a.at(0))
           |
           |  @noinline def copied(c: Ptr[Byte], x: Context): Unit =
           |    string.memcpy(c, fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(x)), sizeof[Long])
           |
           |  @noinline def compared(x: Context, y: Context): Boolean =
           |    Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(x)) <
           |      Intrinsics.castRawPtrToLong(Intrinsics.castObjectToRawPtr(y))
           |
           |  def main(args: Array[String]): Unit = {
           |    val c = stackalloc[Byte](8)
           |    val x = new Context(args.length)
           |    val y = new Context(1)
           |    copied(c, x)
           |    println(direct(c, x) + viaHelper(c, x) + chosen(c, x, y) + element(c, new Array[Byte](3)))
           |    println(s"${compared(x, y)} ${System.identityHashCode(y)} ${boxed(y)}")
           |    println(tagged(c, x) + viaStack(c, x) + captured(c, x)())
           |    val addresses = new Array[Long](1)
           |    inArray(addresses, x)
           |    val address = new AtomicLong()
           |    inAtomic(address, y)
           |    println(viaStackLoop(c, x, args.length) + addresses(0) + address.get())
           |    println(swapped(new AtomicReference(x), x, y))
           |    println(asReference(c, x) + shifted(c, x))
           |    new java.util.Timer(true).schedule(new Task(y, new Context(2), new AtomicReference[Any](null)), 1L)
           |  }
           |}
           |""".stripMargin
    )

    for {
      release <- Seq(true, false)
      compressed <- Seq(false, true)
    } optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(if (release) build.Mode.releaseFast else build.Mode.debug)
        .withMultithreading(true)
        .withOptimize(release)
        .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
    ) {
      case (config, optimized) =>
        import scala.concurrent.Await
        import scala.concurrent.ExecutionContext.Implicits.global
        import scala.concurrent.duration._

        implicit val platform: PlatformInfo = PlatformInfo(config)
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val meta: Metadata = new Metadata(optimized, config, proxies)
        implicit val logger: build.Logger = config.logger
        val defns = Generate(
          build.ScalaNative.encodedMainClass(config),
          optimized.defns ++ proxies
        )
        val lowered = Await.result(llvm.CodeGen.lower(defns), 1.minute)

        def pins(defn: nir.Defn.Define): Int = defn.insts.count {
          case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _) =>
            g.mangle.contains("scalanative_GC_helix_pin_raw_ptr")
          case _ => false
        }
        def pinsIn(method: String): Int =
          lowered
            .collectFirst {
              case d: nir.Defn.Define
                  if d.name.top == nir.Global.Top("Main$") &&
                    (d.name.sig.unmangled match {
                      case nir.Sig.Method(`method`, _, _) => true
                      case _                              => false
                    }) =>
                pins(d)
            }
            .getOrElse(sys.error(s"missing lowered method $method"))

        val setup = s"release=$release, compressed=$compressed"
        val keeping = lowered.collect {
          case d: nir.Defn.Define if d.insts.exists {
                case nir.Inst.Let(
                      _,
                      nir.Op.Call(
                        _,
                        nir.Val.Global(nir.Global.Member(owner, sig), _),
                        _
                      ),
                      _
                    ) if owner == nir.Global.Top("Main$") =>
                  sig.unmangled match {
                    case nir.Sig.Method("keep", _, _) => true
                    case _                            => false
                  }
                case _ => false
              } =>
            d
        }
        // Debug builds look the method up first
        assertEquals(s"$setup: callers of keep", release, keeping.nonEmpty)
        keeping.foreach(d =>
          assertEquals(s"$setup: ${d.name.show}", 2, pins(d))
        )
        // Where the address is taken: debug builds do not inline the helper
        val expected =
          if (release)
            Seq(
              "direct" -> 1,
              "viaHelper" -> 1,
              "chosen" -> 2,
              "boxed" -> 1,
              "tagged" -> 1,
              "viaStack" -> 1,
              "viaStackLoop" -> 1,
              "inArray" -> 1,
              "inAtomic" -> 1,
              "asReference" -> 1,
              "shifted" -> 1,
              "captured" -> 1
            )
          else
            Seq(
              "direct" -> 1,
              "toPtr" -> 1,
              "inArray" -> 1,
              "inAtomic" -> 1,
              "asReference" -> 1,
              "shifted" -> 1,
              "captured" -> 1
            )
        expected.foreach {
          case (method, count) =>
            assertEquals(s"$method, $setup", count, pinsIn(method))
        }
        // Without inlining, the address passed to `memcpy` leaves in a `Ptr`
        val unaffected =
          Seq("element", "compared", "swapped") ++ (if (release) Some("copied")
                                                    else None)
        unaffected.foreach { method =>
          assertEquals(s"$method, $setup", 0, pinsIn(method))
        }
    }
  }

  @Test def helixStartsThreadsInManagedState(): Unit = {
    val setThreadState = "scalanative_GC_set_mutator_thread_state"
    val createThread =
      Set("scalanative_GC_pthread_create", "scalanative_GC_CreateThread")
    lowered(
      entry = "Main",
      sources = Map(
        "Main.scala" ->
          """|object Main {
             |  def main(args: Array[String]): Unit = {
             |    val thread = new Thread(() => println(args.length))
             |    thread.start()
             |    thread.join()
             |  }
             |}
             |""".stripMargin
      ),
      setupConfig = _.withGC(build.GC.helix)
        .withMultithreading(true)
        .withSemanticsConfig(_.withStrictExternCallSemantics(true))
    ) { defns =>
      // The new thread's argument is an object that may move: only the runtime
      // can protect it, and only as long as the caller is Managed.
      val before = defns.collect { case d: nir.Defn.Define => d }.flatMap { d =>
        val calls = d.insts.collect {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), args),
                _
              ) =>
            (n.sig.unmangled, args)
        }
        calls.indices.collect {
          case idx if (calls(idx)._1 match {
                case nir.Sig.Extern(name) => createThread(name)
                case _                    => false
              }) =>
            calls.take(idx).reverse.collectFirst {
              case (nir.Sig.Extern(`setThreadState`), args) => args
            }
        }
      }
      assertTrue("Expected a call that creates a thread", before.nonEmpty)
      val managed = Seq(nir.Val.Int(0))
      before.foreach { state =>
        assertEquals(
          "State while creating a thread",
          managed,
          state.getOrElse(managed)
        )
      }
    }
  }

  @Test def helixSizeSpecializedSmallAllocationsAnd80ByteCutoff(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|final class EmptyLeaf
           |final class TwoRefPair(var a: AnyRef, var b: AnyRef)
           |final class Over80Bytes(
           |    var f0: Long,
           |    var f1: Long,
           |    var f2: Long,
           |    var f3: Long,
           |    var f4: Long,
           |    var f5: Long,
           |    var f6: Long,
           |    var f7: Long,
           |    var f8: Long,
           |    var f9: Long,
           |    var ref: AnyRef
           |)
           |object Main {
           |  @noinline def makeEmpty(): EmptyLeaf = new EmptyLeaf()
           |  @noinline def makePair(x: AnyRef, y: AnyRef): TwoRefPair =
           |    new TwoRefPair(x, y)
           |  @noinline def makeOver80(x: AnyRef): Over80Bytes =
           |    new Over80Bytes(1L, 2L, 3L, 4L, 5L, 6L, 7L, 8L, 9L, 10L, x)
           |  def main(args: Array[String]): Unit = {
           |    val e = makeEmpty()
           |    val p = makePair(e, args)
           |    val o = makeOver80(p)
           |    val ia = makeConstInt4(args.length)
           |    val litA = makeConstLit4()
           |    val sa = makeConstStr2(if (args.nonEmpty) args(0) else "a")
           |    val bigA = makeOver80LongArr()
           |    val dynA = makeDynIntArr(args.length)
           |    if (o.ref == null || ia.length < 0 || litA(0) < 0 || sa.length < 0 || bigA.length < 0 || dynA.length < 0)
           |      println("unreachable")
           |  }
           |  @noinline def makeConstInt4(x: Int): Array[Int] = {
           |    val a = new Array[Int](4)
           |    a(0) = x
           |    a(3) = x + 1
           |    a
           |  }
           |  @noinline def makeConstLit4(): Array[Int] =
           |    Array(10, 0, 30, 40)
           |  @noinline def makeConstStr2(s: String): Array[String] = {
           |    val a = new Array[String](2)
           |    a(0) = s
           |    a
           |  }
           |  @noinline def makeOver80LongArr(): Array[Long] =
           |    new Array[Long](9)
           |  @noinline def makeDynIntArr(n: Int): Array[Int] =
           |    new Array[Int](n)
           |}
           |""".stripMargin
    )

    for (compressed <- Seq(false, true)) {
      optimize(
        entry = "Main",
        sources = sources,
        setupConfig = _.withGC(build.GC.helix)
          .withMode(build.Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
          .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
      ) {
        case (config, optimized) =>
          import scala.concurrent.Await
          import scala.concurrent.ExecutionContext.Implicits.global
          import scala.concurrent.duration._

          implicit val platform: PlatformInfo = PlatformInfo(config)
          val proxies =
            GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
          implicit val meta: Metadata = new Metadata(optimized, config, proxies)
          val origGenerated = Generate(
            build.ScalaNative.encodedMainClass(config),
            optimized.defns ++ proxies
          )
          implicit val logger: build.Logger = config.logger
          val loweredDefns =
            Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

          def externCalls(methodName: String): Seq[(String, Int)] = {
            val defn = loweredDefns
              .collectFirst {
                case d: nir.Defn.Define
                    if d.name.top == nir.Global.Top("Main$") &&
                      (d.name
                        .asInstanceOf[nir.Global.Member]
                        .sig
                        .unmangled match {
                        case nir.Sig.Method(id, _, _) => id == methodName
                        case _                        => false
                      }) =>
                  d
              }
              .getOrElse(sys.error(s"missing lowered method $methodName"))
            defn.insts.collect {
              case nir.Inst.Let(
                    _,
                    nir.Op
                      .Call(_, nir.Val.Global(g: nir.Global.Member, _), args),
                    _
                  ) if g.sig.isExtern =>
                g.sig.unmangled match {
                  case nir.Sig.Extern(nm) => (nm, args.size)
                  case _                  => ("", 0)
                }
            }
          }

          val emptyCalls = externCalls("makeEmpty")
          assertTrue(
            s"EmptyLeaf (<= 16B) must use 1-arg scalanative_GC_helix_alloc_small_{8,16} (compressed=$compressed): $emptyCalls",
            emptyCalls.exists {
              case (nm, arity) =>
                (nm == "scalanative_GC_helix_alloc_small_8" ||
                  nm == "scalanative_GC_helix_alloc_small_16") && arity == 1
            }
          )

          val expectedPairSizes =
            if (compressed)
              Set(
                "scalanative_GC_helix_alloc_small_16",
                "scalanative_GC_helix_alloc_small_24"
              )
            else
              Set(
                "scalanative_GC_helix_alloc_small_24",
                "scalanative_GC_helix_alloc_small_32"
              )
          val pairCalls = externCalls("makePair")
          assertTrue(
            s"TwoRefPair must use 1-arg size-specialized allocator in $expectedPairSizes (compressed=$compressed): $pairCalls",
            pairCalls.exists {
              case (nm, arity) => expectedPairSizes.contains(nm) && arity == 1
            }
          )
          assertFalse(
            s"Fresh TwoRefPair init stores must still elide SATB/card barriers (compressed=$compressed): $pairCalls",
            pairCalls.exists(_._1.contains("satb")) ||
              pairCalls.exists(_._1.contains("card"))
          )

          val over80Calls = externCalls("makeOver80")
          assertTrue(
            s"Over80Bytes (> 80B) must stay on 2-arg scalanative_GC_alloc_small (compressed=$compressed): $over80Calls",
            over80Calls.contains(("scalanative_GC_alloc_small", 2))
          )

          def methodDefn(methodName: String): nir.Defn.Define =
            loweredDefns
              .collectFirst {
                case d: nir.Defn.Define
                    if d.name.top == nir.Global.Top("Main$") &&
                      (d.name
                        .asInstanceOf[nir.Global.Member]
                        .sig
                        .unmangled match {
                        case nir.Sig.Method(id, _, _) => id == methodName
                        case _                        => false
                      }) =>
                  d
              }
              .getOrElse(sys.error(s"missing lowered method $methodName"))

          val int4Calls = externCalls("makeConstInt4")
          assertTrue(
            s"new Array[Int](4) (<= 80B) must use 4-arg scalanative_GC_helix_alloc_small_array (compressed=$compressed): $int4Calls",
            int4Calls.contains(("scalanative_GC_helix_alloc_small_array", 4))
          )
          val int4Defn = methodDefn("makeConstInt4")
          assertFalse(
            s"Statically in-bounds stores on fresh new Array[Int](4) must elide throwOutOfBounds & ArrayLength loads (compressed=$compressed)",
            int4Defn.insts.exists {
              case nir.Inst.Let(
                    _,
                    nir.Op.Load(_, _, _, nir.MemoryAccess.ArrayLength, _),
                    _
                  ) =>
                true
              case nir.Inst.Let(
                    _,
                    nir.Op.Call(_, nir.Val.Global(g, _), _),
                    _
                  ) =>
                g == Lower.throwOutOfBounds
              case _ => false
            }
          )

          val lit4Calls = externCalls("makeConstLit4")
          assertTrue(
            s"Array(10, 0, 30, 40) literal (<= 80B) must use 4-arg scalanative_GC_helix_alloc_small_array without IntArray.snapshot: $lit4Calls",
            lit4Calls.contains(("scalanative_GC_helix_alloc_small_array", 4))
          )
          val lit4Stores = methodDefn("makeConstLit4").insts.count {
            case nir.Inst.Let(
                  _,
                  nir.Op.Store(
                    nir.Type.Int,
                    _,
                    _,
                    _,
                    nir.MemoryAccess.ArrayElement,
                    _
                  ),
                  _
                ) =>
              true
            case _ => false
          }
          assertEquals(
            s"Array(10, 0, 30, 40) must emit 3 direct Int stores (eliding zero element 0): stores=$lit4Stores",
            3,
            lit4Stores
          )

          val str2Calls = externCalls("makeConstStr2")
          assertTrue(
            s"new Array[String](2) (<= 80B) must use 4-arg scalanative_GC_helix_alloc_small_array (compressed=$compressed): $str2Calls",
            str2Calls.contains(("scalanative_GC_helix_alloc_small_array", 4))
          )
          assertFalse(
            s"Fresh new Array[String](2) init store must elide SATB/card barriers (compressed=$compressed): $str2Calls",
            str2Calls.exists(_._1.contains("satb")) ||
              str2Calls.exists(_._1.contains("card"))
          )

          val bigArrCalls = externCalls("makeOver80LongArr")
          assertFalse(
            s"new Array[Long](9) (> 80B) must NOT use scalanative_GC_helix_alloc_small_array (compressed=$compressed): $bigArrCalls",
            bigArrCalls.exists(_._1 == "scalanative_GC_helix_alloc_small_array")
          )

          val dynArrCalls = externCalls("makeDynIntArr")
          assertFalse(
            s"Dynamic-length new Array[Int](n) must NOT use scalanative_GC_helix_alloc_small_array (compressed=$compressed): $dynArrCalls",
            dynArrCalls.exists(_._1 == "scalanative_GC_helix_alloc_small_array")
          )
      }
    }
  }

  @Test def helixNirAtomicOpsBarriersAndVerifier(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.concurrent.atomic._
           |import scala.scalanative.runtime.Intrinsics
           |import scala.scalanative.unsafe._
           |
           |final class AtomicCell(var ref: AnyRef, var raw: Ptr[Byte])
           |
           |object Main {
           |  @noinline def atomicLoadConst(c: AtomicCell): AnyRef =
           |    c.ref.atomic.load(MemoryOrder.Acquire)
           |
           |  @noinline def atomicLoadDyn(c: AtomicCell, ord: MemoryOrder): AnyRef =
           |    c.ref.atomic.load(ord)
           |
           |  @noinline def atomicStoreConst(c: AtomicCell, v: AnyRef): Unit =
           |    c.ref.atomic.store(v, MemoryOrder.Release)
           |
           |  @noinline def atomicStoreDyn(c: AtomicCell, v: AnyRef, ord: MemoryOrder): Unit =
           |    c.ref.atomic.store(v, ord)
           |
           |  @noinline def atomicExchangeRef(c: AtomicCell, v: AnyRef): AnyRef =
           |    c.ref.atomic.exchange(v, MemoryOrder.AcqRel)
           |
           |  @noinline def spinCasLoop(c: AtomicCell, v: AnyRef, iters: Int): AnyRef = {
           |    var i = 0
           |    var cur = c.ref.atomic.load(MemoryOrder.Acquire)
           |    while (i < iters) {
           |      cur = c.ref.atomic.compareAndExchange(cur, v)
           |      i += 1
           |    }
           |    cur
           |  }
           |
           |  @noinline def atomicPtrOps(p: Ptr[Ptr[Byte]], v: Ptr[Byte]): Ptr[Byte] = {
           |    val prev = (!p).atomic.load(MemoryOrder.Acquire)
           |    (!p).atomic.store(v, MemoryOrder.Release)
           |    val ex = (!p).atomic.exchange(prev, MemoryOrder.AcqRel)
           |    (!p).atomic.compareAndExchange(ex, v)
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val c = new AtomicCell(args, null)
           |    val ord = if (args.length > 0) MemoryOrder.Acquire else MemoryOrder.SeqCst
           |    val sord = if (args.length > 0) MemoryOrder.Release else MemoryOrder.SeqCst
           |    println(atomicLoadConst(c))
           |    println(atomicLoadDyn(c, ord))
           |    atomicStoreConst(c, c)
           |    atomicStoreDyn(c, c, sord)
           |    println(atomicExchangeRef(c, c))
           |    println(spinCasLoop(c, c, args.length + 1))
           |    val slot = stackalloc[Ptr[Byte]]()
           |    !slot = null
           |    println(atomicPtrOps(slot, null))
           |  }
           |}""".stripMargin
    )

    def findDefn(defns: Seq[nir.Defn], methodName: String): nir.Defn.Define =
      defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name.top == nir.Global.Top("Main$") &&
                (d.name.asInstanceOf[nir.Global.Member].sig.unmangled match {
                  case nir.Sig.Method(id, _, _) => id == methodName
                  case _                        => false
                }) =>
            d
        }
        .getOrElse(sys.error(s"missing method $methodName"))

    def hasExternCall(insts: Seq[nir.Inst], sym: String): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }

    def expectRuleFailure(rule: String, desc: String)(body: => Unit): Unit = {
      try {
        body
        fail(s"$desc: expected HelixBarrierVerificationException($rule)")
      } catch {
        case ex: HelixBarrierVerificationException =>
          assertEquals(desc, rule, ex.rule)
      }
    }

    Seq(false, true).foreach { compressed =>
      optimize(
        entry = "Main",
        sources = sources,
        setupConfig = _.withGC(build.GC.helix)
          .withMode(build.Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
          .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
      ) {
        case (config, optimized) =>
          import scala.concurrent.Await
          import scala.concurrent.ExecutionContext.Implicits.global
          import scala.concurrent.duration._

          implicit val platform: PlatformInfo = PlatformInfo(config)
          val proxies =
            GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
          implicit val meta: Metadata = new Metadata(optimized, config, proxies)
          val origGenerated = Generate(
            build.ScalaNative.encodedMainClass(config),
            optimized.defns ++ proxies
          )
          implicit val logger: build.Logger = config.logger
          val loweredDefns =
            Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

          val spinLow = findDefn(loweredDefns, "spinCasLoop")
          val expectedCasSym =
            if (compressed) "scalanative_GC_helix_atomic_cas_ref"
            else "scalanative_GC_helix_atomic_cas_intptr"
          assertTrue(
            s"spinCasLoop must call $expectedCasSym (compressed=$compressed)",
            hasExternCall(spinLow.insts, expectedCasSym)
          )
          assertTrue(
            s"spinCasLoop must emit guarded inline Op.CmpXchg fast path (compressed=$compressed)",
            spinLow.insts.exists {
              case nir.Inst.Let(_, op: nir.Op.CmpXchg, _) =>
                if (compressed) op.ty == nir.Type.Int
                else
                  op.ty.isInstanceOf[nir.Type.RefKind] || op.ty == nir.Type.Ptr
              case _ => false
            }
          )
          val entryInsts =
            spinLow.insts.drop(1).takeWhile(!_.isInstanceOf[nir.Inst.Label])
          val entryPtrAllocs = entryInsts.collect {
            case nir.Inst.Let(
                  id,
                  nir.Op.Stackalloc(nir.Type.Ptr, nir.Val.Int(1)),
                  _
                ) =>
              id
          }
          val totalPtrAllocs = spinLow.insts.count {
            case nir.Inst.Let(
                  _,
                  nir.Op.Stackalloc(nir.Type.Ptr, nir.Val.Int(1)),
                  _
                ) =>
              true
            case _ => false
          }
          assertEquals(
            s"spinCasLoop must hoist exactly 1 entry-block Ptr Stackalloc (compressed=$compressed)",
            1,
            entryPtrAllocs.size
          )
          assertEquals(
            s"spinCasLoop must not emit dynamic Ptr Stackalloc inside loop blocks (compressed=$compressed)",
            1,
            totalPtrAllocs
          )
          val hoistedId = entryPtrAllocs.head
          assertTrue(
            s"spinCasLoop must clear hoisted expected slot to null after CAS (compressed=$compressed)",
            spinLow.insts.exists {
              case nir.Inst.Let(
                    _,
                    nir.Op.Store(
                      nir.Type.Ptr,
                      nir.Val.Local(id, _),
                      nir.Val.Null,
                      _,
                      _,
                      _
                    ),
                    _
                  ) =>
                id == hoistedId
              case _ => false
            }
          )

          val dynLoadLow = findDefn(loweredDefns, "atomicLoadDyn")
          val dynStoreLow = findDefn(loweredDefns, "atomicStoreDyn")
          if (compressed) {
            assertTrue(
              "Dynamic-order compressed AtomicLoad must call scalanative_GC_helix_atomic_load_ref",
              hasExternCall(
                dynLoadLow.insts,
                "scalanative_GC_helix_atomic_load_ref"
              )
            )
            assertTrue(
              "Dynamic-order compressed AtomicStore must call scalanative_GC_helix_atomic_store_ref",
              hasExternCall(
                dynStoreLow.insts,
                "scalanative_GC_helix_atomic_store_ref"
              )
            )
          } else {
            // Wide mode negative Gate-A checks on real lowered NIR atomic ops
            val spinOrig = findDefn(origGenerated, "spinCasLoop")
            expectRuleFailure(
              "V1",
              "Surviving RefKind Op.CmpXchg must fail V1"
            ) {
              HelixBarrierVerifier.verify(
                spinLow,
                spinOrig.insts,
                spinOrig.insts
              )
            }

            val loadOrig = findDefn(origGenerated, "atomicLoadConst")
            val loadLow = findDefn(loweredDefns, "atomicLoadConst")
            val strippedLoad = loadLow.insts.map {
              case let @ nir.Inst.Let(
                    id,
                    nir.Op.Call(
                      _,
                      nir.Val.Global(n: nir.Global.Member, _),
                      args
                    ),
                    unw
                  )
                  if n.sig.unmangled == nir.Sig.Extern(
                    "scalanative_GC_helix_load_barrier"
                  ) =>
                nir.Inst.Let(id, nir.Op.Copy(args.head), unw)(
                  let.pos,
                  let.scopeId
                )
              case other => other
            }
            expectRuleFailure(
              "V2",
              "Stripped LVB on Op.AtomicLoad(RefKind) must fail V2"
            ) {
              HelixBarrierVerifier.verify(loadLow, loadOrig.insts, strippedLoad)
            }

            val exOrig = findDefn(origGenerated, "atomicExchangeRef")
            val exLow = findDefn(loweredDefns, "atomicExchangeRef")
            val strippedExLvb = exLow.insts.map {
              case let @ nir.Inst.Let(
                    id,
                    nir.Op.Call(
                      _,
                      nir.Val.Global(n: nir.Global.Member, _),
                      args
                    ),
                    unw
                  )
                  if n.sig.unmangled == nir.Sig.Extern(
                    "scalanative_GC_helix_load_barrier"
                  ) =>
                nir.Inst.Let(id, nir.Op.Copy(args.head), unw)(
                  let.pos,
                  let.scopeId
                )
              case other => other
            }
            expectRuleFailure(
              "V2",
              "Stripped LVB on Op.AtomicUpdate(Exchange, RefKind) must fail V2"
            ) {
              HelixBarrierVerifier.verify(exLow, exOrig.insts, strippedExLvb)
            }

            val storeOrig = findDefn(origGenerated, "atomicStoreConst")
            val storeLow = findDefn(loweredDefns, "atomicStoreConst")
            val strippedSatb = storeLow.insts.filterNot {
              case nir.Inst.Let(
                    _,
                    nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
                    _
                  ) =>
                n.sig.unmangled == nir.Sig.Extern(
                  "scalanative_GC_helix_satb_barrier"
                )
              case _ => false
            }
            expectRuleFailure(
              "V3",
              "Stripped SATB on Op.AtomicStore(RefKind) must fail V3"
            ) {
              HelixBarrierVerifier.verify(
                storeLow,
                storeOrig.insts,
                strippedSatb
              )
            }

            val strippedCard = storeLow.insts.filterNot {
              case nir.Inst.Let(
                    _,
                    nir.Op.Store(
                      nir.Type.Byte,
                      _,
                      nir.Val.Byte(1),
                      Some(nir.MemoryOrder.Monotonic),
                      _,
                      _
                    ),
                    _
                  ) =>
                true
              case _ => false
            }
            expectRuleFailure(
              "V4",
              "Stripped card mark on Op.AtomicStore(RefKind) must fail V4"
            ) {
              HelixBarrierVerifier.verify(
                storeLow,
                storeOrig.insts,
                strippedCard
              )
            }
          }
      }
    }
  }

  @Test def helixLoopVersioningSimdAndHiddenCacheLineState(): Unit = {
    import scala.concurrent.Await
    import scala.concurrent.duration._
    import scala.scalanative.build.BuildThreads.Implicits.global

    val sources = Map(
      "Main.scala" ->
        """|final class Item(val v: Int, val tag: Int, var next: Item)
           |
           |object Main {
           |  @noinline def countNonNull(arr: Array[Item]): Int = {
           |    var i = 0
           |    var c = 0
           |    val len = arr.length
           |    while (i < len) {
           |      if (arr(i) != null) c += 1
           |      i += 1
           |    }
           |    c
           |  }
           |
           |  @noinline def countEqTarget(arr: Array[Item], target: Item): Int = {
           |    var i = 0
           |    var c = 0
           |    val len = arr.length
           |    while (i < len) {
           |      if (arr(i) eq target) c += 1
           |      i += 1
           |    }
           |    c
           |  }
           |
           |  @noinline def sumFields(arr: Array[Item]): Long = {
           |    var i = 0
           |    var s = 0L
           |    val len = arr.length
           |    while (i < len) {
           |      val it = arr(i)
           |      if (it != null) s += (it.v + it.tag).toLong
           |      i += 1
           |    }
           |    s
           |  }
           |
           |  @noinline def chaseList(head: Item): Long = {
           |    var cur = head
           |    var s = 0L
           |    while (cur != null) {
           |      s += cur.v.toLong
           |      cur = cur.next
           |    }
           |    s
           |  }
           |
           |  @noinline def indexOfTarget(arr: Array[Item], target: Item): Int = {
           |    var i = 0
           |    val len = arr.length
           |    while (i < len) {
           |      if (arr(i) eq target) return i
           |      i += 1
           |    }
           |    -1
           |  }
           |
           |  @noinline def sameItems(a: Array[Item], b: Array[Item], n: Int): Boolean = {
           |    var i = 0
           |    while (i < n) {
           |      if (a(i) ne b(i)) return false
           |      i += 1
           |    }
           |    true
           |  }
           |
           |  @noinline def findListTag(head: Item, key: Int): Int = {
           |    var cur = head
           |    while (cur != null) {
           |      if (cur.v == key) return cur.tag
           |      cur = cur.next
           |    }
           |    -1
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val a = new Array[Item](16)
           |    val b = new Array[Item](16)
           |    val t = new Item(1, 2, null)
           |    a(0) = t
           |    b(0) = t
           |    val sFlag = if (sameItems(a, b, 16)) 1 else 0
           |    println(countNonNull(a) + countEqTarget(a, t) + sumFields(a) + chaseList(t) + indexOfTarget(a, t) + sFlag + findListTag(t, 1))
           |  }
           |}
           |""".stripMargin
    )

    def findDefn(defns: Seq[nir.Defn], methodName: String): nir.Defn.Define =
      defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name.top == nir.Global.Top("Main$") &&
                (d.name.asInstanceOf[nir.Global.Member].sig.unmangled match {
                  case nir.Sig.Method(id, _, _) => id == methodName
                  case _                        => false
                }) =>
            d
        }
        .getOrElse(sys.error(s"missing method $methodName"))

    def hasExternCall(insts: Seq[nir.Inst], sym: String): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }

    Seq((true, true), (false, true), (true, false)).foreach {
      case (multithreading, compressed) =>
        optimize(
          entry = "Main",
          sources = sources,
          setupConfig = _.withGC(build.GC.helix)
            .withMode(build.Mode.releaseFast)
            .withMultithreading(multithreading)
            .withOptimize(true)
            .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
        ) {
          case (config, optimized) =>
            implicit val platform: PlatformInfo = PlatformInfo(config)
            val proxies =
              GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
            implicit val meta: Metadata =
              new Metadata(optimized, config, proxies)

            val origGenerated = Generate(
              build.ScalaNative.encodedMainClass(config),
              optimized.defns ++ proxies
            )
            implicit val logger: build.Logger = config.logger
            val loweredDefns =
              Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

            val nnLow = findDefn(loweredDefns, "countNonNull")
            assertTrue(
              s"countNonNull must emit non-atomic vectorizable array element load (mt=$multithreading, compressed=$compressed)",
              nnLow.insts.exists {
                case nir.Inst.Let(
                      _,
                      nir.Op.Load(_, _, None, nir.MemoryAccess.ArrayElement, _),
                      _
                    ) =>
                  true
                case _ => false
              }
            )
            if (multithreading) {
              assertTrue(
                "Multithreaded countNonNull must strip-mine loop by CountedStripElements (1024L)",
                nnLow.insts.exists {
                  case nir.Inst.Let(
                        _,
                        nir.Op.Comp(
                          nir.Comp.Sgt,
                          nir.Type.Long,
                          _,
                          nir.Val.Long(1024L)
                        ),
                        _
                      ) =>
                    true
                  case _ => false
                }
              )
            }

            val eqLow = findDefn(loweredDefns, "countEqTarget")
            assertTrue(
              s"countEqTarget must emit non-atomic vectorizable array element load in fast path (mt=$multithreading, compressed=$compressed)",
              eqLow.insts.exists {
                case nir.Inst.Let(
                      _,
                      nir.Op.Load(_, _, None, nir.MemoryAccess.ArrayElement, _),
                      _
                    ) =>
                  true
                case _ => false
              }
            )
            if (compressed) {
              assertTrue(
                "Compressed countEqTarget must pin target reference before pre-encoding outside inner fast loop",
                hasExternCall(eqLow.insts, "scalanative_GC_helix_pin_ref_reg")
              )
            } else {
              assertFalse(
                "Uncompressed countEqTarget must not emit compressed pre-encode pin",
                hasExternCall(eqLow.insts, "scalanative_GC_helix_pin_ref_reg")
              )
            }
            assertTrue(
              s"countEqTarget must retain cold LVB slow loop when evacActive != 0 (compressed=$compressed)",
              hasExternCall(eqLow.insts, "scalanative_GC_helix_load_barrier") ||
                hasExternCall(
                  eqLow.insts,
                  "scalanative_GC_helix_load_barrier_fast"
                )
            )

            val chaseLow = findDefn(loweredDefns, "chaseList")
            if (multithreading) {
              assertTrue(
                "Multithreaded chaseList must strip-mine uncounted pointer chase by UncountedStripIters (256)",
                chaseLow.insts.exists {
                  case nir.Inst.Jump(nir.Next.Label(_, args)) =>
                    args.contains(nir.Val.Int(256))
                  case _ => false
                }
              )
            }

            // Multi-exit early-return search loops (`indexOfTarget`, `sameItems`,
            // `findListTag`): must unlock counted 1024-elem Strip RCE, raw 32-bit
            // compressed comparison (including 2-array `a(i) ne b(i)` without
            // pre-encode pin), and 256-hop uncounted pointer-chase strip-mining.
            val idxLow = findDefn(loweredDefns, "indexOfTarget")
            assertTrue(
              s"indexOfTarget early-return search loop must emit non-atomic vectorizable array load (mt=$multithreading, compressed=$compressed)",
              idxLow.insts.exists {
                case nir.Inst.Let(
                      _,
                      nir.Op.Load(_, _, None, nir.MemoryAccess.ArrayElement, _),
                      _
                    ) =>
                  true
                case _ => false
              }
            )
            if (multithreading) {
              assertTrue(
                "Multithreaded indexOfTarget must strip-mine early-return loop by CountedStripElements (1024L)",
                idxLow.insts.exists {
                  case nir.Inst.Let(
                        _,
                        nir.Op.Comp(
                          nir.Comp.Sgt,
                          nir.Type.Long,
                          _,
                          nir.Val.Long(1024L)
                        ),
                        _
                      ) =>
                    true
                  case _ => false
                }
              )
            }
            if (compressed) {
              assertTrue(
                "Compressed indexOfTarget must pin & pre-encode target outside inner fast search loop",
                hasExternCall(idxLow.insts, "scalanative_GC_helix_pin_ref_reg")
              )
            }

            val sameLow = findDefn(loweredDefns, "sameItems")
            val sameArrayElemLoads = sameLow.insts.collect {
              case nir.Inst.Let(
                    id,
                    nir.Op.Load(ty, _, None, nir.MemoryAccess.ArrayElement, _),
                    _
                  ) =>
                (id, ty)
            }
            assertTrue(
              s"sameItems 2-array early-return search loop must emit >= 2 non-atomic vectorizable array loads (got ${sameArrayElemLoads.size}, mt=$multithreading, compressed=$compressed)",
              sameArrayElemLoads.size >= 2
            )
            if (multithreading) {
              assertTrue(
                "Multithreaded sameItems must strip-mine 2-array early-return loop by CountedStripElements (1024L)",
                sameLow.insts.exists {
                  case nir.Inst.Let(
                        _,
                        nir.Op.Comp(
                          nir.Comp.Sgt,
                          nir.Type.Long,
                          _,
                          nir.Val.Long(1024L)
                        ),
                        _
                      ) =>
                    true
                  case _ => false
                }
              )
            }
            if (compressed) {
              val rawI32Ids = sameArrayElemLoads.collect {
                case (id, nir.Type.Int) => id
              }.toSet
              assertTrue(
                "Compressed sameItems must compare two raw 32-bit i32 array loads directly without decode or pin_ref_reg",
                !hasExternCall(
                  sameLow.insts,
                  "scalanative_GC_helix_pin_ref_reg"
                ) &&
                  sameLow.insts.exists {
                    case nir.Inst.Let(
                          _,
                          nir.Op.Comp(
                            nir.Comp.Ieq | nir.Comp.Ine,
                            nir.Type.Int,
                            nir.Val.Local(lId, _),
                            nir.Val.Local(rId, _)
                          ),
                          _
                        ) =>
                      rawI32Ids.contains(lId) && rawI32Ids.contains(rId)
                    case _ => false
                  }
              )
            }

            val findTagLow = findDefn(loweredDefns, "findListTag")
            if (multithreading) {
              assertTrue(
                "Multithreaded findListTag early-return pointer chase must strip-mine by UncountedStripIters (256)",
                findTagLow.insts.exists {
                  case nir.Inst.Jump(nir.Next.Label(_, args)) =>
                    args.contains(nir.Val.Int(256))
                  case _ => false
                }
              )
            }

            // Negative Gate-A verification: inverting the preheader `evacActive != 0`
            // branch on `sumFields` routes `evacActive != 0` into the barriers-free
            // fast loop and MUST be rejected with V2 by HelixBarrierVerifier.
            val sumOrig = findDefn(origGenerated, "sumFields")
            val sumLow = findDefn(loweredDefns, "sumFields")
            val evacPtrIds = sumLow.insts.collect {
              case nir.Inst.Let(
                    id,
                    nir.Op.Elem(
                      _,
                      nir.Val.Global(HelixBarriers.GCHelixStateName, _),
                      Seq(nir.Val.Int(0), nir.Val.Int(0))
                    ),
                    _
                  ) =>
                id
            }.toSet
            val evacLoadIds = sumLow.insts.collect {
              case nir.Inst.Let(
                    id,
                    nir.Op.Load(
                      nir.Type.Byte,
                      nir.Val.Local(ptrId, _),
                      _,
                      _,
                      _
                    ),
                    _
                  ) if evacPtrIds.contains(ptrId) =>
                id
            }.toSet
            val evacCondIds = sumLow.insts.collect {
              case nir.Inst.Let(
                    id,
                    nir.Op.Comp(
                      nir.Comp.Ine,
                      nir.Type.Byte,
                      nir.Val.Local(lid, _),
                      nir.Val.Byte(0)
                    ),
                    _
                  ) if evacLoadIds.contains(lid) =>
                id
            }.toSet
            var flippedFirst = false
            val mutatedSumInsts = sumLow.insts.map {
              case br @ nir.Inst.If(nir.Val.Local(cid, _), thenp, elsep)
                  if !flippedFirst && evacCondIds.contains(cid) =>
                flippedFirst = true
                nir.Inst.If(nir.Val.Local(cid, nir.Type.Bool), elsep, thenp)(
                  br.pos
                )
              case other => other
            }
            assertTrue(
              "Must locate preheader evacActive branch in sumFields",
              flippedFirst
            )
            try {
              HelixBarrierVerifier.verify(
                sumLow,
                sumOrig.insts,
                mutatedSumInsts
              )
              fail(
                "Inverted evacActive loop-versioning gate must fail HelixBarrierVerifier V2"
              )
            } catch {
              case ex: HelixBarrierVerificationException =>
                assertEquals("V2", ex.rule)
            }
        }
    }

    codegen(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) { (config, _, outfiles) =>
      val expectedAlign = if (PlatformInfo(config).is32Bit) 32 else 64
      val irText = emittedIr(outfiles)
      val stateDecls = irText.linesIterator
        .filter(_.startsWith("@\"scalanative_GC_helix_state\" ="))
        .toSeq
      assertTrue(
        "Emitted LLVM IR must declare @scalanative_GC_helix_state",
        stateDecls.nonEmpty
      )
      assertTrue(
        s"@scalanative_GC_helix_state must be hidden and $expectedAlign-byte cache-line aligned, got: ${stateDecls.mkString("; ")}",
        stateDecls.forall(line =>
          line.contains("external hidden global") &&
            line.contains(s"align $expectedAlign")
        )
      )
    }
  }

  @Test def helixInlineAtomicBarrierCachingAndDominance(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.concurrent.atomic._
           |
           |final class Box(var ref: AnyRef, var other: AnyRef)
           |
           |object Main {
           |  @noinline def mixedAtomicAndPlain(a: Box, b: Box, c: Box, x: AnyRef, y: AnyRef): AnyRef = {
           |    val r1 = a.ref
           |    a.other = x
           |    b.ref.atomic.store(y, MemoryOrder.Release)
           |    val r2 = b.other.atomic.load(MemoryOrder.Acquire)
           |    c.ref = r1
           |    val r3 = c.other
           |    if (r2 ne null) r2 else r3
           |  }
           |
           |  @noinline def atomicLoadFirstThenPlain(a: Box, b: Box): AnyRef = {
           |    val r1 = a.ref.atomic.load(MemoryOrder.Acquire)
           |    val r2 = b.ref
           |    if (r1 ne null) r1 else r2
           |  }
           |
           |  @noinline def wideExchangeKeepsCache(a: Box, b: Box, c: Box, x: AnyRef, y: AnyRef): AnyRef = {
           |    val r1 = a.ref
           |    a.other = x
           |    val prev = b.ref.atomic.exchange(y, MemoryOrder.AcqRel)
           |    c.ref = r1
           |    val r2 = c.other
           |    if (prev ne null) prev else r2
           |  }
           |
           |  @noinline def dynAtomicLoadClearsCache(a: Box, b: Box, c: Box, ord: MemoryOrder): AnyRef = {
           |    val r1 = a.ref
           |    val r2 = b.ref.atomic.load(ord)
           |    val r3 = c.ref
           |    if (r2 ne null) r2 else if (r1 ne null) r1 else r3
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val a = new Box(args, "a")
           |    val b = new Box("b", args)
           |    val c = new Box("c", "d")
           |    val ord = if (args.length > 0) MemoryOrder.Acquire else MemoryOrder.SeqCst
           |    println(mixedAtomicAndPlain(a, b, c, args, "y"))
           |    println(atomicLoadFirstThenPlain(a, b))
           |    println(wideExchangeKeepsCache(a, b, c, args, "y"))
           |    println(dynAtomicLoadClearsCache(a, b, c, ord))
           |  }
           |}""".stripMargin
    )

    def findDefn(defns: Seq[nir.Defn], methodName: String): nir.Defn.Define =
      defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name.top == nir.Global.Top("Main$") &&
                (d.name.asInstanceOf[nir.Global.Member].sig.unmangled match {
                  case nir.Sig.Method(id, _, _) => id == methodName
                  case _                        => false
                }) =>
            d
        }
        .getOrElse(sys.error(s"missing method $methodName"))

    def countStateFieldLoads(insts: Seq[nir.Inst], fieldIdx: Int): Int = {
      val fieldPtrs = scala.collection.mutable.Set.empty[nir.Local]
      var count = 0
      insts.foreach {
        case nir.Inst.Let(
              id,
              nir.Op.Elem(_, nir.Val.Global(g, _), Seq(_, nir.Val.Int(idx))),
              _
            ) if g == Lower.GCHelixStateName && idx == fieldIdx =>
          fieldPtrs += id
        case nir.Inst.Let(_, nir.Op.Load(_, nir.Val.Local(p, _), _, _, _), _)
            if fieldPtrs.contains(p) =>
          count += 1
        case _ => ()
      }
      count
    }

    def assertStrictSsaDominance(defn: nir.Defn.Define, label: String): Unit = {
      val cfg = scala.scalanative.nir.ControlFlow.Graph(defn.insts)
      val blocks = cfg.all
      val entry = cfg.entry
      val dom = scala.collection.mutable.Map.empty[nir.Local, Set[nir.Local]]
      val allIds = blocks.map(_.id).toSet
      blocks.foreach { b =>
        dom(b.id) = if (b == entry) Set(b.id) else allIds
      }
      var changed = true
      while (changed) {
        changed = false
        blocks.foreach { b =>
          if (b != entry) {
            val preds = b.inEdges.map(_.from.id)
            val next =
              if (preds.isEmpty) Set(b.id)
              else preds.map(dom).reduce(_ intersect _) + b.id
            if (next != dom(b.id)) {
              dom(b.id) = next
              changed = true
            }
          }
        }
      }
      val defBlock =
        scala.collection.mutable.Map.empty[nir.Local, (nir.Local, Int)]
      blocks.foreach { b =>
        b.params.foreach(p => defBlock(p.id) = (b.id, -1))
        b.insts.zipWithIndex.foreach {
          case (nir.Inst.Let(id, _, _), idx) => defBlock(id) = (b.id, idx)
          case _                             => ()
        }
      }
      blocks.foreach { b =>
        b.insts.zipWithIndex.foreach {
          case (inst, idx) =>
            val checker = new nir.Traverse {
              override def onVal(v: nir.Val): Unit = v match {
                case nir.Val.Local(id, _) =>
                  defBlock.get(id).foreach {
                    case (dBlk, dIdx) =>
                      val dominates =
                        if (dBlk == b.id) dIdx < idx
                        else dom(b.id).contains(dBlk)
                      assertTrue(
                        s"[$label] SSA dominance violation: %${id.id} defined in ${dBlk.show}@$dIdx used in ${b.id.show}@$idx (${inst.show})",
                        dominates
                      )
                  }
                case _ => super.onVal(v)
              }
              override def onInst(i: nir.Inst): Unit = i match {
                case _: nir.Inst.Label           => ()
                case nir.Inst.Let(_, op, unwind) => onOp(op); onNext(unwind)
                case other                       => super.onInst(other)
              }
            }
            checker.onInst(inst)
        }
      }
    }

    Seq(false, true).foreach { compressed =>
      optimize(
        entry = "Main",
        sources = sources,
        setupConfig = _.withGC(build.GC.helix)
          .withMode(build.Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
          .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
      ) {
        case (config, optimized) =>
          import scala.concurrent.Await
          import scala.concurrent.ExecutionContext.Implicits.global
          import scala.concurrent.duration._

          implicit val platform: PlatformInfo = PlatformInfo(config)
          val proxies =
            GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
          implicit val meta: Metadata = new Metadata(optimized, config, proxies)
          val origGenerated = Generate(
            build.ScalaNative.encodedMainClass(config),
            optimized.defns ++ proxies
          )
          implicit val logger: build.Logger = config.logger
          val loweredDefns =
            Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

          val mixed = findDefn(loweredDefns, "mixedAtomicAndPlain")
          assertStrictSsaDominance(
            mixed,
            s"mixedAtomicAndPlain(compressed=$compressed)"
          )
          assertEquals(
            s"mixedAtomicAndPlain must reuse cached evacActive across inline atomics (compressed=$compressed)",
            1,
            countStateFieldLoads(
              mixed.insts,
              HelixBarriers.GCHelixStateEvacIdx.value
            )
          )
          assertEquals(
            s"mixedAtomicAndPlain must reuse cached markingActive across inline atomics (compressed=$compressed)",
            1,
            countStateFieldLoads(
              mixed.insts,
              HelixBarriers.GCHelixStateMarkingIdx.value
            )
          )
          assertEquals(
            s"mixedAtomicAndPlain must reuse cached cardTableBias across inline atomics (compressed=$compressed)",
            1,
            countStateFieldLoads(
              mixed.insts,
              HelixBarriers.GCHelixStateCardTableBiasIdx.value
            )
          )

          val atomicFirst = findDefn(loweredDefns, "atomicLoadFirstThenPlain")
          assertStrictSsaDominance(
            atomicFirst,
            s"atomicLoadFirstThenPlain(compressed=$compressed)"
          )

          val ex = findDefn(loweredDefns, "wideExchangeKeepsCache")
          assertStrictSsaDominance(
            ex,
            s"wideExchangeKeepsCache(compressed=$compressed)"
          )
          if (!compressed) {
            assertEquals(
              "wideExchangeKeepsCache must reuse cached evacActive across wide AtomicUpdate",
              1,
              countStateFieldLoads(
                ex.insts,
                HelixBarriers.GCHelixStateEvacIdx.value
              )
            )
            assertEquals(
              "wideExchangeKeepsCache must reuse cached markingActive across wide AtomicUpdate",
              1,
              countStateFieldLoads(
                ex.insts,
                HelixBarriers.GCHelixStateMarkingIdx.value
              )
            )
            assertEquals(
              "wideExchangeKeepsCache must reuse cached cardTableBias across wide AtomicUpdate",
              1,
              countStateFieldLoads(
                ex.insts,
                HelixBarriers.GCHelixStateCardTableBiasIdx.value
              )
            )
          }

          val dyn = findDefn(loweredDefns, "dynAtomicLoadClearsCache")
          assertStrictSsaDominance(
            dyn,
            s"dynAtomicLoadClearsCache(compressed=$compressed)"
          )
          if (compressed) {
            assertEquals(
              "dynAtomicLoadClearsCache must clear cached evacActive across GCHelixAtomicLoadRef C fallback",
              2,
              countStateFieldLoads(
                dyn.insts,
                HelixBarriers.GCHelixStateEvacIdx.value
              )
            )
          }
      }
    }
  }

  @Test def helixNullCheckOnlyClosureAndVerifier(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.concurrent.atomic._
           |import scala.scalanative.runtime.Intrinsics
           |
           |final class Holder(var ref: AnyRef, var other: AnyRef)
           |
           |object Main {
           |  @noinline def phiNullCheck(cond: Boolean, a: Holder, b: Holder): Boolean = {
           |    val x = if (cond) a.ref else b.other
           |    x eq null
           |  }
           |
           |  @noinline def atomicPhiNullCheck(cond: Boolean, a: Holder, b: Holder, ord: MemoryOrder): Boolean = {
           |    val x = if (cond) a.ref.atomic.load(MemoryOrder.Acquire) else b.other.atomic.load(ord)
           |    x ne null
           |  }
           |
           |  @noinline def fullWidthPtrtointNullCheck(a: Holder): Boolean = {
           |    val p = Intrinsics.castObjectToRawPtr(a.ref)
           |    Intrinsics.castRawPtrToLong(p) == 0L
           |  }
           |
           |  @noinline def truncatingPtrtointMustKeepLvb(a: Holder): Boolean = {
           |    val p = Intrinsics.castObjectToRawPtr(a.ref)
           |    Intrinsics.castRawPtrToInt(p) == 0
           |  }
           |
           |  @noinline def twoVarEqMustKeepLvb(a: Holder, b: Holder): Boolean =
           |    a.ref eq b.other
           |
           |  @noinline def oneBranchEscapeMustKeepLvb(cond: Boolean, a: Holder, b: Holder): AnyRef = {
           |    val x = if (cond) a.ref else b.other
           |    if (x eq null) null else x
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val h1 = new Holder(args, null)
           |    val h2 = new Holder(null, args)
           |    val ord = if (args.length > 0) MemoryOrder.Acquire else MemoryOrder.SeqCst
           |    val cond = args.length > 0
           |    println(phiNullCheck(cond, h1, h2))
           |    println(atomicPhiNullCheck(cond, h1, h2, ord))
           |    println(fullWidthPtrtointNullCheck(h1))
           |    println(truncatingPtrtointMustKeepLvb(h1))
           |    println(twoVarEqMustKeepLvb(h1, h2))
           |    println(oneBranchEscapeMustKeepLvb(cond, h1, h2))
           |  }
           |}""".stripMargin
    )

    def findDefn(defns: Seq[nir.Defn], methodName: String): nir.Defn.Define =
      defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name.top == nir.Global.Top("Main$") &&
                (d.name.asInstanceOf[nir.Global.Member].sig.unmangled match {
                  case nir.Sig.Method(id, _, _) => id == methodName
                  case _                        => false
                }) =>
            d
        }
        .getOrElse(sys.error(s"missing method $methodName"))

    def hasLvbCall(insts: Seq[nir.Inst]): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled match {
            case nir.Sig.Extern(sym) =>
              sym.startsWith("scalanative_GC_helix_load_barrier") ||
                sym == "scalanative_GC_helix_atomic_load_ref"
            case _ => false
          }
        case _ => false
      }

    def hasHeapDecodeBaseLoad(insts: Seq[nir.Inst]): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Elem(_, nir.Val.Global(g, _), Seq(_, nir.Val.Int(idx))),
              _
            )
            if g == Lower.GCHelixStateName && idx == HelixBarriers.GCHelixStateHeapDecodeBaseIdx.value =>
          true
        case _ => false
      }

    Seq(false, true).foreach { compressed =>
      optimize(
        entry = "Main",
        sources = sources,
        setupConfig = _.withGC(build.GC.helix)
          .withMode(build.Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
          .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
      ) {
        case (config, optimized) =>
          import scala.concurrent.Await
          import scala.concurrent.ExecutionContext.Implicits.global
          import scala.concurrent.duration._

          implicit val platform: PlatformInfo = PlatformInfo(config)
          val proxies =
            GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
          implicit val meta: Metadata = new Metadata(optimized, config, proxies)
          val origGenerated = Generate(
            build.ScalaNative.encodedMainClass(config),
            optimized.defns ++ proxies
          )
          implicit val logger: build.Logger = config.logger
          val loweredDefns =
            Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

          val phiLow = findDefn(loweredDefns, "phiNullCheck")
          assertFalse(
            s"phiNullCheck must elide LVB across block-parameter phi (compressed=$compressed)",
            hasLvbCall(phiLow.insts)
          )
          assertFalse(
            s"phiNullCheck must elide compressed decode across block-parameter phi (compressed=$compressed)",
            hasHeapDecodeBaseLoad(phiLow.insts)
          )

          val atomicPhiLow = findDefn(loweredDefns, "atomicPhiNullCheck")
          assertFalse(
            s"atomicPhiNullCheck must elide LVB and atomic_load_ref across phi/dynamic-order merge (compressed=$compressed)",
            hasLvbCall(atomicPhiLow.insts)
          )
          assertFalse(
            s"atomicPhiNullCheck must elide compressed decode (compressed=$compressed)",
            hasHeapDecodeBaseLoad(atomicPhiLow.insts)
          )

          if (!platform.is32Bit) {
            val fullP2iLow =
              findDefn(loweredDefns, "fullWidthPtrtointNullCheck")
            assertFalse(
              s"fullWidthPtrtointNullCheck (64-bit Ptrtoint == 0L) must elide LVB (compressed=$compressed)",
              hasLvbCall(fullP2iLow.insts)
            )
            assertFalse(
              s"fullWidthPtrtointNullCheck must elide compressed decode (compressed=$compressed)",
              hasHeapDecodeBaseLoad(fullP2iLow.insts)
            )

            val truncP2iLow =
              findDefn(loweredDefns, "truncatingPtrtointMustKeepLvb")
            assertTrue(
              s"truncatingPtrtointMustKeepLvb (64->32 Ptrtoint == 0) MUST keep LVB (compressed=$compressed)",
              hasLvbCall(truncP2iLow.insts)
            )
          }

          val twoVarLow = findDefn(loweredDefns, "twoVarEqMustKeepLvb")
          assertTrue(
            s"twoVarEqMustKeepLvb (x eq y) MUST keep LVB (compressed=$compressed)",
            hasLvbCall(twoVarLow.insts)
          )

          val escLow = findDefn(loweredDefns, "oneBranchEscapeMustKeepLvb")
          assertTrue(
            s"oneBranchEscapeMustKeepLvb (phi escapes on return) MUST keep LVB (compressed=$compressed)",
            hasLvbCall(escLow.insts)
          )

          // Negative Gate-A test: mutating `phiNullCheck`'s lowered phi block so
          // the null-check-only parameter escapes via `Ret` MUST fail Verifier V2
          // in both wide and compressed modes!
          val phiOrig = findDefn(origGenerated, "phiNullCheck")
          val mergeParamOpt = phiLow.insts.drop(1).collectFirst {
            case nir.Inst.Label(_, params)
                if params.exists(p => p.ty.isInstanceOf[nir.Type.RefKind]) =>
              params.find(_.ty.isInstanceOf[nir.Type.RefKind]).get
          }
          assertTrue(
            s"phiNullCheck must contain a RefKind merge block parameter (compressed=$compressed)",
            mergeParamOpt.isDefined
          )
          val escapedParam = mergeParamOpt.get
          val mutatedPhiInsts = phiLow.insts.map {
            case r: nir.Inst.Ret => nir.Inst.Ret(escapedParam)(r.pos)
            case other           => other
          }
          try {
            HelixBarrierVerifier.verify(phiLow, phiOrig.insts, mutatedPhiInsts)
            fail(
              s"Escaping null-check-only phi parameter must fail HelixBarrierVerifier V2 (compressed=$compressed)"
            )
          } catch {
            case ex: HelixBarrierVerificationException =>
              assertEquals(s"compressed=$compressed", "V2", ex.rule)
          }

          val atomicPhiOrig = findDefn(origGenerated, "atomicPhiNullCheck")
          val atomicMergeParamOpt = atomicPhiLow.insts.drop(1).collectFirst {
            case nir.Inst.Label(_, params)
                if params.exists(p => p.ty.isInstanceOf[nir.Type.RefKind]) =>
              params.find(_.ty.isInstanceOf[nir.Type.RefKind]).get
          }
          assertTrue(
            s"atomicPhiNullCheck must contain a RefKind merge block parameter (compressed=$compressed)",
            atomicMergeParamOpt.isDefined
          )
          val escapedAtomicParam = atomicMergeParamOpt.get
          val mutatedAtomicPhiInsts = atomicPhiLow.insts.map {
            case r: nir.Inst.Ret => nir.Inst.Ret(escapedAtomicParam)(r.pos)
            case other           => other
          }
          try {
            HelixBarrierVerifier.verify(
              atomicPhiLow,
              atomicPhiOrig.insts,
              mutatedAtomicPhiInsts
            )
            fail(
              s"Escaping atomicPhiNullCheck parameter must fail HelixBarrierVerifier V2 (compressed=$compressed)"
            )
          } catch {
            case ex: HelixBarrierVerificationException =>
              assertEquals(s"compressed=$compressed", "V2", ex.rule)
          }
      }
    }
  }

  @Test def helixVerifierAcceptsProgramIntToRawPtrCasts(): Unit = {
    import scala.concurrent.Await
    import scala.concurrent.ExecutionContext.Implicits.global
    import scala.concurrent.duration._

    // The program turns integers from the heap into raw pointers. They are not
    // compressed references, although the code looks like a decode.
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.runtime.{Intrinsics, RawPtr}
           |
           |final class Handles(var handle: Int, var ref: AnyRef)
           |
           |object Main {
           |  @noinline def use(p: RawPtr): Long = Intrinsics.castRawPtrToLong(p)
           |
           |  @noinline def boxedIntToRawPtr(boxed: AnyRef): Long =
           |    use(Intrinsics.castIntToRawPtr(boxed.asInstanceOf[Int]))
           |
           |  @noinline def widenedIntToRawPtr(h: Handles): Long =
           |    use(Intrinsics.castLongToRawPtr(Intrinsics.intToULong(h.handle)))
           |
           |  // A loop like these gets a fast copy, whose casts have ids of their own.
           |  @noinline def lastIntToRawPtr(a: Array[Int], n: Int): RawPtr = {
           |    var p: RawPtr = null
           |    var i = 0
           |    while (i < n) { p = Intrinsics.castIntToRawPtr(a(i)); i += 1 }
           |    p
           |  }
           |
           |  @noinline def lastWidenedIntToRawPtr(a: Array[Int], n: Int): RawPtr = {
           |    var p: RawPtr = null
           |    var i = 0
           |    while (i < n) {
           |      p = Intrinsics.castLongToRawPtr(Intrinsics.intToULong(a(i)))
           |      i += 1
           |    }
           |    p
           |  }
           |
           |  @noinline def storeLowHalf(out: RawPtr, p: RawPtr): Unit =
           |    Intrinsics.storeInt(out, Intrinsics.castRawPtrToLong(p).toInt)
           |
           |  @noinline def readRef(h: Handles): AnyRef = h.ref
           |
           |  def main(args: Array[String]): Unit = {
           |    val h = new Handles(args.length, args)
           |    val ints = new Array[Int](args.length + 8)
           |    println(use(lastIntToRawPtr(ints, args.length)))
           |    println(use(lastWidenedIntToRawPtr(ints, args.length)))
           |    val out = scala.scalanative.runtime.toRawPtr(
           |      scala.scalanative.libc.stdlib.malloc(8))
           |    storeLowHalf(out, lastIntToRawPtr(ints, args.length))
           |    println(Intrinsics.loadInt(out))
           |    println(boxedIntToRawPtr(Integer.valueOf(args.length)))
           |    println(widenedIntToRawPtr(h))
           |    println(readRef(h))
           |  }
           |}""".stripMargin
    )

    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) {
      case (config, optimized) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val meta: Metadata = new Metadata(optimized, config, proxies)
        val generated = Generate(
          build.ScalaNative.encodedMainClass(config),
          optimized.defns ++ proxies
        )
        implicit val logger: build.Logger = config.logger
        def find(defns: Seq[nir.Defn], methodName: String): nir.Defn.Define =
          defns
            .collectFirst {
              case d: nir.Defn.Define
                  if d.name.top == nir.Global.Top("Main$") &&
                    (d.name
                      .asInstanceOf[nir.Global.Member]
                      .sig
                      .unmangled match {
                      case nir.Sig.Method(id, _, _) => id == methodName
                      case _                        => false
                    }) =>
                d
            }
            .getOrElse(sys.error(s"missing method $methodName"))
        def isProgramCast(inst: nir.Inst): Boolean = inst match {
          case nir.Inst.Let(
                _,
                nir.Op.Conv(nir.Conv.Inttoptr, nir.Type.Ptr, _),
                _
              ) =>
            true
          case nir.Inst.Let(_, nir.Op.Conv(nir.Conv.Ptrtoint, _, v), _) =>
            v.ty == nir.Type.Ptr
          case _ => false
        }

        // Lowering verifies every method, so it fails on a false report.
        val lowered = Await.result(llvm.CodeGen.lower(generated), 1.minute)

        if (meta.usesCompressedRefs) {
          Seq(
            "boxedIntToRawPtr" -> "V2",
            "widenedIntToRawPtr" -> "V2",
            "storeLowHalf" -> "V3"
          ).foreach {
            case (name, rule) =>
              val orig = find(generated, name)
              val low = find(lowered, name)
              assertTrue(
                s"$name must cast between an integer and a raw pointer",
                orig.insts.exists(isProgramCast)
              )
              HelixBarrierVerifier.verify(low, orig.insts, low.insts)

              // The same cast must still be reported when it does not come from
              // the program: then it decodes without a load barrier (V2), or
              // encodes for a store without a write barrier (V3).
              try {
                HelixBarrierVerifier.verify(
                  low,
                  orig.insts.filterNot(isProgramCast),
                  low.insts
                )
                fail(s"$name: a cast without a barrier must be rejected")
              } catch {
                case ex: HelixBarrierVerificationException =>
                  assertEquals(name, rule, ex.rule)
              }
          }
          Seq("lastIntToRawPtr", "lastWidenedIntToRawPtr").foreach { name =>
            assertTrue(
              s"$name must be compiled to more than one copy of its loop",
              find(lowered, name).insts.count(isProgramCast) >
                find(generated, name).insts.count(isProgramCast)
            )
          }
        }
    }
  }

  @Test def helixInlineCmpXchgFastPathAndVerifier(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.concurrent.atomic._
           |
           |final class Slot(var ref: AnyRef)
           |
           |object Main {
           |  @noinline def casNonNull(s: Slot, exp: AnyRef, des: AnyRef): Boolean =
           |    s.ref.atomic.compareAndSet(exp, des, MemoryOrder.AcqRel, MemoryOrder.Acquire)
           |
           |  @noinline def casToNull(s: Slot, exp: AnyRef): Boolean =
           |    s.ref.atomic.compareAndSet(exp, null, MemoryOrder.SeqCst, MemoryOrder.Acquire)
           |
           |  @noinline def casWeak(s: Slot, exp: AnyRef, des: AnyRef): Boolean =
           |    s.ref.atomic.weakCompareAndSet(exp, des, MemoryOrder.AcqRel, MemoryOrder.Acquire)
           |
           |  @noinline def casDynOrder(s: Slot, exp: AnyRef, des: AnyRef, succ: MemoryOrder, failOrd: MemoryOrder): Boolean =
           |    s.ref.atomic.compareAndSet(exp, des, succ, failOrd)
           |
           |  def main(args: Array[String]): Unit = {
           |    val s = new Slot(args)
           |    val so = if (args.length > 0) MemoryOrder.AcqRel else MemoryOrder.SeqCst
           |    val fo = if (args.length > 0) MemoryOrder.Acquire else MemoryOrder.SeqCst
           |    println(casNonNull(s, args, "next"))
           |    println(casToNull(s, "next"))
           |    println(casWeak(s, null, args))
           |    println(casDynOrder(s, args, "done", so, fo))
           |  }
           |}""".stripMargin
    )

    def findDefn(defns: Seq[nir.Defn], methodName: String): nir.Defn.Define =
      defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name.top == nir.Global.Top("Main$") &&
                (d.name.asInstanceOf[nir.Global.Member].sig.unmangled match {
                  case nir.Sig.Method(id, _, _) => id == methodName
                  case _                        => false
                }) =>
            d
        }
        .getOrElse(sys.error(s"missing method $methodName"))

    def hasExternCall(insts: Seq[nir.Inst], sym: String): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }

    def hasInlineCas(insts: Seq[nir.Inst], compressed: Boolean): Boolean =
      insts.exists {
        case nir.Inst.Let(_, op: nir.Op.CmpXchg, _) =>
          if (compressed) op.ty == nir.Type.Int
          else op.ty.isInstanceOf[nir.Type.RefKind] || op.ty == nir.Type.Ptr
        case _ => false
      }

    def hasMonotonicCardStore(insts: Seq[nir.Inst]): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Store(
                nir.Type.Byte,
                _,
                nir.Val.Byte(1),
                Some(nir.MemoryOrder.Monotonic),
                _,
                _
              ),
              _
            ) =>
          true
        case _ => false
      }

    Seq(false, true).foreach { compressed =>
      optimize(
        entry = "Main",
        sources = sources,
        setupConfig = _.withGC(build.GC.helix)
          .withMode(build.Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
          .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
      ) {
        case (config, optimized) =>
          import scala.concurrent.Await
          import scala.concurrent.ExecutionContext.Implicits.global
          import scala.concurrent.duration._

          implicit val platform: PlatformInfo = PlatformInfo(config)
          val proxies =
            GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
          implicit val meta: Metadata = new Metadata(optimized, config, proxies)
          val origGenerated = Generate(
            build.ScalaNative.encodedMainClass(config),
            optimized.defns ++ proxies
          )
          implicit val logger: build.Logger = config.logger
          val loweredDefns =
            Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

          val expectedCasSym =
            if (compressed) "scalanative_GC_helix_atomic_cas_ref"
            else "scalanative_GC_helix_atomic_cas_intptr"

          val casNonNullLow = findDefn(loweredDefns, "casNonNull")
          assertTrue(
            s"casNonNull must emit inline Op.CmpXchg fast path (compressed=$compressed)",
            hasInlineCas(casNonNullLow.insts, compressed)
          )
          assertTrue(
            s"casNonNull must retain cold $expectedCasSym fallback (compressed=$compressed)",
            hasExternCall(casNonNullLow.insts, expectedCasSym)
          )
          assertTrue(
            s"casNonNull must emit inline monotonic card mark on CAS success (compressed=$compressed)",
            hasMonotonicCardStore(casNonNullLow.insts)
          )

          val casToNullLow = findDefn(loweredDefns, "casToNull")
          assertTrue(
            s"casToNull must emit inline Op.CmpXchg fast path (compressed=$compressed)",
            hasInlineCas(casToNullLow.insts, compressed)
          )
          assertFalse(
            s"casToNull (storing null) must elide fast-path card mark (compressed=$compressed)",
            hasMonotonicCardStore(casToNullLow.insts)
          )

          val casWeakLow = findDefn(loweredDefns, "casWeak")
          assertTrue(
            s"casWeak must emit inline weak Op.CmpXchg fast path (compressed=$compressed)",
            casWeakLow.insts.exists {
              case nir.Inst.Let(_, op: nir.Op.CmpXchg, _) => op.weak
              case _                                      => false
            }
          )

          val casDynLow = findDefn(loweredDefns, "casDynOrder")
          assertFalse(
            s"casDynOrder (runtime orders) must NOT emit inline Op.CmpXchg (compressed=$compressed)",
            hasInlineCas(casDynLow.insts, compressed)
          )
          assertTrue(
            s"casDynOrder must call $expectedCasSym (compressed=$compressed)",
            hasExternCall(casDynLow.insts, expectedCasSym)
          )

          // Negative Gate-A test 1: flipping the `(evacActive | markingActive) != 0`
          // gate on `casNonNull` routes active-GC execution into inline `Op.CmpXchg`
          // and MUST fail HelixBarrierVerifier V1 in both wide and compressed modes.
          val casNonNullOrig = findDefn(origGenerated, "casNonNull")
          val stateMaskIds = casNonNullLow.insts.collect {
            case nir.Inst.Let(
                  id,
                  nir.Op.Bin(
                    nir.Bin.And,
                    nir.Type.Int,
                    _,
                    nir.Val.Int(0x0000ffff)
                  ),
                  _
                ) =>
              id
          }.toSet
          val slowCondIds = casNonNullLow.insts.collect {
            case nir.Inst.Let(
                  id,
                  nir.Op.Comp(
                    nir.Comp.Ine,
                    nir.Type.Int,
                    nir.Val.Local(m, _),
                    nir.Val.Int(0)
                  ),
                  _
                ) if stateMaskIds.contains(m) =>
              id
          }.toSet
          var flipped = false
          val flippedGuardInsts = casNonNullLow.insts.map {
            case br @ nir.Inst.If(nir.Val.Local(cid, _), thenp, elsep)
                if !flipped && slowCondIds.contains(cid) =>
              flipped = true
              nir.Inst.If(nir.Val.Local(cid, nir.Type.Bool), elsep, thenp)(
                br.pos
              )
            case other => other
          }
          if (flipped) {
            try {
              HelixBarrierVerifier.verify(
                casNonNullLow,
                casNonNullOrig.insts,
                flippedGuardInsts
              )
              fail(
                s"Inverted 0x0000FFFF CAS guard must fail V1 (compressed=$compressed)"
              )
            } catch {
              case ex: HelixBarrierVerificationException =>
                assertEquals(s"compressed=$compressed", "V1", ex.rule)
            }
          }

          // Negative Gate-A test 2: stripping the fast-path card mark from `casNonNull`
          // MUST fail HelixBarrierVerifier V4 in both wide and compressed modes.
          val strippedCardInsts = casNonNullLow.insts.filterNot {
            case nir.Inst.Let(
                  _,
                  nir.Op.Store(
                    nir.Type.Byte,
                    _,
                    nir.Val.Byte(1),
                    Some(nir.MemoryOrder.Monotonic),
                    _,
                    _
                  ),
                  _
                ) =>
              true
            case _ => false
          }
          try {
            HelixBarrierVerifier.verify(
              casNonNullLow,
              casNonNullOrig.insts,
              strippedCardInsts
            )
            fail(
              s"Stripped fast-path card mark on inline CmpXchg must fail V4 (compressed=$compressed)"
            )
          } catch {
            case ex: HelixBarrierVerificationException =>
              assertEquals(s"compressed=$compressed", "V4", ex.rule)
          }
      }

      // Full LLVM IR emission check (proves valid cmpxchg types, orderings, phis,
      // and unlikely branch weights on the 0x0000FFFF slow branch).
      codegen(
        entry = "Main",
        sources = sources,
        setupConfig = _.withGC(build.GC.helix)
          .withMode(build.Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
          .withEmitTextualIR(true)
          .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
      ) { (_, _, outfiles) =>
        val irText = emittedIr(outfiles)
        val fnBody = irText
          .split("\ndefine ")
          .toSeq
          .drop(1)
          .find { body =>
            val hdr = body.linesIterator.next()
            hdr.contains("Main$") && hdr.contains("casNonNull")
          }
          .getOrElse(
            sys.error(s"missing casNonNull LLVM IR (compressed=$compressed)")
          )
        assertTrue(
          s"casNonNull LLVM IR must contain inline cmpxchg (compressed=$compressed)",
          fnBody.contains("cmpxchg ")
        )
        assertTrue(
          s"casNonNull LLVM IR must attach unlikely !prof branch weights (compressed=$compressed)",
          fnBody.contains("!prof")
        )
      }
    }
  }

  @Test def helixCodegenStaticOnlyNonNullLvbAndMutableFieldCache(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.libc.stdatomic.{atomic_thread_fence, memory_order}
           |
           |sealed trait ConstTag
           |case object TagOne extends ConstTag
           |case object TagTwo extends ConstTag
           |final class Item(val x: Int)
           |final class MutableHolder(
           |    var cur: Item,
           |    val finalRef: Item,
           |    var cls: Class[_],
           |    var tag: ConstTag,
           |    var any: AnyRef,
           |    @volatile var vol: Int
           |)
           |object Main {
           |  var sink: AnyRef = null
           |  @noinline def sideEffect(): Unit = { sink = new Item(1) }
           |
           |  @noinline def readClass(h: MutableHolder): Class[_] = h.cls
           |  @noinline def writeClass(h: MutableHolder, c: Class[_]): Unit = {
           |    h.cls = c
           |  }
           |  @noinline def readConstTag(h: MutableHolder): ConstTag = h.tag
           |  @noinline def writeConstTag(h: MutableHolder, t: ConstTag): Unit = {
           |    h.tag = t
           |  }
           |  @noinline def readAny(h: MutableHolder): AnyRef = h.any
           |  @noinline def writeAny(h: MutableHolder, v: AnyRef): Unit = {
           |    h.any = v
           |  }
           |  @noinline def storePinnedNonNull(h: MutableHolder, out: Array[AnyRef]): Unit = {
           |    val it = new Item(7)
           |    out(0) = it
           |    sideEffect()
           |    h.cur = it
           |  }
           |  @noinline def storeMaybeNull(h: MutableHolder, v: Item): Unit = {
           |    h.cur = v
           |  }
           |  @noinline def readAndDeref(h: MutableHolder): Int = {
           |    val it = h.cur
           |    if (it != null) it.x else 0
           |  }
           |  @noinline def readNullable(h: MutableHolder): Item = h.cur
           |
           |  @noinline def readMutableTwice(
           |      h: MutableHolder,
           |      out: Array[AnyRef]
           |  ): Item = {
           |    val a = h.cur
           |    out(0) = a
           |    val b = h.cur
           |    if (a eq b) a else b
           |  }
           |  @noinline def writeThenReadMutable(
           |      h: MutableHolder,
           |      v: Item
           |  ): Item = {
           |    h.cur = v
           |    h.cur
           |  }
           |  @noinline def readMutableAcrossStore(
           |      h: MutableHolder,
           |      other: MutableHolder,
           |      v: Item,
           |      out: Array[AnyRef]
           |  ): Boolean = {
           |    val a = h.cur
           |    out(0) = a
           |    other.cur = v
           |    val b = h.cur
           |    a eq b
           |  }
           |  @noinline def readMutableAcrossVolatileLoad(
           |      h: MutableHolder,
           |      out: Array[AnyRef]
           |  ): Int = {
           |    val a = h.cur
           |    out(0) = a
           |    val v = h.vol
           |    val b = h.cur
           |    if (a eq b) v else v + 1
           |  }
           |  @noinline def readMutableAcrossVolatileStore(
           |      h: MutableHolder,
           |      out: Array[AnyRef]
           |  ): Boolean = {
           |    val a = h.cur
           |    out(0) = a
           |    h.vol = 1
           |    val b = h.cur
           |    a eq b
           |  }
           |  @noinline def readMutableAcrossCall(
           |      h: MutableHolder,
           |      out: Array[AnyRef]
           |  ): Boolean = {
           |    val a = h.cur
           |    out(0) = a
           |    sideEffect()
           |    val b = h.cur
           |    a eq b
           |  }
           |  @noinline def readMutableAcrossFence(
           |      h: MutableHolder,
           |      out: Array[AnyRef]
           |  ): Boolean = {
           |    val a = h.cur
           |    out(0) = a
           |    atomic_thread_fence(memory_order.memory_order_acquire)
           |    val b = h.cur
           |    a eq b
           |  }
           |  @noinline def readMutableInVolatileLoop(
           |      h: MutableHolder,
           |      out: Array[AnyRef],
           |      n: Int
           |  ): Int = {
           |    val init = h.cur
           |    out(0) = init
           |    var i = 0
           |    var sum = 0
           |    while (i < n) {
           |      val cur = h.cur
           |      if (cur ne init) sum += 1
           |      sum += h.vol
           |      i += 1
           |    }
           |    sum
           |  }
           |  @noinline def storeAliasedUnpinnedThenReload(
           |      h: MutableHolder,
           |      arr: Array[AnyRef]
           |  ): Item = {
           |    val r = arr(0)
           |    val y = r.asInstanceOf[Item]
           |    h.cur = y
           |    val z = h.cur
           |    sideEffect()
           |    z
           |  }
           |  @noinline def readMutableAcrossStrictFinal(
           |      h: MutableHolder,
           |      out: Array[AnyRef]
           |  ): Boolean = {
           |    val a = h.cur
           |    out(0) = a
           |    val f = h.finalRef
           |    out(0) = f
           |    val b = h.cur
           |    a eq b
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val it1 = new Item(1)
           |    val it2 = new Item(2)
           |    val h1 = new MutableHolder(
           |      it1,
           |      it1,
           |      classOf[Item],
           |      if (args.isEmpty) TagOne else TagTwo,
           |      it1,
           |      0
           |    )
           |    val h2 = new MutableHolder(it2, it2, classOf[String], TagTwo, it2, 1)
           |    val out = new Array[AnyRef](1)
           |    out(0) = it1
           |    writeClass(h1, if (args.isEmpty) classOf[Item] else classOf[String])
           |    writeConstTag(h1, if (args.isEmpty) TagOne else TagTwo)
           |    writeAny(h1, if (args.isEmpty) it2 else "static-any")
           |    storePinnedNonNull(h1, out)
           |    storeMaybeNull(h1, if (args.isEmpty) it1 else null)
           |    println(readClass(h1))
           |    println(readConstTag(h1))
           |    println(readAny(h1))
           |    println(readAndDeref(h1))
           |    println(readNullable(h1))
           |    println(readMutableTwice(h1, out))
           |    println(writeThenReadMutable(h1, it1))
           |    println(readMutableAcrossStore(h1, h2, it2, out))
           |    println(readMutableAcrossVolatileLoad(h1, out))
           |    println(readMutableAcrossVolatileStore(h1, out))
           |    println(readMutableAcrossCall(h1, out))
           |    println(readMutableAcrossFence(h1, out))
           |    println(readMutableInVolatileLoop(h1, out, args.length + 2))
           |    println(storeAliasedUnpinnedThenReload(h1, out))
           |    println(readMutableAcrossStrictFinal(h1, out))
           |  }
           |}""".stripMargin
    )

    val HeapBaseIdx = HelixBarriers.GCHelixStateHeapBaseIdx.value
    val HeapSizeIdx = HelixBarriers.GCHelixStateHeapSizeIdx.value
    val HeapDecodeBaseIdx = HelixBarriers.GCHelixStateHeapDecodeBaseIdx.value
    val StaticDecodeBaseIdx =
      HelixBarriers.GCHelixStateStaticDecodeBaseIdx.value

    def countStateFieldLoads(insts: Seq[nir.Inst], fieldIdx: Int): Int = {
      val fieldPtrs = insts.collect {
        case nir.Inst.Let(
              id,
              nir.Op.Elem(
                _,
                nir.Val.Global(g, _),
                Seq(nir.Val.Int(0), nir.Val.Int(idx))
              ),
              _
            ) if g == HelixBarriers.GCHelixStateName && idx == fieldIdx =>
          id
      }.toSet
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Load(_, nir.Val.Local(ptr, _), _, _, _),
              _
            ) =>
          fieldPtrs.contains(ptr)
        case _ => false
      }
    }

    def loadBarrierCalls(insts: Seq[nir.Inst]): Seq[nir.Type.Function] =
      insts.collect {
        case nir.Inst.Let(
              _,
              nir.Op.Call(
                sig: nir.Type.Function,
                nir.Val.Global(g, _),
                _
              ),
              _
            )
            if HelixBarriers
              .externName(g)
              .exists(_.startsWith("scalanative_GC_helix_load_barrier")) =>
          sig
      }

    def hasExternCall(insts: Seq[nir.Inst], sym: String): Boolean =
      insts.exists {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _) =>
          HelixBarriers.externName(g).contains(sym)
        case _ => false
      }

    val holderTy = nir.Type.Ref(nir.Global.Top("MutableHolder"))
    val itemTy = nir.Type.Ref(nir.Global.Top("Item"))
    val classTy = nir.Type.Ref(nir.Global.Top("java.lang.Class"))
    val tagTy = nir.Type.Ref(nir.Global.Top("ConstTag"))
    val arrTy = nir.Type.Array(nir.Rt.Object)

    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) { defns =>
      // 1. Static-only compressed ref decode & encode for java.lang.Class and constant modules
      for ((mName, sig) <- Seq(
            ("readClass", Seq(holderTy, classTy)),
            ("readConstTag", Seq(holderTy, tagTy))
          )) {
        val insts = mainMethod(defns, mName, sig)
        assertTrue(
          s"$mName must use staticDecodeBase directly",
          countStateFieldLoads(insts, StaticDecodeBaseIdx) >= 1
        )
        assertEquals(
          s"$mName must not load heapDecodeBase",
          0,
          countStateFieldLoads(insts, HeapDecodeBaseIdx)
        )
        assertEquals(
          s"$mName must not emit LVB for static-only type",
          0,
          loadBarrierCalls(insts).size
        )
      }
      for ((mName, sig) <- Seq(
            ("writeClass", Seq(holderTy, classTy, nir.Type.Unit)),
            ("writeConstTag", Seq(holderTy, tagTy, nir.Type.Unit))
          )) {
        val insts = mainMethod(defns, mName, sig)
        assertTrue(
          s"$mName must encode via staticDecodeBase directly",
          countStateFieldLoads(insts, StaticDecodeBaseIdx) >= 1
        )
        assertEquals(
          s"$mName must not load heapBase for static-only encode",
          0,
          countStateFieldLoads(insts, HeapBaseIdx)
        )
        assertEquals(
          s"$mName must not load heapSize for static-only encode",
          0,
          countStateFieldLoads(insts, HeapSizeIdx)
        )
        assertEquals(
          s"$mName must not load heapDecodeBase for static-only encode",
          0,
          countStateFieldLoads(insts, HeapDecodeBaseIdx)
        )
      }
      // Negative control: AnyRef still needs heap-or-static range/tag selection
      val readAnyInsts =
        mainMethod(defns, "readAny", Seq(holderTy, nir.Rt.Object))
      assertTrue(
        "readAny must retain both heapDecodeBase and staticDecodeBase",
        countStateFieldLoads(readAnyInsts, HeapDecodeBaseIdx) >= 1 &&
          countStateFieldLoads(readAnyInsts, StaticDecodeBaseIdx) >= 1
      )

      // 2. Pre-pin non-null test & GCHelixPinRefRegNonNull in genEncodeCompressedRef
      val storePinnedInsts =
        mainMethod(
          defns,
          "storePinnedNonNull",
          Seq(holderTy, arrTy, nir.Type.Unit)
        )
      assertTrue(
        "storePinnedNonNull must pin known non-null ref with pin_ref_reg_nonnull",
        hasExternCall(
          storePinnedInsts,
          "scalanative_GC_helix_pin_ref_reg_nonnull"
        )
      )
      val storeMaybeInsts = mainMethod(
        defns,
        "storeMaybeNull",
        Seq(holderTy, itemTy, nir.Type.Unit)
      )
      val pinCallIdx = storeMaybeInsts.indexWhere {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _) =>
          HelixBarriers
            .externName(g)
            .contains("scalanative_GC_helix_pin_ref_reg")
        case _ => false
      }
      assertTrue(
        "storeMaybeNull must emit pin_ref_reg for nullable ref encode",
        pinCallIdx >= 0
      )
      val pinResultId = storeMaybeInsts(pinCallIdx) match {
        case nir.Inst.Let(id, _, _) => id
        case other                  => fail(s"unexpected inst: $other"); null
      }
      val pinArgVal = storeMaybeInsts(pinCallIdx) match {
        case nir.Inst.Let(_, nir.Op.Call(_, _, Seq(arg)), _) => arg
        case other => fail(s"unexpected inst: $other"); null
      }
      val hasNullCmpOnPrePin = storeMaybeInsts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Comp(nir.Comp.Ine, nir.Type.Ptr, l, nir.Val.Null),
              _
            ) if l == pinArgVal =>
          true
        case _ => false
      }
      val hasPtrtointZeroCmpOnPinned = storeMaybeInsts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Comp(
                nir.Comp.Ine,
                nir.Type.Size,
                nir.Val.Local(a, _),
                nir.Val.Size(0)
              ),
              _
            ) =>
          storeMaybeInsts.exists {
            case nir.Inst.Let(
                  id,
                  nir.Op.Conv(nir.Conv.Ptrtoint, _, nir.Val.Local(p, _)),
                  _
                ) if id == a && p == pinResultId =>
              true
            case _ => false
          }
        case _ => false
      }
      assertTrue(
        "storeMaybeNull must test non-null on pre-pin rawPtr0 rather than post-pin addr",
        hasNullCmpOnPrePin && !hasPtrtointZeroCmpOnPinned
      )

      // 3. Post-LVB non-nullable return signature on null-guarded load vs nullable load
      val derefLvbSigs =
        loadBarrierCalls(
          mainMethod(defns, "readAndDeref", Seq(holderTy, nir.Type.Int))
        )
      assertEquals(
        "readAndDeref must emit 1 load_barrier call",
        1,
        derefLvbSigs.size
      )
      derefLvbSigs.head.ret match {
        case nir.Type.Ref(_, _, nullable) =>
          assertFalse(
            "Null-guarded load_barrier must carry non-nullable Ref return type",
            nullable
          )
        case other =>
          fail(
            s"Expected non-nullable Ref return on readAndDeref LVB, got $other"
          )
      }
      val nullableLvbSigs =
        loadBarrierCalls(
          mainMethod(defns, "readNullable", Seq(holderTy, itemTy))
        )
      assertEquals(
        "readNullable must emit 1 load_barrier call",
        1,
        nullableLvbSigs.size
      )
      assertEquals(
        "Unguarded nullable load_barrier must keep nullable Ptr return type",
        nir.Type.Ptr,
        nullableLvbSigs.head.ret
      )

      // 4. Safepoint-free knownMutableFields coalescing & JMM invalidation
      assertEquals(
        "Safepoint-free duplicate mutable ref field loads must coalesce to 1 LVB",
        1,
        loadBarrierCalls(
          mainMethod(defns, "readMutableTwice", Seq(holderTy, arrTy, itemTy))
        ).size
      )
      assertEquals(
        "Immediate mutable ref field read after store must forward stored value with 0 LVBs",
        0,
        loadBarrierCalls(
          mainMethod(
            defns,
            "writeThenReadMutable",
            Seq(holderTy, itemTy, itemTy)
          )
        ).size
      )
      for ((mName, sig, desc) <- Seq(
            (
              "readMutableAcrossStore",
              Seq(holderTy, holderTy, itemTy, arrTy, nir.Type.Bool),
              "Fieldstore on potential alias"
            ),
            (
              "readMutableAcrossVolatileLoad",
              Seq(holderTy, arrTy, nir.Type.Int),
              "Volatile Fieldload"
            ),
            (
              "readMutableAcrossVolatileStore",
              Seq(holderTy, arrTy, nir.Type.Bool),
              "Volatile Fieldstore"
            ),
            (
              "readMutableAcrossCall",
              Seq(holderTy, arrTy, nir.Type.Bool),
              "Safepoint-capable call"
            ),
            (
              "readMutableAcrossFence",
              Seq(holderTy, arrTy, nir.Type.Bool),
              "Atomic thread fence"
            )
          )) {
        assertEquals(
          s"$desc must invalidate knownMutableFields and emit 2 LVBs ($mName)",
          2,
          loadBarrierCalls(mainMethod(defns, mName, sig)).size
        )
      }
      // Loop header must never inherit knownMutableFields across a backedge
      // (even in strip-mined/safepoint-free loops containing volatile loads).
      assertTrue(
        "readMutableInVolatileLoop must reload h.cur inside the loop (>= 2 LVBs)",
        loadBarrierCalls(
          mainMethod(
            defns,
            "readMutableInVolatileLoop",
            Seq(holderTy, arrTy, nir.Type.Int, nir.Type.Int)
          )
        ).size >= 2
      )
      // Store-forwarding must never forward an `asInstanceOf` alias of an
      // unpinned `sameBlockSafepointFreeLocals` compressed decode across a
      // subsequent reload + safepoint.
      val aliasedStoreInsts = mainMethod(
        defns,
        "storeAliasedUnpinnedThenReload",
        Seq(holderTy, arrTy, itemTy)
      )
      assertTrue(
        "storeAliasedUnpinnedThenReload must not forward unpinned alias across safepoint (must reload h.cur with >= 2 LVBs)",
        loadBarrierCalls(aliasedStoreInsts).size >= 2
      )
    }

    // Strict final-field Acquire fence must invalidate knownMutableFields so
    // a subsequent mutable field read cannot be hoisted above the Acquire fence.
    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withSemanticsConfig(
          _.withFinalFields(build.JVMMemoryModelCompliance.Strict)
        )
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) { defns =>
      assertEquals(
        "Strict final-field Acquire fence must invalidate knownMutableFields (3 LVBs: cur, finalRef, cur)",
        3,
        loadBarrierCalls(
          mainMethod(
            defns,
            "readMutableAcrossStrictFinal",
            Seq(holderTy, arrTy, nir.Type.Bool)
          )
        ).size
      )
    }

    // Verify LLVM IR emits `nonnull dereferenceable(` on null-guarded load_barrier call
    codegen(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withEmitTextualIR(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) { (_, _, outfiles) =>
      val irText = emittedIr(outfiles)
      val derefFn = irText
        .split("\ndefine ")
        .toSeq
        .drop(1)
        .find { body =>
          val hdr = body.linesIterator.next()
          hdr.contains("Main$") && hdr.contains("readAndDeref")
        }
        .getOrElse(sys.error("missing readAndDeref LLVM IR"))
      assertTrue(
        "readAndDeref LLVM IR must annotate load_barrier return as nonnull",
        derefFn.contains("nonnull") && derefFn.contains(
          "scalanative_GC_helix_load_barrier"
        )
      )
    }
  }

  @Test def helixCodegenMultiLoadPinCacheEvacHoistAndDiamondFieldPhi(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """final class Buf(var data: Array[Byte], var len: Int)
          |final class PairBuf(val tens: Array[Byte], val ones: Array[Byte], var opt: Array[Byte])
          |final class DclBox(val finalRef: Buf, var cur: Buf) {
          |  @volatile var vol: Buf = null
          |}
          |
          |object Main {
          |  @noinline def sideEffect(): Unit = ()
          |  @noinline def makeBuf(n: Int): Buf = new Buf(new Array[Byte](n), 0)
          |  @noinline def growBytes(a: Array[Byte], n: Int): Array[Byte] = {
          |    val r = new Array[Byte](n)
          |    var i = 0
          |    while (i < a.length && i < n) {
          |      r(i) = a(i)
          |      i += 1
          |    }
          |    r
          |  }
          |
          |  // 1a. Multi-load cache-eligible field whose first use is intra-block:
          |  // must exclude from sameBlockSafepointFreeLocals so the second load
          |  // reuses the cached pinned ref with 1 LVB total.
          |  @noinline def multiLoadSameBlockDeref(p: PairBuf, i: Int, j: Int): Int = {
          |    val a = p.tens(i)
          |    val b = p.tens(j)
          |    a + b
          |  }
          |
          |  // 1b. Single-load intra-block field still elides register pin.
          |  @noinline def singleLoadSameBlockDeref(b: Buf, i: Int): Int = {
          |    b.data(i).toInt
          |  }
          |
          |  // 2a. Two consecutive same-block derefs of distinct compressed fields
          |  // across an intervening ByteArray store: hoisting evacActive before
          |  // the NPE null guard shares 1 evacActive load across both fields.
          |  @noinline def twoSameBlockDerefsAcrossByteStore(
          |      p: PairBuf,
          |      out: Array[Byte],
          |      i: Int
          |  ): Unit = {
          |    out(0) = p.tens(i)
          |    out(1) = p.ones(i)
          |  }
          |
          |  // 2b. Explicit null check (`if (p.opt != null)`) must keep evacActive
          |  // lazy inside the non-null branch (zero evacActive load when null).
          |  @noinline def explicitNullCheckLazyEvac(p: PairBuf, i: Int): Int = {
          |    val arr = p.opt
          |    if (arr != null) arr(i).toInt else -1
          |  }
          |
          |  // 3a. Forward-diamond mutable field phi merge (`if (grow) b.data = ...; b.data(len) = x`):
          |  // Pred 0 caches pre-branch load, Pred 1 caches freshly stored array ->
          |  // merge block synthesizes a phi param and emits 1 LVB total (0 in merge).
          |  @noinline def appendDiamondPhi(b: Buf, x: Byte): Unit = {
          |    if (b.len == b.data.length) {
          |      b.data = growBytes(b.data, b.data.length * 2)
          |    }
          |    b.data(b.len) = x
          |    b.len += 1
          |  }
          |
          |  // 3b. Negative control (JMM DCL): @volatile double-checked locking must
          |  // NEVER cache or phi-merge @volatile reads.
          |  @noinline def volatileDclNoMerge(box: DclBox): Buf = {
          |    if (box.vol == null) {
          |      box.synchronized {
          |        if (box.vol == null) {
          |          box.vol = makeBuf(8)
          |        }
          |      }
          |    }
          |    box.vol
          |  }
          |
          |  // 3c. Negative control: call after Fieldstore on one branch clears
          |  // knownMutableFields, forbidding diamond phi synthesis (must emit 2 LVBs).
          |  @noinline def diamondCallAfterStoreNoPhi(box: DclBox, cond: Boolean): Int = {
          |    val a = box.cur.len
          |    if (cond) {
          |      box.cur = makeBuf(4)
          |      sideEffect()
          |    }
          |    a + box.cur.len
          |  }
          |
          |  // 3d. Negative control: strict final-field Acquire fence before mutable
          |  // field load in merge block must invalidate mutable phi synthesis.
          |  @noinline def diamondStrictFinalFenceNoPhi(box: DclBox, cond: Boolean): Int = {
          |    val a = box.cur.len
          |    if (cond) {
          |      box.cur = makeBuf(4)
          |    }
          |    val f = box.finalRef.len
          |    a + f + box.cur.len
          |  }
          |
          |  // 3e. Negative control: loop header must never synthesize a field phi
          |  // across a backedge that mutates the field (prime preheader cache so the
          |  // test fails if loop-header rejection is removed).
          |  @noinline def loopMutatingFieldNoPhi(box: DclBox, n: Int): Int = {
          |    var i = 0
          |    var sum = box.cur.len
          |    while (i < n) {
          |      sum += box.cur.len
          |      box.cur = makeBuf(i + 1)
          |      i += 1
          |    }
          |    sum
          |  }
          |
          |  def main(args: Array[String]): Unit = {
          |    val b = new Buf(new Array[Byte](4), 0)
          |    val p = new PairBuf(new Array[Byte](16), new Array[Byte](16), if (args.isEmpty) null else new Array[Byte](8))
          |    val box = new DclBox(b, makeBuf(2))
          |    appendDiamondPhi(b, 42.toByte)
          |    twoSameBlockDerefsAcrossByteStore(p, b.data, args.length)
          |    println(multiLoadSameBlockDeref(p, 0, 1))
          |    println(singleLoadSameBlockDeref(b, 0))
          |    println(explicitNullCheckLazyEvac(p, 0))
          |    println(volatileDclNoMerge(box).len)
          |    println(diamondCallAfterStoreNoPhi(box, args.nonEmpty))
          |    println(diamondStrictFinalFenceNoPhi(box, args.nonEmpty))
          |    println(loopMutatingFieldNoPhi(box, args.length))
          |  }
          |}""".stripMargin
    )

    val EvacIdx = HelixBarriers.GCHelixStateEvacIdx.value
    def countStateFieldLoads(insts: Seq[nir.Inst], fieldIdx: Int): Int = {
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
            if HelixBarriers
              .externName(g)
              .contains("scalanative_GC_helix_state") && idx == fieldIdx =>
          n
      }.toSet
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Load(_, nir.Val.Local(id, _), _, _, _),
              _
            ) =>
          ptrIds.contains(id)
        case _ => false
      }
    }
    def countLoadBarriers(insts: Seq[nir.Inst]): Int =
      insts.count {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _) =>
          HelixBarriers
            .externName(g)
            .exists(_.startsWith("scalanative_GC_helix_load_barrier"))
        case _ => false
      }
    def hasPinRefReg(insts: Seq[nir.Inst]): Boolean =
      insts.exists {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _) =>
          HelixBarriers
            .externName(g)
            .exists(_.startsWith("scalanative_GC_helix_pin_ref_reg"))
        case _ => false
      }

    val bufTy = nir.Type.Ref(nir.Global.Top("Buf"))
    val pairBufTy = nir.Type.Ref(nir.Global.Top("PairBuf"))
    val dclBoxTy = nir.Type.Ref(nir.Global.Top("DclBox"))
    val byteArrTy = nir.Type.Array(nir.Type.Byte)

    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) { defns =>
      // 1a. Multi-load intra-block field must pin first decode and coalesce to 1 LVB
      val multiInsts = mainMethod(
        defns,
        "multiLoadSameBlockDeref",
        Seq(pairBufTy, nir.Type.Int, nir.Type.Int, nir.Type.Int)
      )
      assertEquals(
        "multiLoadSameBlockDeref must coalesce duplicate field loads to 1 LVB",
        1,
        countLoadBarriers(multiInsts)
      )
      assertTrue(
        "multiLoadSameBlockDeref must pin cached multi-load decode",
        hasPinRefReg(multiInsts)
      )

      // 1b. Single-load intra-block field still elides register pin
      val singleInsts = mainMethod(
        defns,
        "singleLoadSameBlockDeref",
        Seq(bufTy, nir.Type.Int, nir.Type.Int)
      )
      assertFalse(
        "singleLoadSameBlockDeref must keep intra-block pin elision",
        hasPinRefReg(singleInsts)
      )

      // 2a. Two same-block derefs across ByteArray store share 1 hoisted evacActive load
      val twoDerefInsts = mainMethod(
        defns,
        "twoSameBlockDerefsAcrossByteStore",
        Seq(pairBufTy, byteArrTy, nir.Type.Int, nir.Type.Unit)
      )
      assertEquals(
        "twoSameBlockDerefsAcrossByteStore must hoist evacActive and emit only 1 evacActive load",
        1,
        countStateFieldLoads(twoDerefInsts, EvacIdx)
      )
      assertEquals(
        "twoSameBlockDerefsAcrossByteStore still protects both distinct loads with 2 LVBs",
        2,
        countLoadBarriers(twoDerefInsts)
      )

      // 2b. Explicit null check (`if (p.opt != null)`) keeps evacActive after the `enc == 0` branch
      val optInsts = mainMethod(
        defns,
        "explicitNullCheckLazyEvac",
        Seq(pairBufTy, nir.Type.Int, nir.Type.Int)
      )
      val firstZeroBranchIdx = optInsts.indexWhere {
        case nir.Inst.If(_, _, _) => true
        case _                    => false
      }
      val firstEvacElemIdx = optInsts.indexWhere {
        case nir.Inst.Let(
              _,
              nir.Op.Elem(
                _,
                nir.Val.Global(g: nir.Global.Member, _),
                Seq(_, nir.Val.Int(idx))
              ),
              _
            )
            if HelixBarriers
              .externName(g)
              .contains("scalanative_GC_helix_state") && idx == EvacIdx =>
          true
        case _ => false
      }
      assertTrue(
        "explicitNullCheckLazyEvac must keep evacActive load after null branch",
        firstZeroBranchIdx >= 0 && firstEvacElemIdx > firstZeroBranchIdx
      )

      // 3a. Forward-diamond mutable field phi merge eliminates merge-block reload & LVB
      val appendInsts = mainMethod(
        defns,
        "appendDiamondPhi",
        Seq(bufTy, nir.Type.Byte, nir.Type.Unit)
      )
      assertEquals(
        "appendDiamondPhi must coalesce grow-branch and merge-block loads via phi to 1 LVB",
        1,
        countLoadBarriers(appendInsts)
      )

      // 3b. Volatile DCL must never coalesce or phi-merge @volatile reads
      val dclInsts = mainMethod(
        defns,
        "volatileDclNoMerge",
        Seq(dclBoxTy, bufTy)
      )
      assertTrue(
        "volatileDclNoMerge must preserve all @volatile reads (at least 3 LVBs)",
        countLoadBarriers(dclInsts) >= 3
      )

      // 3c. Call after Fieldstore on one branch disables diamond phi synthesis
      val callAfterStoreInsts = mainMethod(
        defns,
        "diamondCallAfterStoreNoPhi",
        Seq(dclBoxTy, nir.Type.Bool, nir.Type.Int)
      )
      assertEquals(
        "diamondCallAfterStoreNoPhi must emit 2 LVBs (no phi across post-store call)",
        2,
        countLoadBarriers(callAfterStoreInsts)
      )

      // 3e. Loop header must never synthesize field phi across backedge
      val loopInsts = mainMethod(
        defns,
        "loopMutatingFieldNoPhi",
        Seq(dclBoxTy, nir.Type.Int, nir.Type.Int)
      )
      assertTrue(
        "loopMutatingFieldNoPhi must emit preheader LVB and reload box.cur inside the loop (>= 2 LVBs)",
        countLoadBarriers(loopInsts) >= 2
      )
    }

    // 3d. Strict final-field Acquire fence before mutable read in merge block
    // must block mutable field phi synthesis so the post-fence read reloads.
    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withSemanticsConfig(
          _.withFinalFields(build.JVMMemoryModelCompliance.Strict)
        )
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) { defns =>
      val strictInsts = mainMethod(
        defns,
        "diamondStrictFinalFenceNoPhi",
        Seq(dclBoxTy, nir.Type.Bool, nir.Type.Int)
      )
      assertEquals(
        "diamondStrictFinalFenceNoPhi must not synthesize mutable phi past strict final Acquire fence (3 LVBs: cur, finalRef, cur)",
        3,
        countLoadBarriers(strictInsts)
      )
    }

    // Wide-ref parity: diamond field phi merge & strict final fence invalidation
    lowered(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withSemanticsConfig(
          _.withFinalFields(build.JVMMemoryModelCompliance.Strict)
        )
        .withGarbageCollectorConfig(_.withCompressedReferences(false))
    ) { defns =>
      val wideAppendInsts = mainMethod(
        defns,
        "appendDiamondPhi",
        Seq(bufTy, nir.Type.Byte, nir.Type.Unit)
      )
      assertEquals(
        "Wide-ref appendDiamondPhi must coalesce grow-branch and merge-block loads via phi to 1 LVB",
        1,
        countLoadBarriers(wideAppendInsts)
      )
      val wideStrictInsts = mainMethod(
        defns,
        "diamondStrictFinalFenceNoPhi",
        Seq(dclBoxTy, nir.Type.Bool, nir.Type.Int)
      )
      assertEquals(
        "Wide-ref diamondStrictFinalFenceNoPhi must not synthesize mutable phi past strict final Acquire fence (3 LVBs)",
        3,
        countLoadBarriers(wideStrictInsts)
      )
    }
  }

  @Test def helixLoopVersioningDualGateRawCopyFieldEqDiamondPinAndAffineRce()
      : Unit = {
    import scala.concurrent.Await
    import scala.concurrent.duration._
    import scala.scalanative.build.BuildThreads.Implicits.global

    val sources = Map(
      "Main.scala" ->
        """|final class LoopEntry(val key: AnyRef, val v: Int, val alt: Int)
           |final class LoopHolder(val left: LoopEntry, val right: LoopEntry)
           |
           |object PureLeaf {
           |  @noinline def mix(x: Int, salt: Int): Int = {
           |    val h = (x ^ salt) * 0x9e3779b9
           |    h ^ (h >>> 16)
           |  }
           |}
           |
           |object Main {
           |  @noinline def copyRefs(src: Array[AnyRef], dst: Array[AnyRef], n: Int): Int = {
           |    var i = 0
           |    while (i < n) {
           |      dst(i) = src(i)
           |      i += 1
           |    }
           |    n
           |  }
           |
           |  @noinline def shiftedCopyRefs(src: Array[AnyRef], dst: Array[AnyRef], limit: Int): Int = {
           |    var i = 0
           |    while (i < limit) {
           |      dst(i + 1) = src(i)
           |      i += 1
           |    }
           |    limit
           |  }
           |
           |  @noinline def searchFieldKey(arr: Array[LoopEntry], target: AnyRef, n: Int): Int = {
           |    var hits = 0
           |    var i = 0
           |    while (i < n) {
           |      val e = arr(i)
           |      if (e.key eq target) hits += e.v
           |      i += 1
           |    }
           |    hits
           |  }
           |
           |  @noinline def searchArrayRef(arr: Array[AnyRef], target: AnyRef, n: Int): Int = {
           |    var i = 0
           |    while (i < n) {
           |      if (arr(i) eq target) return i
           |      i += 1
           |    }
           |    -1
           |  }
           |
           |  @noinline def mapRefToPrimLeafCall(src: Array[LoopEntry], dst: Array[Int], salt: Int, n: Int): Int = {
           |    var i = 0
           |    while (i < n) {
           |      dst(i) = PureLeaf.mix(src(i).v, salt)
           |      i += 1
           |    }
           |    dst(0)
           |  }
           |
           |  @noinline def loopCarriedRefRetainsPin(arr: Array[LoopEntry], n: Int): LoopEntry = {
           |    var last: LoopEntry = null
           |    var i = 0
           |    while (i != n) {
           |      val cur = arr(i)
           |      if (cur.v > 0) last = cur
           |      i += 1
           |    }
           |    last
           |  }
           |
           |  @noinline def diamondIneClusterPinElide(arr: Array[LoopHolder], n: Int): Int = {
           |    var acc = 0
           |    var i = 0
           |    while (i != n) {
           |      val h = arr(i)
           |      val chosen = if ((i & 1) == 0) h.left else h.right
           |      acc += chosen.v
           |      i += 1
           |    }
           |    acc
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val k = "k"
           |    val e1 = new LoopEntry(k, 3, 5)
           |    val e2 = new LoopEntry("m", 7, 11)
           |    val entries = Array(e1, e2)
           |    val holders = Array(new LoopHolder(e1, e2), new LoopHolder(e2, e1))
           |    val src = Array[AnyRef](k, "m", k)
           |    val dst = new Array[AnyRef](4)
           |    val idst = new Array[Int](2)
           |    println(
           |      copyRefs(src, dst, 3) +
           |        shiftedCopyRefs(src, dst, 2) +
           |        searchFieldKey(entries, k, 2) +
           |        searchArrayRef(src, k, 3) +
           |        mapRefToPrimLeafCall(entries, idst, 9, 2) +
           |        diamondIneClusterPinElide(holders, 2) +
           |        (if (loopCarriedRefRetainsPin(entries, 2) != null) 1 else 0)
           |    )
           |  }
           |}
           |""".stripMargin
    )

    def findDefn(defns: Seq[nir.Defn], methodName: String): nir.Defn.Define =
      defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name.top == nir.Global.Top("Main$") &&
                (d.name.asInstanceOf[nir.Global.Member].sig.unmangled match {
                  case nir.Sig.Method(id, _, _) => id == methodName
                  case _                        => false
                }) =>
            d
        }
        .getOrElse(sys.error(s"missing method $methodName"))

    def countExternCalls(insts: Seq[nir.Inst], prefix: String): Int =
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          HelixBarriers.externName(n).exists(_.startsWith(prefix))
        case _ => false
      }

    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) {
      case (config, optimized) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val meta: Metadata =
          new Metadata(optimized, config, proxies)
        val origGenerated = Generate(
          build.ScalaNative.encodedMainClass(config),
          optimized.defns ++ proxies
        )
        implicit val logger: build.Logger = config.logger
        val loweredDefns =
          Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

        // 1. Dual `(evacActive | markingActive) == 0` gate + raw 32-bit slot-to-slot copy
        val copyOrig = findDefn(origGenerated, "copyRefs")
        val copyLow = findDefn(loweredDefns, "copyRefs")
        val hasDualMaskGate = copyLow.insts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Bin(
                  nir.Bin.And,
                  nir.Type.Int,
                  _,
                  nir.Val.Int(0x0000ffff)
                ),
                _
              ) =>
            true
          case nir.Inst.Let(
                _,
                nir.Op.Bin(nir.Bin.Or, nir.Type.Byte, _, _),
                _
              ) =>
            true
          case _ => false
        }
        assertTrue(
          "copyRefs must emit dual (evacActive | markingActive) == 0 gate",
          hasDualMaskGate
        )
        val rawArrLoads = copyLow.insts.collect {
          case nir.Inst.Let(
                id,
                nir.Op.Load(
                  nir.Type.Int,
                  _,
                  Some(nir.MemoryOrder.Unordered),
                  nir.MemoryAccess.ArrayElement,
                  _
                ),
                _
              ) =>
            id
        }.toSet
        val hasDirectRawStore = copyLow.insts.exists {
          case nir.Inst.Let(
                _,
                nir.Op.Store(
                  nir.Type.Int,
                  _,
                  nir.Val.Local(vId, nir.Type.Int),
                  Some(nir.MemoryOrder.Unordered),
                  nir.MemoryAccess.ArrayElement,
                  _
                ),
                _
              ) =>
            rawArrLoads.contains(vId)
          case _ => false
        }
        assertTrue(
          "copyRefs fast strip must copy raw 32-bit compressed i32 directly from src slot to dst slot without 64-bit decode/re-encode",
          hasDirectRawStore
        )
        assertEquals(
          "copyRefs must emit SATB pre-write barrier ONLY in cold slow loop (exactly 1 SATB call)",
          1,
          countExternCalls(copyLow.insts, "scalanative_GC_helix_satb_barrier")
        )

        // Negative verifier gate on copyRefs: inverting the dual gate routes active
        // evacuation/marking into raw 32-bit copy & SATB-elided store and MUST fail V2 or V3.
        val maskIds = copyLow.insts.collect {
          case nir.Inst.Let(
                id,
                nir.Op.Bin(
                  nir.Bin.And,
                  nir.Type.Int,
                  _,
                  nir.Val.Int(0x0000ffff)
                ),
                _
              ) =>
            id
          case nir.Inst.Let(
                id,
                nir.Op.Bin(nir.Bin.Or, nir.Type.Byte, _, _),
                _
              ) =>
            id
        }.toSet
        val dualCondIds = copyLow.insts.collect {
          case nir.Inst.Let(
                id,
                nir.Op.Comp(
                  nir.Comp.Ine,
                  nir.Type.Int | nir.Type.Byte,
                  nir.Val.Local(mid, _),
                  nir.Val.Int(0) | nir.Val.Byte(0)
                ),
                _
              ) if maskIds.contains(mid) =>
            id
        }.toSet
        assertTrue(
          "copyRefs must emit dual (evacActive | markingActive) gate",
          dualCondIds.nonEmpty
        )
        var flipped = false
        val mutatedCopyInsts = copyLow.insts.map {
          case br @ nir.Inst.If(nir.Val.Local(cid, _), thenp, elsep)
              if !flipped && dualCondIds.contains(cid) =>
            flipped = true
            nir.Inst.If(nir.Val.Local(cid, nir.Type.Bool), elsep, thenp)(
              br.pos
            )
          case other => other
        }
        assertTrue("Must flip dual gate branch in copyRefs", flipped)
        try {
          HelixBarrierVerifier.verify(
            copyLow,
            copyOrig.insts,
            mutatedCopyInsts
          )
          fail(
            "Inverted dual (evacActive | markingActive) gate on copyRefs must fail HelixBarrierVerifier"
          )
        } catch {
          case ex: HelixBarrierVerificationException =>
            assertTrue(
              s"Expected V2 or V3 rejection on inverted dual gate, got ${ex.rule}",
              ex.rule == "V2" || ex.rule == "V3"
            )
        }

        // 2. Uniform positive affine offset `dst(i + 1) = src(i)` 64-bit widened RCE
        val shiftLow = findDefn(loweredDefns, "shiftedCopyRefs")
        assertTrue(
          "shiftedCopyRefs must emit 64-bit widened +1L affine RCE bound check before fast strip",
          shiftLow.insts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op.Bin(nir.Bin.Iadd, nir.Type.Long, _, nir.Val.Long(1L)),
                  _
                ) =>
              true
            case _ => false
          }
        )

        // 3. Fieldload raw 32-bit compressed direct comparison (`e.key eq target`)
        val searchLow = findDefn(loweredDefns, "searchFieldKey")
        assertEquals(
          "searchFieldKey must emit LVB calls ONLY in the cold slow loop (2 loads: arr(i) and e.key), 0 in fast strip",
          2,
          countExternCalls(searchLow.insts, "scalanative_GC_helix_load_barrier")
        )
        val arrSearchOrig = findDefn(origGenerated, "searchArrayRef")
        val arrSearchLow = findDefn(loweredDefns, "searchArrayRef")
        val evacByteLoadIds = arrSearchLow.insts.collect {
          case nir.Inst.Let(id, nir.Op.Load(nir.Type.Byte, _, _, _, _), _) => id
        }.toSet
        val evacCondIds = arrSearchLow.insts.collect {
          case nir.Inst.Let(
                id,
                nir.Op.Comp(
                  nir.Comp.Ine,
                  nir.Type.Byte,
                  nir.Val.Local(lid, _),
                  nir.Val.Byte(0)
                ),
                _
              ) if evacByteLoadIds.contains(lid) =>
            id
        }.toSet
        assertTrue(
          "searchArrayRef must emit evacActive byte gate",
          evacCondIds.nonEmpty
        )
        var flippedSearchGate = false
        val mutatedSearchInsts = arrSearchLow.insts.map {
          case br @ nir.Inst.If(nir.Val.Local(cid, _), thenp, elsep)
              if !flippedSearchGate && evacCondIds.contains(cid) =>
            flippedSearchGate = true
            nir.Inst.If(nir.Val.Local(cid, nir.Type.Bool), elsep, thenp)(
              br.pos
            )
          case other => other
        }
        assertTrue(
          "Must flip evacActive gate branch in searchArrayRef",
          flippedSearchGate
        )
        try {
          HelixBarrierVerifier.verify(
            arrSearchLow,
            arrSearchOrig.insts,
            mutatedSearchInsts
          )
          fail(
            "Inverted evacActive gate on raw compressed searchArrayRef comparison must fail HelixBarrierVerifier"
          )
        } catch {
          case ex: HelixBarrierVerificationException =>
            assertEquals("V2", ex.rule)
        }

        // 4. Primitive store + SafepointFreeCallee uses evac-only gate (no 0x0000ffff marking gate, 0 SATB)
        val mapLow = findDefn(loweredDefns, "mapRefToPrimLeafCall")
        assertEquals(
          "mapRefToPrimLeafCall primitive write loop must emit 0 SATB barriers",
          0,
          countExternCalls(mapLow.insts, "scalanative_GC_helix_satb_barrier")
        )
        assertFalse(
          "mapRefToPrimLeafCall primitive write loop must use evacActive-only gate rather than dual marking gate",
          mapLow.insts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op
                    .Bin(nir.Bin.And, nir.Type.Int, _, nir.Val.Int(0x0000ffff)),
                  _
                ) =>
              true
            case _ => false
          }
        )
        assertEquals(
          "mapRefToPrimLeafCall must emit LVB only in cold slow loop (1 load: src(i))",
          1,
          countExternCalls(mapLow.insts, "scalanative_GC_helix_load_barrier")
        )

        // 5. `!=` counted exit + intra-cluster `if/else` diamond pin elision
        val diamondLow = findDefn(loweredDefns, "diamondIneClusterPinElide")
        assertTrue(
          "diamondIneClusterPinElide (`while (i != n)`) must strip-mine by CountedStripElements (1024L)",
          diamondLow.insts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op.Comp(
                    nir.Comp.Sgt,
                    nir.Type.Long,
                    _,
                    nir.Val.Long(1024L)
                  ),
                  _
                ) =>
              true
            case _ => false
          }
        )
        assertEquals(
          "diamondIneClusterPinElide must emit LVB only for the 3 cold slow-loop loads (arr(i), h.left, h.right) and 0 LVBs in fast strip",
          3,
          countExternCalls(
            diamondLow.insts,
            "scalanative_GC_helix_load_barrier"
          )
        )
        assertEquals(
          "diamondIneClusterPinElide intra-cluster multi-block diamond must elide all 3 cross-block pin_ref_reg calls in fast strip (retaining only the 3 cold slow-loop pins instead of 6)",
          3,
          countExternCalls(
            diamondLow.insts,
            "scalanative_GC_helix_pin_ref_reg"
          )
        )
        val carriedLow = findDefn(loweredDefns, "loopCarriedRefRetainsPin")
        assertTrue(
          "loopCarriedRefRetainsPin escaping fastHeaderId across strip safepoint MUST retain pin_ref_reg in both fast and slow loops (>= 2 pins)",
          countExternCalls(
            carriedLow.insts,
            "scalanative_GC_helix_pin_ref_reg"
          ) >= 2
        )
    }
  }

  @Test def helixLoopVersioningWave2SunkDecodeHoistedCardBiasGeneralizedCountedRceAndVerifier()
      : Unit = {
    import scala.concurrent.Await
    import scala.concurrent.ExecutionContext.Implicits.global
    import scala.concurrent.duration._

    val sources = Map(
      "Main.scala" ->
        """|final class W2Node(val key: AnyRef, val v: Int)
           |
           |object Main {
           |  @noinline def searchAndReturnRef(arr: Array[W2Node], sentinel: W2Node, n: Int): W2Node = {
           |    var i = 0
           |    while (i < n) {
           |      val e = arr(i)
           |      if (e ne sentinel) return e
           |      i += 1
           |    }
           |    null
           |  }
           |
           |  @noinline def sparseNonNullScan(arr: Array[W2Node], n: Int): Int = {
           |    var sum = 0
           |    var i = 0
           |    while (i < n) {
           |      val e = arr(i)
           |      if (e != null) sum += e.v
           |      i += 1
           |    }
           |    sum
           |  }
           |
           |  @noinline def multiStoreHoistedCardBias(
           |      src: Array[AnyRef],
           |      dst1: Array[AnyRef],
           |      dst2: Array[AnyRef],
           |      hi: Int
           |  ): Int = {
           |    var i = 0
           |    while (i <= hi) {
           |      val v = src(i)
           |      dst1(i) = v
           |      dst2(i) = v
           |      i += 1
           |    }
           |    hi
           |  }
           |
           |  @noinline def reverseShiftRefs(arr: Array[AnyRef], hi: Int, lo: Int): Int = {
           |    var i = hi
           |    while (i >= lo) {
           |      arr(i) = arr(i - 1)
           |      i -= 1
           |    }
           |    lo
           |  }
           |
           |  @noinline def stride2FlatKvProbe(table: Array[AnyRef], key: AnyRef, len: Int): AnyRef = {
           |    var i = 0
           |    while (i < len) {
           |      if (table(i) eq key) return table(i + 1)
           |      i += 2
           |    }
           |    null
           |  }
           |
           |  @noinline def negativeStartPositiveOffsetAsc(arr: Array[AnyRef], limit: Int): Int = {
           |    var cnt = 0
           |    var i = -1
           |    while (i < limit) {
           |      if (arr(i + 1) != null) cnt += 1
           |      i += 1
           |    }
           |    cnt
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val n1 = new W2Node("a", 10)
           |    val n2 = new W2Node("b", 20)
           |    val nodes = Array[W2Node](null, n1, null, n2)
           |    val refs = Array[AnyRef]("a", "b", "c", "d")
           |    val dst1 = new Array[AnyRef](4)
           |    val dst2 = new Array[AnyRef](4)
           |    val found = searchAndReturnRef(nodes, n2, nodes.length)
           |    val sum = sparseNonNullScan(nodes, nodes.length)
           |    val copied = multiStoreHoistedCardBias(refs, dst1, dst2, 3)
           |    val rev = reverseShiftRefs(dst1, 3, 1)
           |    val kv = stride2FlatKvProbe(refs, "c", refs.length)
           |    val negCnt = negativeStartPositiveOffsetAsc(refs, 3)
           |    println(s"${found != null},$sum,$copied,$rev,$kv,$negCnt")
           |  }
           |}
           |""".stripMargin
    )

    def findDefn(defns: Seq[nir.Defn], methodName: String): nir.Defn.Define =
      defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name.top == nir.Global.Top("Main$") &&
                (d.name.asInstanceOf[nir.Global.Member].sig.unmangled match {
                  case nir.Sig.Method(id, _, _) => id == methodName
                  case _                        => false
                }) =>
            d
        }
        .getOrElse(sys.error(s"missing method $methodName"))

    def assertStrictSsaDominance(defn: nir.Defn.Define, label: String): Unit = {
      val cfg = scala.scalanative.nir.ControlFlow.Graph(defn.insts)
      val blocks = cfg.all
      val entry = cfg.entry
      val dom = scala.collection.mutable.Map.empty[nir.Local, Set[nir.Local]]
      val allIds = blocks.map(_.id).toSet
      blocks.foreach { b =>
        dom(b.id) = if (b == entry) Set(b.id) else allIds
      }
      var changed = true
      while (changed) {
        changed = false
        blocks.foreach { b =>
          if (b != entry) {
            val preds = b.inEdges.map(_.from.id)
            val next =
              if (preds.isEmpty) Set(b.id)
              else preds.map(dom).reduce(_ intersect _) + b.id
            if (next != dom(b.id)) {
              dom(b.id) = next
              changed = true
            }
          }
        }
      }
      val defBlock =
        scala.collection.mutable.Map.empty[nir.Local, (nir.Local, Int)]
      blocks.foreach { b =>
        b.params.foreach(p => defBlock(p.id) = (b.id, -1))
        b.insts.zipWithIndex.foreach {
          case (nir.Inst.Let(id, _, _), idx) => defBlock(id) = (b.id, idx)
          case _                             => ()
        }
      }
      blocks.foreach { b =>
        b.insts.zipWithIndex.foreach {
          case (inst, idx) =>
            val checker = new nir.Traverse {
              override def onVal(v: nir.Val): Unit = v match {
                case nir.Val.Local(id, _) =>
                  defBlock.get(id).foreach {
                    case (dBlk, dIdx) =>
                      val dominates =
                        if (dBlk == b.id) dIdx < idx
                        else dom(b.id).contains(dBlk)
                      assertTrue(
                        s"[$label] SSA dominance violation: %${id.id} defined in ${dBlk.show}@$dIdx used in ${b.id.show}@$idx (${inst.show})",
                        dominates
                      )
                  }
                case _ => super.onVal(v)
              }
              override def onInst(i: nir.Inst): Unit = i match {
                case _: nir.Inst.Label           => ()
                case nir.Inst.Let(_, op, unwind) => onOp(op); onNext(unwind)
                case other                       => super.onInst(other)
              }
            }
            checker.onInst(inst)
        }
      }
    }

    def countStateFieldGeps(insts: Seq[nir.Inst], fieldIdx: Int): Int =
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Elem(_, nir.Val.Global(g, _), Seq(_, nir.Val.Int(idx))),
              _
            ) if g == Lower.GCHelixStateName && idx == fieldIdx =>
          true
        case _ => false
      }

    def countExternCallsPrefix(insts: Seq[nir.Inst], prefix: String): Int =
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          HelixBarriers.externName(n).exists(_.startsWith(prefix))
        case _ => false
      }

    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) {
      case (config, optimized) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val meta: Metadata =
          new Metadata(optimized, config, proxies)
        val origGenerated = Generate(
          build.ScalaNative.encodedMainClass(config),
          optimized.defns ++ proxies
        )
        implicit val logger: build.Logger = config.logger
        val loweredDefns =
          Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

        // 1. Wave-2 Pillar 1a: `searchAndReturnRef` sinks compressed decode out of hot miss loop
        //    onto the dominated hit trampoline while keeping nullable-target safety (Counterexample 8a).
        val searchOrig = findDefn(origGenerated, "searchAndReturnRef")
        val searchLow = findDefn(loweredDefns, "searchAndReturnRef")
        assertStrictSsaDominance(searchLow, "searchAndReturnRef")
        assertEquals(
          "searchAndReturnRef must emit LVB only in cold slow loop (1 load: arr(i))",
          1,
          countExternCallsPrefix(
            searchLow.insts,
            "scalanative_GC_helix_load_barrier"
          )
        )
        assertEquals(
          "searchAndReturnRef must access heapDecodeBase ONLY in fastSetupL pre-encode + fast hit trampoline decode + cold slow loop (3 total, 0 in hot fast loop)",
          3,
          countStateFieldGeps(
            searchLow.insts,
            HelixBarriers.GCHelixStateHeapDecodeBaseIdx.value
          )
        )
        assertEquals(
          "searchAndReturnRef with nullable target must use nullable pin_ref_reg (not pin_ref_reg_nonnull)",
          0,
          countExternCallsPrefix(
            searchLow.insts,
            "scalanative_GC_helix_pin_ref_reg_nonnull"
          )
        )

        // 2. Wave-2 Pillar 1b: `sparseNonNullScan` (`if (e != null) sum += e.v`) sinks non-null decode
        //    onto the non-zero branch AND propagates `nullGuardedVals` to elide redundant NPE checks.
        val sparseOrig = findDefn(origGenerated, "sparseNonNullScan")
        val sparseLow = findDefn(loweredDefns, "sparseNonNullScan")
        assertStrictSsaDominance(sparseLow, "sparseNonNullScan")
        assertEquals(
          "sparseNonNullScan must decode compressed ref only in fast hit trampoline + slow loop (2 heapDecodeBase GEPs)",
          2,
          countStateFieldGeps(
            sparseLow.insts,
            HelixBarriers.GCHelixStateHeapDecodeBaseIdx.value
          )
        )
        val sparseNpeCalls = sparseLow.insts.count {
          case nir.Inst.Let(
                _,
                nir.Op.Call(_, nir.Val.Global(g, _), _),
                _
              ) =>
            g == Lower.throwNullPointer
          case _ => false
        }
        assertTrue(
          s"sparseNonNullScan must elide redundant throwNullPointer on sunk-decoded e.v (only outer arr check(s) remain, <= 2): got $sparseNpeCalls",
          sparseNpeCalls <= 2
        )

        // 3. Wave-2 Pillar 2 + Inclusive `<=`: `multiStoreHoistedCardBias` hoists `cardTableBias`
        //    once into `fastSetupL` for both `dst1(i)` and `dst2(i)` across the entire 1024-elem strip!
        val multiOrig = findDefn(origGenerated, "multiStoreHoistedCardBias")
        val multiLow = findDefn(loweredDefns, "multiStoreHoistedCardBias")
        assertStrictSsaDominance(multiLow, "multiStoreHoistedCardBias")
        assertTrue(
          "multiStoreHoistedCardBias (`while (i <= hi)`) must emit Int.MaxValue - 1 (2147483646) inclusive overflow guard",
          multiLow.insts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op.Comp(
                    nir.Comp.Sle,
                    nir.Type.Int,
                    _,
                    nir.Val.Int(2147483646)
                  ),
                  _
                ) =>
              true
            case _ => false
          }
        )
        assertEquals(
          "multiStoreHoistedCardBias must hoist cardTableBias out of fast loop body (1 load in fastSetupL + 1 in slow loop = 2 total)",
          2,
          countStateFieldGeps(
            multiLow.insts,
            HelixBarriers.GCHelixStateCardTableBiasIdx.value
          )
        )

        // 4. Wave-2 Pillar 3a: Descending `while (i >= lo) { arr(i) = arr(i - 1); i -= 1 }`
        val revLow = findDefn(loweredDefns, "reverseShiftRefs")
        assertStrictSsaDominance(revLow, "reverseShiftRefs")
        assertTrue(
          "reverseShiftRefs (`while (i >= lo)`) must emit Int.MinValue (-2147483648) underflow guard",
          revLow.insts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op.Comp(
                    nir.Comp.Ine,
                    nir.Type.Int,
                    _,
                    nir.Val.Int(Int.MinValue)
                  ),
                  _
                ) =>
              true
            case _ => false
          }
        )
        assertTrue(
          "reverseShiftRefs (`arr(i - 1)`) must emit signed -1L 64-bit interval RCE bound check",
          revLow.insts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op.Bin(
                    nir.Bin.Iadd,
                    nir.Type.Long,
                    _,
                    nir.Val.Long(-1L)
                  ),
                  _
                ) =>
              true
            case _ => false
          }
        )

        // 5. Wave-2 Pillar 3b: Positive stride `i += 2` flat KV probe (`1024 * 2 = 2048L` strip span)
        val stride2Low = findDefn(loweredDefns, "stride2FlatKvProbe")
        assertStrictSsaDominance(stride2Low, "stride2FlatKvProbe")
        assertTrue(
          "stride2FlatKvProbe (`i += 2`) must strip-mine with span cap 2048L (1024 * 2)",
          stride2Low.insts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op.Comp(
                    nir.Comp.Sgt,
                    nir.Type.Long,
                    _,
                    nir.Val.Long(2048L)
                  ),
                  _
                ) =>
              true
            case _ => false
          }
        )

        // 6. Negative Verifier Gate V4: Stale `cardTableBias` reused across a GC safepoint MUST fail V4!
        val gcYieldSym = nir.Global.Member(
          nir.Global.Top("__extern"),
          nir.Sig.Extern("scalanative_GC_yield")
        )
        val gcYieldVal =
          nir.Val.Global(gcYieldSym, nir.Type.Ptr)
        val gcYieldSig = nir.Type.Function(Nil, nir.Type.Unit)
        val freshV4 = nir.Fresh(multiLow.insts)
        val cardBiasGepIds = multiLow.insts.collect {
          case nir.Inst.Let(
                id,
                nir.Op.Elem(
                  _,
                  nir.Val.Global(g, _),
                  Seq(_, nir.Val.Int(idx))
                ),
                _
              )
              if g == Lower.GCHelixStateName &&
                idx == HelixBarriers.GCHelixStateCardTableBiasIdx.value =>
            id
        }.toSet
        var injectedStaleCardSafepoint = false
        val staleCardInsts = multiLow.insts.flatMap {
          case ld @ nir.Inst.Let(
                _,
                nir.Op.Load(nir.Type.Ptr, nir.Val.Local(gepId, _), _, _, _),
                _
              )
              if !injectedStaleCardSafepoint && cardBiasGepIds.contains(
                gepId
              ) =>
            injectedStaleCardSafepoint = true
            implicit val pos: nir.SourcePosition = ld.pos
            implicit val scopeId: nir.ScopeId = ld.scopeId
            val b = new nir.InstructionBuilder()(freshV4)
            b += ld
            b.call(gcYieldSig, gcYieldVal, Nil, nir.Next.None)
            val packed = b.load(
              nir.Type.Int,
              nir.Val.Global(Lower.GCHelixStateName, nir.Type.Ptr),
              nir.Next.None
            )
            val masked = b.bin(
              nir.Bin.And,
              nir.Type.Int,
              packed,
              nir.Val.Int(0x0000ffff),
              nir.Next.None
            )
            val isSlow = b.comp(
              nir.Comp.Ine,
              nir.Type.Int,
              masked,
              nir.Val.Int(0),
              nir.Next.None
            )
            val abortL = freshV4()
            val contL = freshV4()
            b.branch(isSlow, nir.Next(abortL), nir.Next(contL))
            b.label(abortL)
            b.unreachable(nir.Next.None)
            b.label(contL)
            b.toSeq
          case other =>
            Seq(other)
        }
        assertTrue(
          "Must inject safepoint after hoisted cardTableBias load",
          injectedStaleCardSafepoint
        )
        try {
          HelixBarrierVerifier.verify(
            multiLow,
            multiOrig.insts,
            staleCardInsts
          )
          fail(
            "Reusing hoisted cardTableBias across a GC safepoint must fail HelixBarrierVerifier V4"
          )
        } catch {
          case ex: HelixBarrierVerificationException =>
            assertEquals("V4", ex.rule)
        }

        // 7. Negative Verifier Gate V2: Sunk compressed decode across a GC safepoint MUST fail V2
        //    (even if `evacActive == 0` is re-established after the safepoint)!
        val freshV2 = nir.Fresh(sparseLow.insts)
        val heapDecGepIds = sparseLow.insts.collect {
          case nir.Inst.Let(
                id,
                nir.Op.Elem(
                  _,
                  nir.Val.Global(g, _),
                  Seq(_, nir.Val.Int(idx))
                ),
                _
              )
              if g == Lower.GCHelixStateName &&
                idx == HelixBarriers.GCHelixStateHeapDecodeBaseIdx.value =>
            id
        }.toSet
        var injectedSunkDecodeSafepoint = false
        val staleSunkDecodeInsts = sparseLow.insts.flatMap {
          case gep @ nir.Inst.Let(id, _, _)
              if !injectedSunkDecodeSafepoint && heapDecGepIds.contains(id) =>
            injectedSunkDecodeSafepoint = true
            implicit val pos: nir.SourcePosition = gep.pos
            implicit val scopeId: nir.ScopeId = gep.scopeId
            val b = new nir.InstructionBuilder()(freshV2)
            b.call(gcYieldSig, gcYieldVal, Nil, nir.Next.None)
            val packed = b.load(
              nir.Type.Int,
              nir.Val.Global(Lower.GCHelixStateName, nir.Type.Ptr),
              nir.Next.None
            )
            val masked = b.bin(
              nir.Bin.And,
              nir.Type.Int,
              packed,
              nir.Val.Int(0x0000ffff),
              nir.Next.None
            )
            val isSlow = b.comp(
              nir.Comp.Ine,
              nir.Type.Int,
              masked,
              nir.Val.Int(0),
              nir.Next.None
            )
            val abortL = freshV2()
            val contL = freshV2()
            b.branch(isSlow, nir.Next(abortL), nir.Next(contL))
            b.label(abortL)
            b.unreachable(nir.Next.None)
            b.label(contL)
            b += gep
            b.toSeq
          case other =>
            Seq(other)
        }
        assertTrue(
          "Must inject safepoint before sunk compressed decode in sparseNonNullScan",
          injectedSunkDecodeSafepoint
        )
        try {
          HelixBarrierVerifier.verify(
            sparseLow,
            sparseOrig.insts,
            staleSunkDecodeInsts
          )
          fail(
            "Sunk compressed decode across a GC safepoint must fail HelixBarrierVerifier V2"
          )
        } catch {
          case ex: HelixBarrierVerificationException =>
            assertEquals("V2", ex.rule)
        }

        // 8. Regression guard for Blocker #1 (`minOffset > 0` with negative start `i = -1`):
        //    `negativeStartPositiveOffsetAsc` (`arr(i + 1)`, `minOffset == 1`) MUST NOT emit
        //    unsigned `Comp.Ult` on `i < stripBound` (which would skip `i = -1`)!
        val negAscLow = findDefn(loweredDefns, "negativeStartPositiveOffsetAsc")
        assertStrictSsaDominance(negAscLow, "negativeStartPositiveOffsetAsc")
        assertFalse(
          "negativeStartPositiveOffsetAsc (`minOffset == 1 > 0`) must use signed Comp.Slt, never unsigned Comp.Ult",
          negAscLow.insts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op.Comp(nir.Comp.Ult, nir.Type.Int, _, _),
                  _
                ) =>
              true
            case _ => false
          }
        )

        // 9. Regression guard for Blocker #2 (sunk compressed `Int` routed through a block-parameter
        //    phi across a GC safepoint MUST STILL fail HelixBarrierVerifier V2):
        val rawArrayElemLoadIds = sparseLow.insts.collect {
          case nir.Inst.Let(
                id,
                nir.Op.Load(
                  nir.Type.Int,
                  _,
                  Some(nir.MemoryOrder.Unordered),
                  nir.MemoryAccess.ArrayElement,
                  _
                ),
                _
              ) =>
            id
        }.toSet
        val freshV2Phi = nir.Fresh(sparseLow.insts)
        var injectedPhiSunkSafepoint = false
        val phiStaleSunkInsts = sparseLow.insts.flatMap {
          case zextInst @ nir.Inst.Let(
                zId,
                nir.Op.Conv(
                  nir.Conv.Zext,
                  szTy,
                  rawEncVal @ nir.Val.Local(rawId, nir.Type.Int)
                ),
                nir.Next.None
              )
              if !injectedPhiSunkSafepoint &&
                rawArrayElemLoadIds.contains(rawId) =>
            injectedPhiSunkSafepoint = true
            implicit val pos: nir.SourcePosition = zextInst.pos
            implicit val scopeId: nir.ScopeId = zextInst.scopeId
            val b = new nir.InstructionBuilder()(freshV2Phi)
            val leftL = freshV2Phi()
            val rightL = freshV2Phi()
            val joinL = freshV2Phi()
            val phiEnc = nir.Val.Local(freshV2Phi(), nir.Type.Int)
            b.branch(
              nir.Val.True,
              nir.Next.Label(leftL, Nil),
              nir.Next.Label(rightL, Nil)
            )
            b.label(leftL)
            b.jump(nir.Next.Label(joinL, Seq(rawEncVal)))
            b.label(rightL)
            b.jump(nir.Next.Label(joinL, Seq(nir.Val.Int(0))))
            b.label(joinL, Seq(phiEnc))
            b.call(gcYieldSig, gcYieldVal, Nil, nir.Next.None)
            val packed = b.load(
              nir.Type.Int,
              nir.Val.Global(Lower.GCHelixStateName, nir.Type.Ptr),
              nir.Next.None
            )
            val masked = b.bin(
              nir.Bin.And,
              nir.Type.Int,
              packed,
              nir.Val.Int(0x0000ffff),
              nir.Next.None
            )
            val isSlow = b.comp(
              nir.Comp.Ine,
              nir.Type.Int,
              masked,
              nir.Val.Int(0),
              nir.Next.None
            )
            val abortL = freshV2Phi()
            val contL = freshV2Phi()
            b.branch(isSlow, nir.Next(abortL), nir.Next(contL))
            b.label(abortL)
            b.unreachable(nir.Next.None)
            b.label(contL)
            b.let(zId, nir.Op.Conv(nir.Conv.Zext, szTy, phiEnc), nir.Next.None)
            b.toSeq
          case other =>
            Seq(other)
        }
        assertTrue(
          "Must inject Int block-parameter phi + safepoint before compressed Zext decode",
          injectedPhiSunkSafepoint
        )
        try {
          HelixBarrierVerifier.verify(
            sparseLow,
            sparseOrig.insts,
            phiStaleSunkInsts
          )
          fail(
            "Compressed Int load routed through block-parameter phi across safepoint must fail HelixBarrierVerifier V2"
          )
        } catch {
          case ex: HelixBarrierVerificationException =>
            assertEquals("V2", ex.rule)
        }
    }
  }

  @Test def helixVerifierRejectsForbiddenInlineTlabUnderCompactHeaders()
      : Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.runtime.BlobArray
           |import scala.scalanative.unsafe._
           |final class PlainObj(val x: Int)
           |object Main {
           |  @noinline def mkPlain(x: Int): PlainObj = new PlainObj(x)
           |  @noinline def mkBlob(): BlobArray = BlobArray.alloc(16)
           |  @noinline def mkBoxPtr(): AnyRef = {
           |    val p: Ptr[Byte] = stackalloc[Byte](1)
           |    p.asInstanceOf[AnyRef]
           |  }
           |  def main(args: Array[String]): Unit = {
           |    println(mkPlain(args.length))
           |    println(mkBlob())
           |    println(mkBoxPtr())
           |  }
           |}""".stripMargin
    )
    // Under default 64-bit compact class references, `Lower.genStoreHeader`
    // emits `Val.Long(headerWord)` (Shape 2, ClassBase) or `Store(Int, ...)`
    // (Shape 3, out-of-ClassBase). Mutating `mkPlain`'s inline-TLAB header
    // store to write EITHER `BlobArray`'s ClassBase compact header word OR
    // `BoxedPtr`'s out-of-ClassBase compact header store MUST be rejected by
    // `HelixBarrierVerifier` rule V1!
    codegen(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withTargetTriple("arm64-apple-macosx11.0.0")
    ) {
      case (config, analysis, _) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        implicit val logger: build.Logger = config.logger
        val proxies =
          GenerateReflectiveProxies(analysis.dynimpls, analysis.defns)
        implicit val meta: Metadata =
          new Metadata(analysis, config, proxies)
        assertTrue(
          "Default 64-bit config must exercise compact class refs",
          meta.usesCompactClassRefs
        )
        val plainRttiName =
          nir.Global.Top("PlainObj").member(nir.Sig.Generated("type"))
        val origDefn = analysis.defns
          .collectFirst {
            case d: nir.Defn.Define if d.name.show.contains("mkPlain") => d
          }
          .getOrElse(throw new AssertionError("Missing mkPlain"))
        val loweredDefns = Lower(analysis.defns)
        val lowDefn = loweredDefns
          .collectFirst {
            case d: nir.Defn.Define if d.name == origDefn.name => d
          }
          .getOrElse(throw new AssertionError("Missing lowered mkPlain"))

        // Sanity: unmodified lowered mkPlain passes verifier.
        HelixBarrierVerifier.verify(lowDefn, origDefn.insts, lowDefn.insts)

        // Under compact class refs, `Lower.genStoreHeader` emits either Shape 2
        // (`Store(Long, ptr, Val.Long(headerWord))`) or Shape 3 (`Ptrtoint(rtti) -
        // Ptrtoint(ClassBase)` -> `Trunc(Int)` -> `Store(Int, Elem(ReferenceOffset))`).
        // Rewriting `mkPlain`'s inline-TLAB RTTI reference to EITHER `BlobArray`
        // or `BoxedPtr` MUST be rejected by `HelixBarrierVerifier` rule V1!
        for (forbidden <- Seq(nir.Rt.BlobArray.name, nir.Rt.BoxedPtr.name)) {
          val forbiddenRtti =
            nir.Val.Global(
              forbidden.member(nir.Sig.Generated("type")),
              nir.Type.Ptr
            )
          var mutatedCount = 0
          val mutated = lowDefn.insts.map {
            case inst @ nir.Inst.Let(
                  id,
                  nir.Op.Conv(
                    nir.Conv.Ptrtoint,
                    nir.Type.Long,
                    nir.Val.Global(g, _)
                  ),
                  unwind
                ) if g == plainRttiName =>
              mutatedCount += 1
              nir.Inst.Let(
                id,
                nir.Op.Conv(nir.Conv.Ptrtoint, nir.Type.Long, forbiddenRtti),
                unwind
              )(inst.pos, inst.scopeId)
            case other => other
          }
          assertTrue(
            s"Expected compact Ptrtoint(PlainObj.type) header store in mkPlain, got mutatedCount=$mutatedCount",
            mutatedCount > 0
          )
          try {
            HelixBarrierVerifier.verify(lowDefn, origDefn.insts, mutated)
            fail(
              s"Inline TLAB allocation storing ${forbidden.show} compact header MUST fail HelixBarrierVerifier V1\nLowered mkPlain:\n${lowDefn.show}"
            )
          } catch {
            case ex: HelixBarrierVerificationException =>
              assertEquals("V1", ex.rule)
          }
        }

        // Also exercise Shape 2 (`Store(Long, start, Val.Long(headerWord))` from
        // ClassBase `headerWordToClass`) by mutating the header store directly
        // to `BlobArray`'s encoded 64-bit compact header word when present.
        meta.analysis.infos
          .get(nir.Rt.BlobArray.name)
          .collect {
            case cls: linker.Class => cls
          }
          .flatMap { blobCls =>
            meta.classBase
              .offsetOf(meta.rtti(blobCls).name)
              .map(ClassReference.headerWord)
          }
          .foreach { blobHdrWord =>
            val elemBaseById = lowDefn.insts.collect {
              case nir.Inst.Let(id, nir.Op.Elem(_, base, _), _) => id -> base
            }.toMap
            var shape2Mutated = 0
            val mutatedShape2 = lowDefn.insts.map {
              case inst @ nir.Inst.Let(
                    id,
                    nir.Op.Store(nir.Type.Int, ptr, _, mem, acc, _),
                    unwind
                  ) if shape2Mutated == 0 =>
                shape2Mutated += 1
                val basePtr = ptr match {
                  case nir.Val.Local(pid, _) => elemBaseById.getOrElse(pid, ptr)
                  case other                 => other
                }
                nir.Inst.Let(
                  id,
                  nir.Op.Store(
                    nir.Type.Long,
                    basePtr,
                    nir.Val.Long(blobHdrWord),
                    mem,
                    acc
                  ),
                  unwind
                )(inst.pos, inst.scopeId)
              case other => other
            }
            assertTrue(
              "Expected to synthesize Shape 2 ClassBase header store mutation",
              shape2Mutated > 0
            )
            try {
              HelixBarrierVerifier.verify(
                lowDefn,
                origDefn.insts,
                mutatedShape2
              )
              fail(
                "Inline TLAB Shape 2 Store(Long, BlobArray headerWord) MUST fail HelixBarrierVerifier V1"
              )
            } catch {
              case ex: HelixBarrierVerificationException =>
                assertEquals("V1", ex.rule)
            }
          }
    }
  }

  @Test def helixHeapOnlyFieldsEliminateStaticTagCheckOnByteArrayFields()
      : Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |final class HeapBufHolder(var buf: Array[Byte]) {
           |  @noinline def resetBuf(next: Array[Byte]): Unit = {
           |    this.buf = next
           |  }
           |}
           |final class MixedHolder(var anyVal: AnyRef)
           |object Main {
           |  @noinline def readBufByte(h: HeapBufHolder, i: Int): Byte =
           |    h.buf(i)
           |  @noinline def writeBuf(h: HeapBufHolder, n: Int): Unit =
           |    h.buf = new Array[Byte](n)
           |  @noinline def readMixed(m: MixedHolder): AnyRef =
           |    m.anyVal
           |  def main(args: Array[String]): Unit = {
           |    val h = new HeapBufHolder(new Array[Byte](args.length + 16))
           |    h.resetBuf(new Array[Byte](args.length + 32))
           |    writeBuf(h, args.length + 64)
           |    val m = new MixedHolder("static-string-literal")
           |    println(readBufByte(h, 0).toInt + readMixed(m).hashCode())
           |  }
           |}""".stripMargin
    )

    def countStateFieldLoads(insts: Seq[nir.Inst], fieldIdx: Int): Int = {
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
            ) && idx == fieldIdx =>
          n
      }.toSet
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Load(_, nir.Val.Local(id, _), _, _, _),
              _
            ) =>
          ptrIds.contains(id)
        case _ => false
      }
    }

    val HeapDecodeBaseIdx = HelixBarriers.GCHelixStateHeapDecodeBaseIdx.value
    val StaticDecodeBaseIdx =
      HelixBarriers.GCHelixStateStaticDecodeBaseIdx.value

    codegen(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withTargetTriple("arm64-apple-macosx11.0.0")
    ) {
      case (config, analysis, _) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        implicit val logger: build.Logger = config.logger
        val proxies =
          GenerateReflectiveProxies(analysis.dynimpls, analysis.defns)
        implicit val meta: Metadata =
          new Metadata(analysis, config, proxies)
        assertTrue(
          "Compressed refs must be enabled",
          meta.usesCompressedRefs
        )
        val lowered = Lower(analysis.defns)
        def findLowered(substr: String): nir.Defn.Define =
          lowered
            .collectFirst {
              case d: nir.Defn.Define if d.name.show.contains(substr) => d
            }
            .getOrElse(throw new AssertionError(s"Missing lowered $substr"))

        val readBuf = findLowered("readBufByte")
        val writeBuf = findLowered("writeBuf")
        val readMixed = findLowered("readMixed")

        assertTrue(
          s"readBufByte must decode HeapBufHolder.buf via heapDecodeBase\n${readBuf.show}",
          countStateFieldLoads(readBuf.insts, HeapDecodeBaseIdx) >= 1
        )
        assertEquals(
          s"readBufByte must elide staticDecodeBase on heap-only Array[Byte] field\n${readBuf.show}",
          0,
          countStateFieldLoads(readBuf.insts, StaticDecodeBaseIdx)
        )
        assertTrue(
          s"writeBuf must encode HeapBufHolder.buf via heapDecodeBase\n${writeBuf.show}",
          countStateFieldLoads(writeBuf.insts, HeapDecodeBaseIdx) >= 1
        )
        assertEquals(
          s"writeBuf must elide staticDecodeBase on heap-only Array[Byte] field\n${writeBuf.show}",
          0,
          countStateFieldLoads(writeBuf.insts, StaticDecodeBaseIdx)
        )
        assertTrue(
          s"readMixed holding static String literal must keep staticDecodeBase\n${readMixed.show}",
          countStateFieldLoads(readMixed.insts, StaticDecodeBaseIdx) >= 1
        )
    }
  }

  @Test def helixLoopVersioningHoistsFieldLoadsAndShortCircuitCountedLoops()
      : Unit = {
    val sources = Map(
      "Main.scala" ->
        """|final class Stager {
           |  var chars: Array[Char] = new Array[Char](64)
           |  var staged: Array[Byte] = new Array[Byte](64)
           |  var out: Array[Byte] = new Array[Byte](64)
           |  @noinline def stageAscii(n: Int): Boolean = {
           |    var i = 0
           |    while (i < n && chars(i) < 0x80) {
           |      staged(i) = chars(i).toByte
           |      i += 1
           |    }
           |    i == n
           |  }
           |  @noinline def scanPlain(start: Int, len: Int): Int = {
           |    var plain = 0
           |    while (plain < len && {
           |      val b = out(start + plain)
           |      b >= 0x20 && b != '"'.toByte && b != '\\'.toByte
           |    }) {
           |      plain += 1
           |    }
           |    plain
           |  }
           |}
           |object Main {
           |  def main(args: Array[String]): Unit = {
           |    val s = new Stager
           |    s.chars(0) = 'a'
           |    s.out(0) = 'x'.toByte
           |    println(s.stageAscii(args.length + 1).toString + s.scanPlain(0, args.length + 1))
           |  }
           |}""".stripMargin
    )

    codegen(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withTargetTriple("arm64-apple-macosx11.0.0")
    ) {
      case (config, analysis, _) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        implicit val logger: build.Logger = config.logger
        val proxies =
          GenerateReflectiveProxies(analysis.dynimpls, analysis.defns)
        implicit val meta: Metadata =
          new Metadata(analysis, config, proxies)
        val lowered = Lower(analysis.defns)
        def findLowered(substr: String): nir.Defn.Define =
          lowered
            .collectFirst {
              case d: nir.Defn.Define if d.name.show.contains(substr) => d
            }
            .getOrElse(throw new AssertionError(s"Missing lowered $substr"))

        val stageAscii = findLowered("stageAscii")
        val scanPlain = findLowered("scanPlain")
        // Verify both methods pass HelixBarrierVerifier (Lower already ran it)
        // and both were strip-mined with the 1024-element counted strip cap!
        assertTrue(
          s"stageAscii must be counted strip-mined (1024)\n${stageAscii.show}",
          stageAscii.insts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op.Comp(_, nir.Type.Long, _, nir.Val.Long(1024L)),
                  _
                ) =>
              true
            case _ => false
          }
        )
        assertTrue(
          s"scanPlain must be strip-mined\n${scanPlain.show}",
          scanPlain.insts.exists {
            case nir.Inst.Let(
                  _,
                  nir.Op.Comp(_, nir.Type.Long, _, nir.Val.Long(1024L)),
                  _
                ) =>
              true
            case nir.Inst.Jump(nir.Next.Label(_, args))
                if args.contains(nir.Val.Int(256)) =>
              true
            case _ => false
          }
        )
    }
  }

  @Test def helixHeapOnlyFieldsRespectExportedExternCallersAndVolatileAcquireHoistFence()
      : Unit = {
    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.unsafe._
           |final class ExternBox(var v: java.lang.Integer)
           |final class PublishBox {
           |  @volatile var ready: Boolean = false
           |  var value: Int = 0
           |}
           |final class PrimStride(var stride: Int)
           |object Api {
           |  val box = new ExternBox(java.lang.Integer.valueOf(10000))
           |  @noinline def setI(x: java.lang.Integer): Unit = {
           |    box.v = x
           |  }
           |  @exported("sn_test_set_i")
           |  def exportSetI(x: CInt): Unit = {
           |    setI(java.lang.Integer.valueOf(x))
           |  }
           |  @noinline def readBox(): java.lang.Integer = box.v
           |  @noinline def spinRead(p: PublishBox, n: Int): Int = {
           |    var i = 0
           |    var res = -1
           |    while (i < n && res < 0) {
           |      if (p.ready) res = p.value
           |      i += 1
           |    }
           |    res
           |  }
           |  @noinline def sumStride(s: PrimStride, n: Int): Int = {
           |    var i = 0
           |    var acc = 0
           |    while (i < n) {
           |      acc += s.stride
           |      i += 1
           |    }
           |    acc
           |  }
           |}
           |object Main {
           |  def main(args: Array[String]): Unit = {
           |    Api.setI(new java.lang.Integer(10000 + args.length))
           |    val p = new PublishBox
           |    p.value = 42
           |    p.ready = true
           |    val s = new PrimStride(3)
           |    println(Api.readBox().toString + Api.spinRead(p, args.length + 1) + Api.sumStride(s, args.length + 1))
           |  }
           |}""".stripMargin
    )

    def countStateFieldLoads(insts: Seq[nir.Inst], fieldIdx: Int): Int = {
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
            ) && idx == fieldIdx =>
          n
      }.toSet
      insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Load(_, nir.Val.Local(id, _), _, _, _),
              _
            ) =>
          ptrIds.contains(id)
        case _ => false
      }
    }

    val StaticDecodeBaseIdx =
      HelixBarriers.GCHelixStateStaticDecodeBaseIdx.value

    // 1. MT compressed refs: `@exported` extern wrapper boxing `CInt` into
    //    static `boxCaches` MUST keep `staticDecodeBase` on `ExternBox.v`, and
    //    `spinRead` MUST NOT hoist `p.value` across volatile `p.ready`.
    codegen(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withTargetTriple("arm64-apple-macosx11.0.0")
    ) {
      case (config, analysis, _) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        implicit val logger: build.Logger = config.logger
        val proxies =
          GenerateReflectiveProxies(analysis.dynimpls, analysis.defns)
        implicit val meta: Metadata =
          new Metadata(analysis, config, proxies)
        val lowered = Lower(analysis.defns)
        def findLowered(substr: String): nir.Defn.Define =
          lowered
            .collectFirst {
              case d: nir.Defn.Define if d.name.show.contains(substr) => d
            }
            .getOrElse(throw new AssertionError(s"Missing lowered $substr"))

        val readBox = findLowered("readBox")
        assertTrue(
          s"readBox must retain staticDecodeBase because @exported caller passes boxed Integer\n${readBox.show}",
          countStateFieldLoads(readBox.insts, StaticDecodeBaseIdx) >= 1
        )

        val spinRead = findLowered("spinRead")
        // Verify that inside `spinRead`, every load of `PublishBox.value`
        // remains guarded AFTER the volatile acquire load of `PublishBox.ready`
        // (i.e. NOT hoisted into a pre-strip block before `ready` is read).
        val firstVolIdx = spinRead.insts.indexWhere {
          case nir.Inst.Let(_, nir.Op.Load(_, _, Some(_), _, _), _) => true
          case _                                                    => false
        }
        val firstValueOffsetIdx = spinRead.insts.indexWhere {
          case nir.Inst.Let(
                _,
                nir.Op.Elem(
                  _,
                  _,
                  Seq(_, nir.Val.Int(idx))
                ),
                _
              ) if idx > 0 =>
            false // placeholder, checked via Block/Fieldload below
          case _ => false
        }
        val _ = firstValueOffsetIdx
        assertTrue(
          s"spinRead must contain volatile load of PublishBox.ready\n${spinRead.show}",
          firstVolIdx >= 0
        )
        // Check that NO non-atomic Int load of `PublishBox.value` appears
        // BEFORE the first volatile load in `spinRead` (which would happen if
        // `p.value` had been hoisted into `fastCalcL`).
        val intLoadBeforeVol = spinRead.insts.take(firstVolIdx).exists {
          case nir.Inst.Let(_, nir.Op.Load(nir.Type.Int, _, None, _, _), _) =>
            true
          case _ => false
        }
        assertFalse(
          s"spinRead MUST NOT hoist non-final PublishBox.value load before volatile PublishBox.ready\n${spinRead.show}",
          intLoadBeforeVol
        )
    }

    // 2. Single-threaded primitive-field-hoisting loop (`sumStride`) MUST NOT
    //    emit a spurious `evacActive` barrier gate or MT 256-iter strip loop.
    codegen(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(false)
        .withOptimize(true)
        .withTargetTriple("arm64-apple-macosx11.0.0")
    ) {
      case (config, analysis, _) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        implicit val logger: build.Logger = config.logger
        val proxies =
          GenerateReflectiveProxies(analysis.dynimpls, analysis.defns)
        implicit val meta: Metadata =
          new Metadata(analysis, config, proxies)
        val lowered = Lower(analysis.defns)
        val sumStride = lowered
          .collectFirst {
            case d: nir.Defn.Define if d.name.show.contains("sumStride") => d
          }
          .getOrElse(throw new AssertionError("Missing lowered sumStride"))
        val evacLoads = sumStride.insts.count {
          case nir.Inst.Let(
                _,
                nir.Op.Load(
                  _,
                  nir.Val.Global(g: nir.Global.Member, _),
                  _,
                  _,
                  _
                ),
                _
              )
              if g.sig.unmangled == nir.Sig.Extern(
                "scalanative_GC_helix_evac_active"
              ) =>
            true
          case _ => false
        }
        assertEquals(
          s"ST primitive-only loop sumStride must emit 0 evacActive barrier gates\n${sumStride.show}",
          0,
          evacLoads
        )
    }
  }

  @Test def helixUnboxFromUnrelatedRefClassOrObjectArrayPassesV2WhileRawCompressedCmpStillFails()
      : Unit = {
    val sources = Map(
      "Main.scala" ->
        """|final class SingleRefBox(var ref: AnyRef)
           |final class MultiRefBox(var a: AnyRef, var b: AnyRef)
           |class SuperRefBox(var ref: AnyRef)
           |final class SubRefBox(r: AnyRef, var tag: Int) extends SuperRefBox(r)
           |object Api {
           |  @noinline def touch(
           |      s: SingleRefBox,
           |      m: MultiRefBox,
           |      sub: SubRefBox,
           |      arr: Array[AnyRef],
           |      i: java.lang.Integer
           |  ): Int = {
           |    val x = if (s.ref eq m.a) 1 else 0
           |    val y = if (sub.ref eq arr(0)) 2 else 0
           |    x + y + sub.tag + i.intValue()
           |  }
           |}
           |object Main {
           |  def main(args: Array[String]): Unit = {
           |    val s = new SingleRefBox(args)
           |    val m = new MultiRefBox(args, s)
           |    val sub = new SubRefBox(s, args.length)
           |    val arr = new Array[AnyRef](1)
           |    arr(0) = s
           |    println(Api.touch(s, m, sub, arr, java.lang.Integer.valueOf(args.length)))
           |  }
           |}""".stripMargin
    )

    codegen(
      entry = "Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withTargetTriple("arm64-apple-macosx11.0.0")
    ) {
      case (config, analysis, _) =>
        implicit val platform: PlatformInfo = PlatformInfo(config)
        implicit val logger: build.Logger = config.logger
        val proxies =
          GenerateReflectiveProxies(analysis.dynimpls, analysis.defns)
        implicit val meta: Metadata =
          new Metadata(analysis, config, proxies)
        implicit val pos: nir.SourcePosition = nir.SourcePosition.NoPosition
        implicit val scopeId: nir.ScopeId = nir.ScopeId.TopLevel
        assertTrue("Expected compressed refs enabled", meta.usesCompressedRefs)

        val singleCls = analysis
          .infos(nir.Global.Top("SingleRefBox"))
          .asInstanceOf[linker.Class]
        val multiCls = analysis
          .infos(nir.Global.Top("MultiRefBox"))
          .asInstanceOf[linker.Class]
        val superCls = analysis
          .infos(nir.Global.Top("SuperRefBox"))
          .asInstanceOf[linker.Class]
        val subCls =
          analysis.infos(nir.Global.Top("SubRefBox")).asInstanceOf[linker.Class]
        val intBoxTy = nir.Type.Ref(nir.Global.Top("java.lang.Integer"))
        val singleTy = nir.Type.Ref(singleCls.name)
        val multiTy = nir.Type.Ref(multiCls.name)
        val subTy = nir.Type.Ref(subCls.name)
        val objArrTy = nir.Rt.ObjectArray

        // 1. Positive: `Op.Unbox(java.lang.Integer, ...)` from unrelated classes
        //    — including `SingleRefBox` (identical `StructValue(ObjectHeader, Int)`
        //    layout under compressed refs), `MultiRefBox`, and `ObjectArray` —
        //    followed by `ieq[int]` MUST lower and pass `HelixBarrierVerifier`
        //    without tainting the unboxed primitive `Int` as a compressed ref.
        val unboxFnName = nir.Global.Member(
          nir.Global.Top("Api$"),
          nir.Sig.Method(
            "synthUnboxCheck",
            Seq(singleTy, multiTy, objArrTy, nir.Type.Int, nir.Type.Int)
          )
        )
        val pSingle = nir.Val.Local(nir.Local(1), singleTy)
        val pMulti = nir.Val.Local(nir.Local(2), multiTy)
        val pArr = nir.Val.Local(nir.Local(3), objArrTy)
        val pKey = nir.Val.Local(nir.Local(4), nir.Type.Int)
        val u1 = nir.Val.Local(nir.Local(5), nir.Type.Int)
        val u2 = nir.Val.Local(nir.Local(6), nir.Type.Int)
        val u3 = nir.Val.Local(nir.Local(7), nir.Type.Int)
        val c1 = nir.Val.Local(nir.Local(8), nir.Type.Bool)
        val c2 = nir.Val.Local(nir.Local(9), nir.Type.Bool)
        val c3 = nir.Val.Local(nir.Local(10), nir.Type.Bool)
        val b1 = nir.Val.Local(nir.Local(11), nir.Type.Bool)
        val b2 = nir.Val.Local(nir.Local(12), nir.Type.Bool)
        val rInt = nir.Val.Local(nir.Local(13), nir.Type.Int)
        val unboxDefn = nir.Defn.Define(
          attrs = nir.Attrs.None,
          name = unboxFnName,
          ty = nir.Type.Function(
            Seq(singleTy, multiTy, objArrTy, nir.Type.Int),
            nir.Type.Int
          ),
          insts = Seq(
            nir.Inst.Label(nir.Local(0), Seq(pSingle, pMulti, pArr, pKey)),
            nir.Inst.Let(u1.id, nir.Op.Unbox(intBoxTy, pSingle), nir.Next.None),
            nir.Inst.Let(u2.id, nir.Op.Unbox(intBoxTy, pMulti), nir.Next.None),
            nir.Inst.Let(u3.id, nir.Op.Unbox(intBoxTy, pArr), nir.Next.None),
            nir.Inst.Let(
              c1.id,
              nir.Op.Comp(nir.Comp.Ieq, nir.Type.Int, u1, pKey),
              nir.Next.None
            ),
            nir.Inst.Let(
              c2.id,
              nir.Op.Comp(nir.Comp.Ieq, nir.Type.Int, u2, pKey),
              nir.Next.None
            ),
            nir.Inst.Let(
              c3.id,
              nir.Op.Comp(nir.Comp.Ieq, nir.Type.Int, u3, pKey),
              nir.Next.None
            ),
            nir.Inst.Let(
              b1.id,
              nir.Op.Bin(nir.Bin.Or, nir.Type.Bool, c1, c2),
              nir.Next.None
            ),
            nir.Inst.Let(
              b2.id,
              nir.Op.Bin(nir.Bin.Or, nir.Type.Bool, b1, c3),
              nir.Next.None
            ),
            nir.Inst.Let(
              rInt.id,
              nir.Op.Conv(nir.Conv.Zext, nir.Type.Int, b2),
              nir.Next.None
            ),
            nir.Inst.Ret(rInt)
          )
        )
        val loweredUnbox = Lower(Seq(unboxDefn))
        assertTrue(loweredUnbox.exists(_.name == unboxFnName))

        // 2. Negative: unguarded raw compressed-ref `Op.Load(Int, ...)` from
        //    both `SingleRefBox.ref` AND inherited `SuperRefBox.ref` on a
        //    `SubRefBox` receiver (whose own struct differs from `SuperRefBox`)
        //    compared against a non-zero `Int` MUST still fail V2.
        def checkRawCompressedCmpFailsV2(
            label: String,
            recvTy: nir.Type.Ref,
            ownerCls: linker.Class,
            fieldName: String
        ): Unit = {
          val fl = meta.layout(ownerCls)
          val fld = fl.entries
            .find(
              _.name.sig.unmangled.asInstanceOf[nir.Sig.Field].id == fieldName
            )
            .get
          val fnName = nir.Global.Member(
            nir.Global.Top("Api$"),
            nir.Sig.Method(
              s"badRawCmp_$label",
              Seq(recvTy, nir.Type.Int, nir.Type.Bool)
            )
          )
          val pObj = nir.Val.Local(nir.Local(1), recvTy)
          val pOther = nir.Val.Local(nir.Local(2), nir.Type.Int)
          val elemPtr = nir.Val.Local(nir.Local(3), nir.Type.Ptr)
          val rawEnc = nir.Val.Local(nir.Local(4), nir.Type.Int)
          val cmpRes = nir.Val.Local(nir.Local(5), nir.Type.Bool)
          val badInsts = Seq(
            nir.Inst.Label(nir.Local(0), Seq(pObj, pOther)),
            nir.Inst.Let(
              elemPtr.id,
              nir.Op.Elem(
                fl.struct,
                pObj,
                Seq(nir.Val.Int(0), nir.Val.Int(fl.index(fld)))
              ),
              nir.Next.None
            ),
            nir.Inst.Let(
              rawEnc.id,
              nir.Op.Load(
                nir.Type.Int,
                elemPtr,
                Some(nir.MemoryOrder.Unordered),
                nir.MemoryAccess.Field
              ),
              nir.Next.None
            ),
            nir.Inst.Let(
              cmpRes.id,
              nir.Op.Comp(nir.Comp.Ieq, nir.Type.Int, rawEnc, pOther),
              nir.Next.None
            ),
            nir.Inst.Ret(cmpRes)
          )
          val badDefn = nir.Defn.Define(
            attrs = nir.Attrs.None,
            name = fnName,
            ty = nir.Type.Function(Seq(recvTy, nir.Type.Int), nir.Type.Bool),
            insts = badInsts
          )(nir.SourcePosition.NoPosition)
          try {
            HelixBarrierVerifier.verify(badDefn, badInsts, badInsts)
            fail(
              s"Expected V2 failure for unguarded raw compressed ref comparison ($label)"
            )
          } catch {
            case ex: HelixBarrierVerificationException =>
              assertEquals(s"Expected V2 for $label", "V2", ex.rule)
          }
        }

        checkRawCompressedCmpFailsV2("singleRefBox", singleTy, singleCls, "ref")
        checkRawCompressedCmpFailsV2(
          "subInheritingSuperRef",
          subTy,
          superCls,
          "ref"
        )
    }
  }

  @Test def helixLoopVersioningInvariantBaseOffsetRceAndDirectionalGuards()
      : Unit = {
    import java.nio.charset.StandardCharsets.UTF_8
    import java.nio.file.Files
    import scala.concurrent.Await
    import scala.concurrent.ExecutionContext.Implicits.global
    import scala.concurrent.duration._
    import scala.scalanative.build.{Build, Discover, GC, IO, Mode, NativeConfig}
    import scala.scalanative.util.Scope

    val sources = Map(
      "Main.scala" ->
        """|final class SliceBuf(val data: Array[Byte], val srcOff: Int, val dstOff: Int)
           |
           |object Main {
           |  @noinline def sliceCopyBytes(
           |      src: Array[Byte],
           |      srcOff: Int,
           |      dst: Array[Byte],
           |      dstOff: Int,
           |      n: Int
           |  ): Int = {
           |    var i = 0
           |    while (i < n) {
           |      dst(dstOff + i) = src(srcOff + i)
           |      i += 1
           |    }
           |    n
           |  }
           |
           |  @noinline def selfShiftBytes(
           |      buf: Array[Byte],
           |      srcOff: Int,
           |      dstOff: Int,
           |      n: Int
           |  ): Int = {
           |    var i = 0
           |    while (i < n) {
           |      buf(dstOff + i) = buf(srcOff + i)
           |      i += 1
           |    }
           |    n
           |  }
           |
           |  @noinline def hoistedFieldBaseCopy(
           |      state: SliceBuf,
           |      dst: Array[Byte],
           |      n: Int
           |  ): Int = {
           |    var i = 0
           |    while (i < n) {
           |      dst(state.dstOff + i) = state.data(state.srcOff + i)
           |      i += 1
           |    }
           |    n
           |  }
           |
           |  @noinline def negStartPositiveBase(
           |      src: Array[Byte],
           |      base: Int,
           |      limit: Int
           |  ): Int = {
           |    var sum = 0
           |    var i = -5
           |    while (i < limit) {
           |      sum += (src(base + i + 1) & 0xff)
           |      i += 1
           |    }
           |    sum
           |  }
           |
           |  @noinline def descInvariantBase(
           |      src: Array[Byte],
           |      dst: Array[Byte],
           |      base: Int,
           |      hi: Int,
           |      lo: Int
           |  ): Int = {
           |    var i = hi
           |    while (i >= lo) {
           |      dst(base + i) = src(base + i)
           |      i -= 1
           |    }
           |    lo
           |  }
           |
           |  @noinline def variantBaseMustNotRce(
           |      src: Array[Byte],
           |      initBase: Int,
           |      n: Int
           |  ): Int = {
           |    var sum = 0
           |    var b = initBase
           |    var i = 0
           |    while (i < n) {
           |      sum += (src(b + i) & 0xff)
           |      b += 2
           |      i += 1
           |    }
           |    sum
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val src = Array[Byte](1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12)
           |    val dst = new Array[Byte](12)
           |    sliceCopyBytes(src, 2, dst, 4, 5)
           |    if (dst(4) != 3 || dst(8) != 7 || dst(3) != 0 || dst(9) != 0)
           |      throw new AssertionError("sliceCopyBytes mismatch")
           |
           |    val selfBuf = Array[Byte](10, 20, 30, 40, 50, 60, 70, 80)
           |    selfShiftBytes(selfBuf, 1, 4, 3)
           |    if (selfBuf(4) != 20 || selfBuf(5) != 30 || selfBuf(6) != 40 || selfBuf(7) != 80)
           |      throw new AssertionError("selfShiftBytes mismatch")
           |
           |    val st = new SliceBuf(src, 3, 1)
           |    val dst2 = new Array[Byte](10)
           |    hoistedFieldBaseCopy(st, dst2, 4)
           |    if (dst2(1) != 4 || dst2(4) != 7 || dst2(0) != 0 || dst2(5) != 0)
           |      throw new AssertionError("hoistedFieldBaseCopy mismatch")
           |
           |    // Negative start index (-5) with positive invBase (5): `base + i + 1` in [1, 7]
           |    // MUST NOT skip loop via unsigned `<u` compare (Lean 4 Counterexample 10d).
           |    val negSum = negStartPositiveBase(src, 5, 2)
           |    // src(1) + src(2) + src(3) + src(4) + src(5) + src(6) + src(7) = 2+3+4+5+6+7+8 = 35
           |    if (negSum != 35)
           |      throw new AssertionError(s"negStartPositiveBase mismatch: $negSum")
           |
           |    val descDst = new Array[Byte](12)
           |    descInvariantBase(src, descDst, 2, 5, 1)
           |    if (descDst(3) != 4 || descDst(7) != 8 || descDst(2) != 0 || descDst(8) != 0)
           |      throw new AssertionError("descInvariantBase mismatch")
           |
           |    // Variant base must stay exact and never mis-RCE
           |    val vSum = variantBaseMustNotRce(src, 1, 3)
           |    // (1+0)=1 -> 2, (3+1)=4 -> 5, (5+2)=7 -> 8 => 15
           |    if (vSum != 15)
           |      throw new AssertionError(s"variantBaseMustNotRce mismatch: $vSum")
           |
           |    // Negative runtime guard 1: Int.MaxValue wraparound MUST throw AIOOBE
           |    // (Lean 4 Counterexample 10c: 32-bit `Int.MaxValue + 1 == Int.MinValue < len`!)
           |    var caughtWrap = false
           |    try {
           |      sliceCopyBytes(src, Int.MaxValue, dst, 0, 2)
           |    } catch {
           |      case _: ArrayIndexOutOfBoundsException => caughtWrap = true
           |    }
           |    if (!caughtWrap) throw new AssertionError("expected wraparound AIOOBE")
           |
           |    // Negative runtime guard 2: negative invBase MUST throw AIOOBE
           |    var caughtNeg = false
           |    try {
           |      sliceCopyBytes(src, -1, dst, 0, 2)
           |    } catch {
           |      case _: ArrayIndexOutOfBoundsException => caughtNeg = true
           |    }
           |    if (!caughtNeg) throw new AssertionError("expected negative invBase AIOOBE")
           |
           |    // Negative runtime guard 3: out-of-bounds tail MUST throw AIOOBE with zero OOB writes
           |    var caughtOob = false
           |    try {
           |      sliceCopyBytes(src, 0, dst, 10, 4)
           |    } catch {
           |      case _: ArrayIndexOutOfBoundsException => caughtOob = true
           |    }
           |    if (!caughtOob) throw new AssertionError("expected tail OOB AIOOBE")
           |
           |    println("HELIX_INVBASE_RCE_E2E_PASS")
           |  }
           |}
           |""".stripMargin
    )

    def findDefn(defns: Seq[nir.Defn], methodName: String): nir.Defn.Define =
      defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name.top == nir.Global.Top("Main$") &&
                (d.name.asInstanceOf[nir.Global.Member].sig.unmangled match {
                  case nir.Sig.Method(id, _, _) => id == methodName
                  case _                        => false
                }) =>
            d
        }
        .getOrElse(sys.error(s"missing method $methodName"))

    // `Lower.genOutOfBoundsSlowPath` shares one throw block per unwind handler,
    // so count actual guard branches targeting any `throwOutOfBounds` block.
    def countBoundsCheckBranches(insts: Seq[nir.Inst]): Int = {
      val oobBlocks = scala.collection.mutable.Set.empty[nir.Local]
      var curBlk: Option[nir.Local] = None
      insts.foreach {
        case nir.Inst.Label(id, _) =>
          curBlk = Some(id)
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
            if g == Lower.throwOutOfBounds =>
          curBlk.foreach(oobBlocks += _)
        case _ => ()
      }
      var edges = 0
      def checkNext(n: nir.Next): Unit = n match {
        case nir.Next.Label(t, _) if oobBlocks.contains(t) => edges += 1
        case _                                             => ()
      }
      insts.foreach {
        case nir.Inst.If(_, tN, eN) => checkNext(tN); checkNext(eN)
        case nir.Inst.Jump(n)       => checkNext(n)
        case _                      => ()
      }
      edges
    }

    def countArrayLength(insts: Seq[nir.Inst]): Int =
      insts.count {
        case nir.Inst.Let(_, _: nir.Op.Arraylength, _) => true
        case _                                         => false
      }

    for (mt <- Seq(true, false)) {
      optimize(
        entry = "Main",
        sources = sources,
        setupConfig = _.withGC(GC.helix)
          .withMode(Mode.releaseFast)
          .withMultithreading(mt)
          .withOptimize(true)
          .withGarbageCollectorConfig(_.withCompressedReferences(true))
      ) {
        case (config, optimized) =>
          implicit val platform: PlatformInfo = PlatformInfo(config)
          val proxies =
            GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
          implicit val meta: Metadata =
            new Metadata(optimized, config, proxies)
          val origGenerated = Generate(
            build.ScalaNative.encodedMainClass(config),
            optimized.defns ++ proxies
          )
          implicit val logger: build.Logger = config.logger
          val loweredDefns =
            Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)
          val helixLowering = new HelixLowering(
            meta,
            () => meta.helixLoweringAnalysis,
            generateLocalVariables = false
          )

          // 1. Two-array slice copy: ONLY the cold slow loop keeps 2 bounds-check branches;
          //    fast loop has 0!
          val sliceOrig = findDefn(origGenerated, "sliceCopyBytes")
          val sliceVersioned = HelixLoopVersioning.rewrite(
            sliceOrig,
            sliceOrig.insts,
            nir.Fresh(sliceOrig.insts),
            hasYieldPoints = mt,
            helixLowering = helixLowering
          )
          assertEquals(
            s"sliceCopyBytes (mt=$mt) must RCE 1 load + 1 store",
            (1, 1),
            (
              sliceVersioned.fastRceArrayLoads.size,
              sliceVersioned.fastRceArrayStores.size
            )
          )
          val sliceLow = findDefn(loweredDefns, "sliceCopyBytes")
          assertEquals(
            s"sliceCopyBytes (mt=$mt) must eliminate BOTH bounds checks in fast loop (2 remain in slow loop only)",
            2,
            countBoundsCheckBranches(sliceLow.insts)
          )

          // 2. Same-array two-base shift: BOTH bounds checks eliminated in fast loop
          //    AND single `Arraylength` shared across both bases in pre-strip guard!
          val selfOrig = findDefn(origGenerated, "selfShiftBytes")
          val selfLow = findDefn(loweredDefns, "selfShiftBytes")
          assertEquals(
            s"selfShiftBytes (mt=$mt) must eliminate BOTH bounds checks in fast loop (2 remain in slow loop only)",
            2,
            countBoundsCheckBranches(selfLow.insts)
          )
          // Verify HelixLoopVersioning emitted at most 1 pre-strip Arraylength for `buf`
          val selfVersioned = HelixLoopVersioning.rewrite(
            selfOrig,
            selfOrig.insts,
            nir.Fresh(selfOrig.insts),
            hasYieldPoints = mt,
            helixLowering = helixLowering
          )
          assertTrue(
            s"selfShiftBytes (mt=$mt) must rewrite with RCE",
            selfVersioned.rewrote &&
              selfVersioned.fastRceArrayLoads.nonEmpty &&
              selfVersioned.fastRceArrayStores.nonEmpty
          )
          assertEquals(
            s"selfShiftBytes (mt=$mt) pre-strip guard must load buf.length ONCE across both invariant bases",
            1,
            countArrayLength(selfVersioned.insts)
          )

          // 3. Hoisted field array + hoisted Int base offsets: BOTH RCE'd!
          val hoistedOrig = findDefn(origGenerated, "hoistedFieldBaseCopy")
          val hoistedVersioned = HelixLoopVersioning.rewrite(
            hoistedOrig,
            hoistedOrig.insts,
            nir.Fresh(hoistedOrig.insts),
            hasYieldPoints = mt,
            helixLowering = helixLowering
          )
          assertEquals(
            s"hoistedFieldBaseCopy (mt=$mt) must rewrite and RCE 1 load + 1 store",
            (true, 1, 1),
            (
              hoistedVersioned.rewrote,
              hoistedVersioned.fastRceArrayLoads.size,
              hoistedVersioned.fastRceArrayStores.size
            )
          )
          val hoistedLow = findDefn(loweredDefns, "hoistedFieldBaseCopy")
          assertEquals(
            s"hoistedFieldBaseCopy (mt=$mt) must eliminate BOTH hoisted-base bounds checks in fast loop (2 remain in slow loop only)",
            2,
            countBoundsCheckBranches(hoistedLow.insts)
          )

          // 4. Negative start index + positive invBase: RCE fires AND MUST NOT
          //    emit unsigned `Comp.Ult` strip compare (Counterexample 10d)!
          val negOrig = findDefn(origGenerated, "negStartPositiveBase")
          val negVersioned = HelixLoopVersioning.rewrite(
            negOrig,
            negOrig.insts,
            nir.Fresh(negOrig.insts),
            hasYieldPoints = mt,
            helixLowering = helixLowering
          )
          assertTrue(
            s"negStartPositiveBase (mt=$mt) must RCE src(base + i + 1)",
            negVersioned.rewrote && negVersioned.fastRceArrayLoads.nonEmpty
          )
          assertFalse(
            s"negStartPositiveBase (mt=$mt) MUST NOT emit unsigned Comp.Ult strip compare with invBase",
            negVersioned.insts.exists {
              case nir.Inst
                    .Let(_, nir.Op.Comp(nir.Comp.Ult, nir.Type.Int, _, _), _) =>
                true
              case _ => false
            }
          )

          // 5. Descending loop with invariant base: BOTH RCE'd (verified non-vacuously in ST & MT)!
          val descOrig = findDefn(origGenerated, "descInvariantBase")
          val descVersioned = HelixLoopVersioning.rewrite(
            descOrig,
            descOrig.insts,
            nir.Fresh(descOrig.insts),
            hasYieldPoints = mt,
            helixLowering = helixLowering
          )
          assertEquals(
            s"descInvariantBase (mt=$mt) must rewrite and RCE 1 load + 1 store",
            (true, 1, 1),
            (
              descVersioned.rewrote,
              descVersioned.fastRceArrayLoads.size,
              descVersioned.fastRceArrayStores.size
            )
          )
          val descLow = findDefn(loweredDefns, "descInvariantBase")
          assertEquals(
            s"descInvariantBase (mt=$mt) must eliminate BOTH bounds checks in descending fast loop (2 remain in slow loop only)",
            2,
            countBoundsCheckBranches(descLow.insts)
          )

          // 6. Negative directional check: loop-variant `b` (`b += 2`) MUST NOT be RCE'd!
          val varOrig = findDefn(origGenerated, "variantBaseMustNotRce")
          val varVersioned = HelixLoopVersioning.rewrite(
            varOrig,
            varOrig.insts,
            nir.Fresh(varOrig.insts),
            hasYieldPoints = mt,
            helixLowering = helixLowering
          )
          if (mt) {
            assertTrue(
              "variantBaseMustNotRce (mt=true) must still enter counted-loop strip-mining so empty RCE is non-vacuous",
              varVersioned.rewrote
            )
          }
          assertTrue(
            s"variantBaseMustNotRce (mt=$mt) MUST NOT mark loop-variant base load as RCE",
            varVersioned.fastRceArrayLoads.isEmpty &&
              varVersioned.fastRceArrayStores.isEmpty
          )
      }
    }

    // 7. End-to-end native ReleaseFast execution test (correctness + Int.MaxValue wraparound + negative base + OOB)
    val debugRoot =
      Files.createDirectories(java.nio.file.Paths.get("target/Debug"))
    val outDir = Files.createTempDirectory(debugRoot, "helix-invbase-rce-e2e")
    try {
      Scope { implicit in =>
        scala.scalanative.NIRCompiler
          .getCompiler(outDir)
          .compile(sources("Main.scala"))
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
          .withSourceLevelDebuggingConfig(_.disableAll)
          .withGarbageCollectorConfig(_.withCompressedReferences(true))
        val config = scala.scalanative.build.Config.empty
          .withBaseDir(outDir)
          .withModuleName("out")
          .withClassPath(classpath)
          .withMainClass(Some("Main"))
          .withCompilerConfig(nativeConfig)
          .withLogger(scala.scalanative.build.Logger.nullLogger)
        val bin = Await.result(Build.build(config), Duration.Inf)
        val pb = new ProcessBuilder(bin.toAbsolutePath.toString)
        pb.redirectErrorStream(true)
        val proc = pb.start()
        val out = new String(proc.getInputStream.readAllBytes(), UTF_8)
        val rc = proc.waitFor()
        assertEquals(s"Native invBase RCE binary failed (rc=$rc):\n$out", 0, rc)
        assertTrue(
          s"Missing HELIX_INVBASE_RCE_E2E_PASS:\n$out",
          out.contains("HELIX_INVBASE_RCE_E2E_PASS")
        )
      }
    } finally IO.deleteRecursive(outDir)
  }

  @Test def helixAddressSanitizerFakeStackAndBarriersE2E(): Unit = {
    import java.nio.charset.StandardCharsets.UTF_8
    import java.nio.file.Files
    import org.junit.Assume
    import scala.concurrent.Await
    import scala.concurrent.ExecutionContext.Implicits.global
    import scala.concurrent.duration._
    import scala.scalanative.build.{
      Build, Discover, GC, IO, Mode, NativeConfig, Sanitizer
    }
    import scala.scalanative.util.Scope

    Assume.assumeFalse("ASan E2E requires Unix", scala.util.Properties.isWin)

    val sources = Map(
      "Main.scala" ->
        """|import java.lang.ref.WeakReference
           |import java.util.concurrent.atomic.AtomicInteger
           |import scala.scalanative.runtime.{Intrinsics, fromRawPtr}
           |import scala.scalanative.unsafe._
           |
           |object Main {
           |  final class Box(val value: Long)
           |
           |  @volatile var aliveRef: WeakReference[Box] = _
           |  @volatile var deadRef: WeakReference[Box] = _
           |  @volatile var sink: AnyRef = _
           |  @volatile var survived: Boolean = false
           |  @volatile var deadCleared: Boolean = false
           |
           |  @noinline def forceFreshRegion(base: Long): Unit = {
           |    var i = 0
           |    while (i < 16384) {
           |      sink = new Box(base + i.toLong)
           |      i += 1
           |    }
           |    sink = null
           |  }
           |
           |  @noinline def allocAndStore(slot: Ptr[Ptr[Byte]]): Unit = {
           |    val dead = new Box(99L)
           |    forceFreshRegion(100000L)
           |    val alive = new Box(4242L)
           |    !slot = fromRawPtr[Byte](Intrinsics.castObjectToRawPtr(alive))
           |    forceFreshRegion(200000L)
           |    deadRef = new WeakReference(dead)
           |    aliveRef = new WeakReference(alive)
           |  }
           |
           |  val storeCb: CFuncPtr1[Ptr[Ptr[Byte]], Unit] =
           |    CFuncPtr1.fromScalaFunction { (slot: Ptr[Ptr[Byte]]) =>
           |      allocAndStore(slot)
           |    }
           |
           |  val checkCb: CFuncPtr0[Unit] =
           |    CFuncPtr0.fromScalaFunction { () =>
           |      val a = aliveRef.get()
           |      survived = (a != null) && (a.value == 4242L)
           |      deadCleared = deadRef.get() == null
           |    }
           |
           |  @extern private object Native {
           |    @name("sn_helix_asan_e2e_collect_from_fake_frame")
           |    def collectFromFakeFrame(
           |        store: CFuncPtr1[Ptr[Ptr[Byte]], Unit],
           |        check: CFuncPtr0[Unit]
           |    ): CInt = extern
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    // 1. Static pointer-list section readers (LinkedClasses.find,
           |    //    ArrayClasses.classes, InternedStrings.literals) must omit
           |    //    sanitize_address so Mach-O/ELF ASan global redzones never fault.
           |    val cls = Class.forName("Main$Box")
           |    assert(cls != null && cls.getName == "Main$Box")
           |    val arrCls = Class.forName("[LMain$Box;")
           |    assert(arrCls != null && arrCls.getComponentType == cls)
           |    val interned = ("helix-asan-" + "intern-probe").intern()
           |    assert(interned eq "helix-asan-intern-probe")
           |
           |    // 2. Real ASan fake-stack root survival + unreferenced sibling reclaim.
           |    val inFake = Native.collectFromFakeFrame(storeCb, checkCb)
           |    assert(inFake == 1, s"expected slot in ASan fake stack, got $inFake")
           |    assert(survived, "object referenced only from ASan fake stack was collected")
           |    assert(deadCleared, "unreferenced sibling was not reclaimed")
           |
           |    // 3. Multi-threaded allocations + inline TLAB + barriers + GC under ASan.
           |    val completed = new AtomicInteger(0)
           |    val workers = Array.tabulate(2) { tid =>
           |      val t = new Thread(new Runnable {
           |        def run(): Unit = {
           |          val arr = new Array[Box](256)
           |          var i = 0
           |          while (i < 4096) {
           |            arr(i & 255) = new Box(tid.toLong * 10000L + i.toLong)
           |            if ((i & 1023) == 0) System.gc()
           |            i += 1
           |          }
           |          var sum = 0L
           |          var j = 0
           |          while (j < arr.length) {
           |            sum += arr(j).value
           |            j += 1
           |          }
           |          assert(sum > 0L)
           |          completed.incrementAndGet()
           |        }
           |      })
           |      t.start()
           |      t
           |    }
           |    workers.foreach(_.join())
           |    assert(completed.get() == workers.length, s"workers failed: ${completed.get()}")
           |    println("HELIX_ASAN_E2E_PASS")
           |  }
           |}""".stripMargin
    )

    val cHelper =
      """|#include <stddef.h>
         |#if defined(__has_feature)
         |#if __has_feature(address_sanitizer)
         |#define SN_HELIX_E2E_ASAN 1
         |#endif
         |#endif
         |extern void scalanative_GC_collect(void);
         |#ifdef SN_HELIX_E2E_ASAN
         |#include <sanitizer/asan_interface.h>
         |extern int __asan_option_detect_stack_use_after_return;
         |#endif
         |int sn_helix_asan_e2e_collect_from_fake_frame(void (*store)(void **),
         |                                              void (*check)(void)) {
         |    void *slot[1] = {NULL};
         |    store(slot);
         |    int inFake = -1;
         |#ifdef SN_HELIX_E2E_ASAN
         |    if (__asan_option_detect_stack_use_after_return) {
         |        void *fs = __asan_get_current_fake_stack();
         |        inFake = (fs != NULL &&
         |                  __asan_addr_is_in_fake_stack(fs, slot, NULL, NULL) != NULL)
         |                     ? 1
         |                     : 0;
         |    }
         |#endif
         |    scalanative_GC_collect();
         |    check();
         |    return inFake;
         |}
         |""".stripMargin

    val debugRoot =
      Files.createDirectories(java.nio.file.Paths.get("target/Debug"))
    val outDir = Files.createTempDirectory(debugRoot, "helix-asan-e2e")
    try {
      Scope { implicit in =>
        val classesDir = Files.createDirectories(outDir.resolve("classes"))
        val buildDir = Files.createDirectories(outDir.resolve("build"))
        scala.scalanative.NIRCompiler
          .getCompiler(classesDir)
          .compile(sources("Main.scala"))
        val cDir = Files.createDirectories(classesDir.resolve("scala-native"))
        Files.write(cDir.resolve("helix_asan_e2e.c"), cHelper.getBytes(UTF_8))
        val classpath =
          scala.scalanative.buildinfo.ScalaNativeBuildInfo.nativeRuntimeClasspath
            .split(java.io.File.pathSeparator)
            .map(java.nio.file.Paths.get(_))
            .toSeq :+ classesDir
        val nativeConfig = NativeConfig.empty
          .withClang(Discover.clang())
          .withClangPP(Discover.clangpp())
          .withCompileOptions(Discover.compileOptions())
          .withLinkingOptions(Discover.linkingOptions())
          .withGC(GC.helix)
          .withMode(Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
          .withSanitizer(Sanitizer.AddressSanitizer)
          .withBaseName("out")
          .withSourceLevelDebuggingConfig(_.disableAll)
          .withGarbageCollectorConfig(_.withCompressedReferences(true))
        val config = scala.scalanative.build.Config.empty
          .withBaseDir(buildDir)
          .withModuleName("out")
          .withClassPath(classpath)
          .withMainClass(Some("Main"))
          .withCompilerConfig(nativeConfig)
          .withLogger(scala.scalanative.build.Logger.nullLogger)
        val bin = Await.result(Build.build(config), Duration.Inf)
        val pb = new ProcessBuilder(bin.toAbsolutePath.toString)
        pb.environment()
          .put(
            "ASAN_OPTIONS",
            "detect_stack_use_after_return=1:detect_leaks=0"
          )
        pb.environment().put("GC_MAXIMUM_HEAP_SIZE", "64M")
        pb.environment().put("GC_HELIX_REGION_SIZE", "256K")
        pb.redirectErrorStream(true)
        val proc = pb.start()
        val out = new String(proc.getInputStream.readAllBytes(), UTF_8)
        val rc = proc.waitFor()
        assertEquals(
          s"Native Helix+ASan E2E binary failed (rc=$rc):\n$out",
          0,
          rc
        )
        assertTrue(
          s"Missing HELIX_ASAN_E2E_PASS:\n$out",
          out.contains("HELIX_ASAN_E2E_PASS")
        )
      }
    } finally IO.deleteRecursive(outDir)
  }

  @Test def helixColdOutlinerAndAvailableExternallyCrossTuContract(): Unit = {
    val sources = Map(
      "pkgA/GuardBuf.scala" ->
        """|package pkgA
           |
           |final class GuardBuf(private var data: Array[Byte], private var cap: Int) {
           |  @noinline def hasCap(pos: Int, req: Int): Boolean =
           |    pos >= 0 && req >= 0 && cap - pos >= req
           |
           |  def ensureOrThrow(pos: Int, req: Int): Unit = {
           |    if (!hasCap(pos, req)) {
           |      val sb = new java.lang.StringBuilder(64)
           |      sb.append("overflow pos=")
           |      sb.append(pos)
           |      sb.append(" req=")
           |      sb.append(req)
           |      sb.append(" cap=")
           |      sb.append(cap)
           |      throw new IllegalStateException(sb.toString)
           |    }
           |  }
           |
           |  def ensureOrGrow(pos: Int, req: Int): Unit = {
           |    if (!hasCap(pos, req)) {
           |      var next = data.length
           |      while (next < pos + req) {
           |        next = next * 2
           |      }
           |      val arr = new Array[Byte](next)
           |      System.arraycopy(data, 0, arr, 0, pos)
           |      data = arr
           |      cap = next
           |    }
           |  }
           |
           |  def ensureOrGrowLoopHeader(pos: Int, req: Int): Unit = {
           |    var next = cap
           |    if (!hasCap(pos, req)) {
           |      while (next < pos + req) {
           |        next = if (next <= 0) 16 else next * 2
           |      }
           |      val arr = new Array[Byte](next)
           |      System.arraycopy(data, 0, arr, 0, pos)
           |      data = arr
           |      cap = next
           |    }
           |  }
           |
           |  def checkAsciiValue(s: String): Boolean = {
           |    val n = s.length
           |    if (n == 0) return true
           |    var i = 0
           |    while (i < n) {
           |      if (s.charAt(i) >= 128) return false
           |      i += 1
           |    }
           |    true
           |  }
           |
           |  def updateLoopNoAlloc(arr: Array[Byte], len: Int): Unit = {
           |    if (len <= 0) return
           |    var i = 0
           |    var acc = 0
           |    while (i < len) {
           |      acc = (acc * 31) ^ arr(i)
           |      arr(i) = acc.toByte
           |      i += 1
           |    }
           |  }
           |
           |  def readAt(pos: Int): Byte = {
           |    ensureOrThrow(pos, 1)
           |    data(pos)
           |  }
           |}
           |""".stripMargin,
      "pkgB/Main.scala" ->
        """|package pkgB
           |import pkgA.GuardBuf
           |
           |object Main {
           |  @noinline def useGuard(b: GuardBuf, p: Int, s: String, a: Array[Byte]): Int = {
           |    b.ensureOrGrow(p, 1)
           |    b.ensureOrGrowLoopHeader(p, 1)
           |    b.updateLoopNoAlloc(a, a.length)
           |    val ok = if (b.checkAsciiValue(s)) 1 else 0
           |    b.readAt(p).toInt + ok
           |  }
           |  def main(args: Array[String]): Unit = {
           |    val buf = new GuardBuf(new Array[Byte](16), 16)
           |    println(useGuard(buf, 0, "hello", new Array[Byte](4)))
           |  }
           |}
           |""".stripMargin
    )

    codegen(
      entry = "pkgB.Main",
      sources = sources,
      setupConfig = _.withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withLTO(build.LTO.none)
        .withMultithreading(true)
        .withOptimize(true)
        .withIncrementalCompilation(true)
        .withSourceLevelDebuggingConfig(_.enableAll)
    ) {
      case (_, _, outfiles) =>
        val irByFile = outfiles.map(p =>
          p -> new String(java.nio.file.Files.readAllBytes(p))
        )
        val defineLines = irByFile.flatMap {
          case (_, ir) => ir.linesIterator.filter(_.startsWith("define "))
        }

        // 1. Throwing guard & allocating Unit guard are outlined into cold noinline siblings.
        assertTrue(
          "Expected $helix_cold$ outline for always-throwing ensureOrThrow",
          defineLines.exists(l =>
            l.contains("$helix_cold$") && l.contains("ensureOrThrow")
          )
        )
        assertTrue(
          "Expected $helix_cold$ outline for allocating Unit ensureOrGrow",
          defineLines.exists(l =>
            l.contains("$helix_cold$") && l.contains("ensureOrGrow")
          )
        )
        assertTrue(
          "Expected $helix_cold$ outline for loop-header cEntry ensureOrGrowLoopHeader",
          defineLines.exists(l =>
            l.contains("$helix_cold$") && l.contains("ensureOrGrowLoopHeader")
          )
        )
        // Verify zero duplicate SSA parameter definitions in outlined `$helix_cold$` bodies
        // (regression check when `cEntry` carries block parameters / loop PHI nodes).
        val coldBodies = irByFile.flatMap {
          case (_, ir) =>
            val pat = "(?s)define [^\\n]*\\$helix_cold\\$[^\\n]+\\{.*?\\n\\}".r
            pat.findAllIn(ir).toSeq
        }
        assertTrue(
          "Expected non-empty $helix_cold$ bodies",
          coldBodies.nonEmpty
        )
        coldBodies.foreach { body =>
          val sigParams =
            "\\(([^)]*)\\)".r
              .findFirstMatchIn(body.linesIterator.next())
              .map(_.group(1))
              .getOrElse("")
          val paramRegs = "%_[0-9]+".r.findAllIn(sigParams).toSet
          val defRegs = "(?m)^\\s*(%_[0-9]+)\\s*=".r
            .findAllMatchIn(body)
            .map(_.group(1))
            .toSeq
          val dupWithParam = defRegs.filter(paramRegs.contains)
          assertTrue(
            s"Outlined cold sibling must not redefine parameter SSA regs (${dupWithParam.mkString(",")}):\n$body",
            dupWithParam.isEmpty
          )
        }

        // 2. Value-returning Boolean method & non-allocating Unit loop are NOT outlined.
        val checkAsciiColdLines = defineLines.filter(l =>
          l.contains("$helix_cold$") && l.contains("checkAsciiValue")
        )
        assertTrue(
          s"Value-returning checkAsciiValue must not be cold-outlined, found:\n${checkAsciiColdLines.mkString("\n")}",
          checkAsciiColdLines.isEmpty
        )
        assertFalse(
          "Non-allocating Unit updateLoopNoAlloc must not be cold-outlined",
          defineLines.exists(l =>
            l.contains("$helix_cold$") && l.contains("updateLoopNoAlloc")
          )
        )

        // 3. Cross-TU compact helper imported as `available_externally` with zero `!dbg`.
        val availFns = irByFile.flatMap {
          case (_, ir) =>
            val pat = "(?s)define available_externally [^\\n]+\\{.*?\\n\\}".r
            pat.findAllIn(ir).toSeq
        }
        assertTrue(
          "Expected at least one cross-TU `define available_externally` helper under Helix LTO.None",
          availFns.nonEmpty
        )
        availFns.foreach { fnIr =>
          assertFalse(
            s"`available_externally` helper must carry zero !dbg metadata:\n$fnIr",
            fnIr.contains("!dbg") || fnIr.contains("llvm.dbg.")
          )
        }
    }
  }

  @Test def helixSimdAlignmentAndTargetFeaturesPreserved(): Unit = {
    import scala.scalanative.build.{GC, LTO, Mode}

    val sources = Map(
      "Main.scala" ->
        """|import scala.scalanative.annotation._
           |import scala.scalanative.annotation.TargetFeature._
           |import scala.scalanative.simd._
           |import scala.scalanative.unsafe._
           |
           |object Featured {
           |  @noinline @targetFeatures(X86.avx, "v")
           |  def checkAndAdd(ptr: Ptr[Int], n: Int): Int = {
           |    if (n < 0) throw new IllegalArgumentException("neg: " + n)
           |    val loaded = Int32x4.load(ptr)
           |    val sum = loaded + Int32x4.splat(n)
           |    sum.storeAligned(ptr)
           |    sum(0)
           |  }
           |}
           |
           |object Main {
           |  @noinline def simdLoadStore(ptr: Ptr[Int], v: Int32x4): Int = {
           |    val loaded = Int32x4.load(ptr)
           |    (loaded + v).storeAligned(ptr)
           |    loaded(0)
           |  }
           |
           |  def main(args: Array[String]): Unit = {
           |    val p = stackalloc[Int](4)
           |    println(simdLoadStore(p, Int32x4.splat(args.length)))
           |    println(Featured.checkAndAdd(p, args.length))
           |  }
           |}
           |""".stripMargin
    )

    codegen(
      entry = "Main",
      sources = sources,
      setupConfig = _.withTargetTriple("x86_64-unknown-linux-gnu")
        .withGC(GC.helix)
        .withMode(Mode.releaseFast)
        .withLTO(LTO.none)
        .withMultithreading(true)
        .withEmitTextualIR(true)
    ) {
      case (_, _, outfiles) =>
        val ir = emittedIr(outfiles)
        val simdLines = functionLines(ir, "5Main$D13simdLoadStore")
        val loadLines = simdLines.filter(_.contains("load <4 x i32>, ptr"))
        val storeLines = simdLines.filter(_.contains("store <4 x i32>"))
        assertEquals(
          s"Expected exactly one SIMD vector load:\n${simdLines.mkString("\n")}",
          1,
          loadLines.size
        )
        assertTrue(
          s"Helix lowering must preserve align 4 on unaligned SIMD load: ${loadLines.head}",
          loadLines.head.contains("align 4")
        )
        assertEquals(
          s"Expected exactly one SIMD vector store:\n${simdLines.mkString("\n")}",
          1,
          storeLines.size
        )
        assertTrue(
          s"Helix lowering must preserve align 16 on aligned SIMD store: ${storeLines.head}",
          storeLines.head.contains("align 16")
        )
        val defineLines =
          ir.linesIterator.filter(_.startsWith("define ")).toSeq
        assertFalse(
          "@targetFeatures method must not be cold-outlined under Helix",
          defineLines.exists(l =>
            l.contains("$helix_cold$") && l.contains("checkAndAdd")
          )
        )
        assertFalse(
          "@targetFeatures method must not be emitted as available_externally",
          defineLines.exists(l =>
            l.startsWith("define available_externally") &&
              l.contains("checkAndAdd")
          )
        )
    }
  }

  @Test def helixWave3VerifierAndLoopVersioningSoundnessContract(): Unit = {
    import scala.concurrent.Await
    import scala.concurrent.duration._
    import scala.scalanative.build.BuildThreads.Implicits.global

    val sources = Map(
      "Main.scala" ->
        """|final class W3Node(val v: Int, var next: W3Node)
           |final class W3Cell(var value: AnyRef)
           |object W3Singleton
           |object Main {
           |  @noinline def walkList(head: W3Node): Int = {
           |    var cur = head
           |    var sum = 0
           |    while (cur != null) {
           |      sum += cur.v
           |      cur = cur.next
           |    }
           |    sum
           |  }
           |  @noinline def storeImmortal(c: W3Cell): Unit = {
           |    c.value = "wave3-static-literal"
           |  }
           |  def main(args: Array[String]): Unit = {
           |    val n2 = new W3Node(2, null)
           |    val n1 = new W3Node(1, n2)
           |    val c = new W3Cell(W3Singleton)
           |    storeImmortal(c)
           |    println((walkList(n1), c.value))
           |  }
           |}
           |""".stripMargin
    )

    def findDefn(defns: Seq[nir.Defn], method: String): nir.Defn.Define =
      defns
        .collectFirst {
          case d: nir.Defn.Define
              if d.name.owner == nir.Global.Top("Main$") &&
                (d.name.sig.unmangled match {
                  case nir.Sig.Method(`method`, _, _) => true
                  case _                              => false
                }) =>
            d
        }
        .getOrElse(sys.error(s"missing Main$$.$method"))

    def hasExternCall(insts: Seq[nir.Inst], sym: String): Boolean =
      insts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Call(_, nir.Val.Global(n: nir.Global.Member, _), _),
              _
            ) =>
          n.sig.unmangled == nir.Sig.Extern(sym)
        case _ => false
      }

    // Part 1 & 2 & 3: Compressed MT ReleaseFast
    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withBaseName("Main")
        .withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) { (config, optimized) =>
      val proxies =
        GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
      implicit val platform: PlatformInfo = PlatformInfo(config)
      implicit val metadata: Metadata =
        new Metadata(optimized, config, proxies)
      implicit val logger: build.Logger = config.logger

      val origGenerated = Generate(
        build.ScalaNative.encodedMainClass(config),
        optimized.defns ++ proxies
      )
      val loweredDefns =
        Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

      // (1) Mode 3b uncounted MT loop: fastLatchL excluded from FastClusterRecord.blockIds
      // so loop-carried `cur = cur.next` retains pin protection across strip-refill safepoint.
      val walkOrig = findDefn(origGenerated, "walkList")
      val walkLow = findDefn(loweredDefns, "walkList")
      HelixBarrierVerifier.verify(walkLow, walkOrig.insts, walkLow.insts)
      assertTrue(
        "Mode 3b uncounted MT linked-list loop must retain pin_ref_reg protection",
        hasExternCall(walkLow.insts, "scalanative_GC_helix_pin_ref_reg") ||
          hasExternCall(
            walkLow.insts,
            "scalanative_GC_helix_pin_ref_reg_nonnull"
          )
      )

      // (2) Val.Global with knownHeapOnly = true must NOT take heapOnly shortcut
      val analysis = HelixLoweringAnalysis.analyze(_ => false, _ => true)
      val compLow = new HelixCompressedLowering(metadata, () => analysis)
      implicit val fresh: nir.Fresh = nir.Fresh()
      implicit val pos: nir.SourcePosition = nir.SourcePosition.NoPosition
      implicit val scopeId: nir.ScopeId = nir.ScopeId.TopLevel
      val encBuf = new nir.InstructionBuilder()
      val staticGlobal =
        nir.Val.Global(nir.Global.Top("W3Singleton$"), nir.Type.Ptr)
      compLow.genEncodeCompressedRef(
        encBuf,
        origVal = staticGlobal,
        storeVal = staticGlobal,
        slotTy = nir.Rt.Object,
        unwind = nir.Next.None,
        needsPin = false,
        knownNonNull = true,
        knownHeapOnly = true
      )
      val encInsts = encBuf.toSeq
      val loadedStaticBase = encInsts.exists {
        case nir.Inst.Let(
              _,
              nir.Op.Elem(
                _,
                _,
                Seq(
                  nir.Val.Int(0),
                  HelixBarriers.GCHelixStateStaticDecodeBaseIdx
                )
              ),
              _
            ) =>
          true
        case _ => false
      }
      assertTrue(
        s"genEncodeCompressedRef must force heapOnly=false for Val.Global even when knownHeapOnly=true:\n${encInsts.mkString("\n")}",
        loadedStaticBase
      )

      // (3) Op.Insert aggregate escape in HelixLoopVersioning.forwardDeps must prevent
      // marking the inserted reference load as iteration-confined.
      val hl = new HelixLowering(
        metadata,
        () => analysis,
        generateLocalVariables = false
      )
      val f2 = nir.Fresh()
      val entryL = f2()
      val hdrL = f2()
      val bodyL = f2()
      val latchL = f2()
      val exitL = f2()
      val arrParam = nir.Val.Local(
        f2(),
        nir.Type.Ref(
          nir.Global.Top("scala.scalanative.runtime.ObjectArray"),
          exact = true,
          nullable = false
        )
      )
      val nParam = nir.Val.Local(f2(), nir.Type.Int)
      val idxParam = nir.Val.Local(f2(), nir.Type.Int)
      val condId = f2()
      val loadId = f2()
      val structTy = nir.Type.StructValue(Seq(nir.Rt.Object, nir.Type.Int))
      val agg1Id = f2()
      val agg2Id = f2()
      val hitId = f2()
      val nextIdxId = f2()
      val exitAggParam = nir.Val.Local(f2(), structTy)
      val synthName = nir.Global
        .Top("Main$")
        .member(
          nir.Sig.Method(
            "synthInsertEscape",
            Seq(arrParam.ty, nir.Type.Int, structTy)
          )
        )
      val synthInsts = Seq(
        nir.Inst.Label(entryL, Seq(arrParam, nParam)),
        nir.Inst.Jump(nir.Next.Label(hdrL, Seq(nir.Val.Int(0)))),
        nir.Inst.Label(hdrL, Seq(idxParam)),
        nir.Inst.Let(
          condId,
          nir.Op.Comp(nir.Comp.Slt, nir.Type.Int, idxParam, nParam),
          nir.Next.None
        ),
        nir.Inst.If(
          nir.Val.Local(condId, nir.Type.Bool),
          nir.Next.Label(bodyL, Nil),
          nir.Next.Label(exitL, Seq(nir.Val.Zero(structTy)))
        ),
        nir.Inst.Label(bodyL, Nil),
        nir.Inst.Let(
          loadId,
          nir.Op.Arrayload(nir.Rt.Object, arrParam, idxParam),
          nir.Next.None
        ),
        nir.Inst.Let(
          agg1Id,
          nir.Op.Insert(
            nir.Val.Zero(structTy),
            nir.Val.Local(loadId, nir.Rt.Object),
            Seq(0)
          ),
          nir.Next.None
        ),
        nir.Inst.Let(
          agg2Id,
          nir.Op.Insert(nir.Val.Local(agg1Id, structTy), idxParam, Seq(1)),
          nir.Next.None
        ),
        nir.Inst.Let(
          hitId,
          nir.Op.Comp(
            nir.Comp.Ine,
            nir.Rt.Object,
            nir.Val.Local(loadId, nir.Rt.Object),
            nir.Val.Null
          ),
          nir.Next.None
        ),
        nir.Inst.If(
          nir.Val.Local(hitId, nir.Type.Bool),
          nir.Next.Label(exitL, Seq(nir.Val.Local(agg2Id, structTy))),
          nir.Next.Label(latchL, Nil)
        ),
        nir.Inst.Label(latchL, Nil),
        nir.Inst.Let(
          nextIdxId,
          nir.Op.Bin(nir.Bin.Iadd, nir.Type.Int, idxParam, nir.Val.Int(1)),
          nir.Next.None
        ),
        nir.Inst.Jump(
          nir.Next.Label(hdrL, Seq(nir.Val.Local(nextIdxId, nir.Type.Int)))
        ),
        nir.Inst.Label(exitL, Seq(exitAggParam)),
        nir.Inst.Ret(exitAggParam)
      )
      val synthDefn = nir.Defn.Define(
        nir.Attrs.None,
        synthName,
        nir.Type.Function(
          Seq(arrParam.ty, nir.Type.Int),
          structTy
        ),
        synthInsts
      )
      val lvRes = HelixLoopVersioning.rewrite(
        synthDefn,
        synthInsts,
        f2,
        hasYieldPoints = true,
        hl
      )
      assertTrue(
        "Synthetic counted loop with Op.Insert must be versioned into fast blocks",
        lvRes.mustNotEvacFastBlocks.nonEmpty
      )
      val fastArrayLoadIds = lvRes.insts.collect {
        case nir.Inst.Let(id, _: nir.Op.Arrayload, _) => id
      }.toSet
      assertTrue(
        s"Arrayload escaping via Op.Insert -> exit must NOT be marked iteration-confined: ${lvRes.iterationConfinedFastRefLoads}",
        lvRes.iterationConfinedFastRefLoads.intersect(fastArrayLoadIds).isEmpty
      )
    }

    // (4) HelixBarrierVerifier.isImmortalValChain must accept > 8-hop Copy chains
    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withBaseName("Main")
        .withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(false))
    ) { (config, optimized) =>
      val proxies =
        GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
      implicit val platform: PlatformInfo = PlatformInfo(config)
      implicit val metadata: Metadata =
        new Metadata(optimized, config, proxies)
      implicit val logger: build.Logger = config.logger

      val origGenerated = Generate(
        build.ScalaNative.encodedMainClass(config),
        optimized.defns ++ proxies
      )
      val loweredDefns =
        Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

      val immOrig = findDefn(origGenerated, "storeImmortal")
      val immLow = findDefn(loweredDefns, "storeImmortal")
      var chainedStores = 0
      val chainedInsts = immLow.insts.flatMap {
        case st @ nir.Inst.Let(
              stId,
              nir.Op.Store(sTy, ptr, v, ord, acc, align),
              unw
            ) if acc == nir.MemoryAccess.Field =>
          chainedStores += 1
          val p = st.pos
          val sc = st.scopeId
          val copies = new scala.collection.mutable.ArrayBuffer[nir.Inst]()
          var cur: nir.Val = v
          for (step <- 0 until 12) {
            val nextId = nir.Local(995000L + step)
            copies += nir.Inst.Let(nextId, nir.Op.Copy(cur), nir.Next.None)(
              p,
              sc
            )
            cur = nir.Val.Local(nextId, v.ty)
          }
          copies += nir.Inst.Let(
            stId,
            nir.Op.Store(sTy, ptr, cur, ord, acc, align),
            unw
          )(p, sc)
          copies.toSeq
        case other => Seq(other)
      }
      assertEquals(
        "Expected exactly one field store in storeImmortal",
        1,
        chainedStores
      )
      HelixBarrierVerifier.verify(immLow, immOrig.insts, chainedInsts)
    }
  }

  @Test def helixCompactStringLoopVersioningModuleHoistCachedEvacAndColdBarriers()
      : Unit = {
    val sources = Map(
      "Main.scala" ->
        """import scala.scalanative.runtime.Intrinsics
          |
          |final class Box(var v: AnyRef)
          |final class Chain(var a: Box, var b: Box, var c: Box)
          |
          |final class WideRecord @noinline() (
          |    val f0: AnyRef,
          |    val f1: AnyRef,
          |    val f2: AnyRef,
          |    val f3: AnyRef,
          |    val f4: AnyRef,
          |    val f5: AnyRef,
          |    val f6: AnyRef,
          |    val f7: AnyRef
          |)
          |
          |final class PostSafepointCtor @noinline() (val a: AnyRef, bIn: AnyRef) {
          |  var b: AnyRef = null
          |  Main.barrierHook()
          |  b = bIn
          |}
          |
          |object Sentinel {
          |  val tag: Int = System.nanoTime().toInt | 1
          |}
          |
          |final class Node(val head: AnyRef, val next: AnyRef)
          |
          |object InitHolder {
          |  val arr: Array[AnyRef] = Array[AnyRef](new Box("a"), new Box("b"), new Box("c"))
          |}
          |
          |object Main {
          |  @noinline def hasAsciiUpper(s: String): Boolean = {
          |    var i = 0
          |    var found = false
          |    while (i < s.length) {
          |      val ch = s.charAt(i)
          |      if (ch > 0x7f) return false
          |      if (ch >= 'A' && ch <= 'Z') found = true
          |      i += 1
          |    }
          |    found
          |  }
          |
          |  @noinline def lowerAsciiMultiExit(key: String): String = {
          |    var i = 0
          |    var upper = false
          |    while (i < key.length) {
          |      val c = key.charAt(i)
          |      if (c >= 0x80) return key.toLowerCase
          |      if (c >= 'A' && c <= 'Z') upper = true
          |      i += 1
          |    }
          |    if (!upper) key else key.toLowerCase
          |  }
          |
          |  @noinline def countNodes(start: AnyRef): Int = {
          |    var cur = start
          |    var n = 0
          |    while (cur ne Sentinel) {
          |      n += 1
          |      cur = cur.asInstanceOf[Node].next
          |    }
          |    n
          |  }
          |
          |  @noinline def matchChain(ch: Chain, target: AnyRef): Int = {
          |    val a = ch.a
          |    if (a != null && (a.v eq target)) return 1
          |    val b = ch.b
          |    if (b != null && (b.v eq target)) return 2
          |    val c = ch.c
          |    if (c != null && (c.v eq target)) return 3
          |    0
          |  }
          |
          |  @noinline def failWithBox(b: Box): Nothing = {
          |    val v = b.v
          |    throw new IllegalArgumentException(if (v eq null) "null" else v.toString)
          |  }
          |
          |  var sink: Int = 0
          |  @noinline def barrierHook(): Unit = { sink += 1 }
          |  @noinline def makeWideRecord(a: AnyRef, b: AnyRef): WideRecord =
          |    new WideRecord(a, b, a, b, a, b, a, b)
          |  @noinline def makeWideRecord2(a: AnyRef, b: AnyRef): WideRecord =
          |    new WideRecord(b, a, b, a, b, a, b, a)
          |  @noinline def makePostSafepointCtor(a: AnyRef, b: AnyRef): PostSafepointCtor =
          |    new PostSafepointCtor(a, b)
          |  @noinline def makePostSafepointCtor2(a: AnyRef, b: AnyRef): PostSafepointCtor =
          |    new PostSafepointCtor(b, a)
          |
          |  def main(args: Array[String]): Unit = {
          |    val s = if (args.length > 0) args(0) else "Content-Type"
          |    val b1 = new Box(args)
          |    val b2 = new Box(new Object)
          |    val b3 = new Box(s)
          |    if (args.length > 1) b1.v = b2
          |    val n2 = new Node(b2, Sentinel)
          |    val n1 = new Node(b1, n2)
          |    val ch = new Chain(b1, b2, b3)
          |    println(hasAsciiUpper(s))
          |    println(lowerAsciiMultiExit(s))
          |    println(countNodes(n1))
          |    println(matchChain(ch, b3.v))
          |    println(InitHolder.arr.length)
          |    val wr = if (args.length > 2) makeWideRecord(b1, b2) else makeWideRecord2(b1, b2)
          |    println(wr.f7)
          |    val psc = if (args.length > 3) makePostSafepointCtor(b1, b2) else makePostSafepointCtor2(b1, b2)
          |    println(psc.b)
          |    if (args.length == 999) failWithBox(if (args.length > 500) b1 else b2)
          |  }
          |}
          |""".stripMargin
    )

    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withBaseName("Main")
        .withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) { (config, optimized) =>
      import scala.concurrent.Await
      import scala.concurrent.ExecutionContext.Implicits.global
      import scala.concurrent.duration._
      val proxies =
        GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
      implicit val platform: PlatformInfo = PlatformInfo(config)
      implicit val metadata: Metadata =
        new Metadata(optimized, config, proxies)
      implicit val logger: build.Logger = config.logger

      val origGenerated = Generate(
        build.ScalaNative.encodedMainClass(config),
        optimized.defns ++ proxies
      )
      val loweredDefns =
        Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

      def findDefnByName(defns: Seq[nir.Defn], sub: String): nir.Defn.Define =
        defns
          .collectFirst {
            case d: nir.Defn.Define if d.name.show.contains(sub) => d
          }
          .getOrElse(sys.error(s"Missing defn containing $sub"))

      // 1. Compact-string charAt loop (`Op.Load(Byte|Char)`) is versioned
      val upperOrig = findDefnByName(origGenerated, "hasAsciiUpper")
      val upperLow = findDefnByName(loweredDefns, "hasAsciiUpper")
      HelixBarrierVerifier.verify(upperLow, upperOrig.insts, upperLow.insts)
      val upperEvacLoads = upperLow.insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Elem(
                _,
                nir.Val.Global(g, _),
                Seq(_, nir.Val.Int(idx))
              ),
              _
            )
            if g == HelixBarriers.GCHelixStateName && idx == HelixBarriers.GCHelixStateEvacIdx.value =>
          true
        case _ => false
      }
      assertTrue(
        s"hasAsciiUpper should be loop-versioned with evacActive gate, got $upperEvacLoads evac field GEPs",
        upperEvacLoads >= 1
      )
      // Verify the fast loop was strip-mined (contains fastLatch/refill counter sub by 1 or strip compare)
      val upperLabels = upperLow.insts.count(_.isInstanceOf[nir.Inst.Label])
      assertTrue(
        s"hasAsciiUpper should contain cloned fast/slow versioned loop blocks (labels=$upperLabels)",
        upperLabels >= 10
      )

      // 1b. Multi-exit compact-string loop (`lowerAsciiMultiExit`, matching
      // `HttpMultiMap.lower`: OOB exit using liveOut `i`, early return exit,
      // and post-loop exit with `upper` + pre-loop length==0 bypass) is versioned
      val lowerOrig = findDefnByName(origGenerated, "lowerAsciiMultiExit")
      val lowerLow = findDefnByName(loweredDefns, "lowerAsciiMultiExit")
      HelixBarrierVerifier.verify(lowerLow, lowerOrig.insts, lowerLow.insts)
      val lowerLabels = lowerLow.insts.count(_.isInstanceOf[nir.Inst.Label])
      assertTrue(
        s"lowerAsciiMultiExit multi-exit compact-string loop should be loop-versioned (labels=$lowerLabels)",
        lowerLabels >= 12
      )

      // 2. Non-constant header Op.Module loop (`countNodes`) hoists Sentinel and versions loop
      val countOrig = findDefnByName(origGenerated, "countNodes")
      val countLow = findDefnByName(loweredDefns, "countNodes")
      HelixBarrierVerifier.verify(countLow, countOrig.insts, countLow.insts)
      val sentinelLoadCalls = countLow.insts.count {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
            if g.show.contains("Sentinel$") && g.show.contains("load") =>
          true
        case _ => false
      }
      assertEquals(
        s"countNodes should hoist Sentinel module load out of the versioned loop (expected 1 cold load call)",
        1,
        sentinelLoadCalls
      )

      // 3. Multi-LVB nullable chain (`matchChain`) hoists and reuses cachedIsEvac
      val chainOrig = findDefnByName(origGenerated, "matchChain")
      val chainLow = findDefnByName(loweredDefns, "matchChain")
      HelixBarrierVerifier.verify(chainLow, chainOrig.insts, chainLow.insts)
      val chainEvacLoads = chainLow.insts.count {
        case nir.Inst.Let(
              _,
              nir.Op.Elem(
                _,
                nir.Val.Global(g, _),
                Seq(_, nir.Val.Int(idx))
              ),
              _
            )
            if g == HelixBarriers.GCHelixStateName && idx == HelixBarriers.GCHelixStateEvacIdx.value =>
          true
        case _ => false
      }
      assertEquals(
        s"matchChain should hoist a single cached evacActive load across all 6 nullable field loads, got $chainEvacLoads",
        1,
        chainEvacLoads
      )

      // 4. Cold neverReturns method (`failWithBox`) uses compact 1-call cold ref load
      val failOrig = findDefnByName(origGenerated, "failWithBox")
      val failLow = findDefnByName(loweredDefns, "failWithBox")
      HelixBarrierVerifier.verify(failLow, failOrig.insts, failLow.insts)
      val failCompactLoadCalls = failLow.insts.count {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
            if g == HelixBarriers.GCHelixLoadRefCompressedColdName ||
              g == HelixBarriers.GCHelixLoadBarrierFastName =>
          true
        case _ => false
      }
      assertTrue(
        s"failWithBox (neverReturns) should use compact scalanative_GC_helix_load_ref_compressed_cold / load_barrier_fast, got $failCompactLoadCalls",
        failCompactLoadCalls >= 1
      )

      // 5. Non-module direct Object-subclass constructor (`WideRecord.<init>`)
      // elides SATB barriers on pre-safepoint field stores while keeping card marks,
      // whereas post-safepoint store in `PostSafepointCtor.<init>` retains SATB.
      def countSatbCalls(insts: Seq[nir.Inst]): Int =
        insts.count {
          case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
              if g == HelixBarriers.GCHelixSatbBarrierName ||
                g == HelixBarriers.GCHelixSatbBarrierWideName ||
                g == HelixBarriers.GCHelixSatbFastName ||
                g == HelixBarriers.GCHelixSatbWideFastName =>
            true
          case _ => false
        }
      val wideCtorOrigOpt = origGenerated.collectFirst {
        case d: nir.Defn.Define
            if d.name.top == nir.Global.Top(
              "WideRecord"
            ) && d.name.sig.isCtor =>
          d
      }
      assertTrue(
        "WideRecord.<init> must remain defined as a standalone constructor (non-vacuous test)",
        wideCtorOrigOpt.isDefined
      )
      wideCtorOrigOpt.foreach { wideCtorOrig =>
        val wideCtorLow = loweredDefns.collectFirst {
          case d: nir.Defn.Define if d.name == wideCtorOrig.name => d
        }.get
        HelixBarrierVerifier.verify(
          wideCtorLow,
          wideCtorOrig.insts,
          wideCtorLow.insts
        )
        assertEquals(
          "WideRecord.<init> must elide all pre-safepoint SATB barriers on freshly zeroed this",
          0,
          countSatbCalls(wideCtorLow.insts)
        )
        val wideCardLoads = wideCtorLow.insts.count {
          case nir.Inst.Let(
                _,
                nir.Op.Elem(
                  _,
                  nir.Val.Global(g, _),
                  Seq(_, nir.Val.Int(idx))
                ),
                _
              )
              if g == HelixBarriers.GCHelixStateName && idx == HelixBarriers.GCHelixStateCardTableBiasIdx.value =>
            true
          case _ => false
        }
        assertTrue(
          s"WideRecord.<init> must preserve generational card marks even when eliding SATB, got $wideCardLoads",
          wideCardLoads >= 1
        )
      }
      val postSfOrigOpt = origGenerated.collectFirst {
        case d: nir.Defn.Define
            if d.name.top == nir.Global.Top(
              "PostSafepointCtor"
            ) && d.name.sig.isCtor =>
          d
      }
      assertTrue(
        "PostSafepointCtor.<init> must remain defined as a standalone constructor (non-vacuous test)",
        postSfOrigOpt.isDefined
      )
      postSfOrigOpt.foreach { postSfOrig =>
        val postSfLow = loweredDefns.collectFirst {
          case d: nir.Defn.Define if d.name == postSfOrig.name => d
        }.get
        HelixBarrierVerifier.verify(
          postSfLow,
          postSfOrig.insts,
          postSfLow.insts
        )
        assertTrue(
          "PostSafepointCtor.<init> must retain SATB barrier for field store after safepoint call",
          countSatbCalls(postSfLow.insts) >= 1
        )
        // Negative Gate-A oracle: stripping the post-safepoint SATB call must
        // be rejected by HelixBarrierVerifier with rule V3.
        val strippedSatbInsts = postSfLow.insts.filterNot {
          case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
              if g == HelixBarriers.GCHelixSatbBarrierName ||
                g == HelixBarriers.GCHelixSatbBarrierWideName ||
                g == HelixBarriers.GCHelixSatbFastName ||
                g == HelixBarriers.GCHelixSatbWideFastName =>
            true
          case _ => false
        }
        val ex = assertThrows(
          classOf[HelixBarrierVerificationException],
          () =>
            HelixBarrierVerifier.verify(
              postSfLow,
              postSfOrig.insts,
              strippedSatbInsts
            )
        )
        assertEquals(
          "Stripping post-safepoint SATB in PostSafepointCtor.<init> must fail V3",
          "V3",
          ex.rule
        )
      }
    }
  }

  @Test def helixUnescapedFreshNullSlotCrossSafepointSatbElisionAndPtrRtti()
      : Unit = {
    val sources = Map(
      "Main.scala" ->
        """import scala.scalanative.runtime.RawPtr
          |import scala.scalanative.unsafe.Ptr
          |final class ItemBox(val tag: Int)
          |class BaseRawWrap(val raw: RawPtr)
          |class SubRawWrap(r: RawPtr, var extraRaw: RawPtr) extends BaseRawWrap(r)
          |final class MutableRawWrap(var raw: RawPtr)
          |final class VolatileRawWrap(@volatile var raw: RawPtr)
          |final class RawWithRefWrap(val raw: RawPtr, val ref: AnyRef)
          |object Main {
          |  var sink: Int = 0
          |  var sinkRef: AnyRef = null
          |  @noinline def makeBox(x: Int): ItemBox = {
          |    sink += x
          |    new ItemBox(x)
          |  }
          |  @noinline def escapeArr(a: Array[ItemBox]): Int = a.length
          |  @noinline def takePtr(p: Ptr[Byte]): Ptr[Byte] = p
          |
          |  @noinline def sideEffect(x: Int): Int = {
          |    sink += x
          |    x
          |  }
          |
          |  @noinline def buildFreshArrayAcrossSafepoints(n: Int): Array[ItemBox] = {
          |    val arr = new Array[ItemBox](if (n > 3) n else 3)
          |    arr(0) = makeBox(n)
          |    if (sideEffect(n) > 0) {
          |      arr(1) = makeBox(n + 1)
          |    }
          |    arr(2) = makeBox(n + 2)
          |    arr
          |  }
          |
          |  @noinline def overwriteSlotAcrossSafepoint(n: Int): Array[ItemBox] = {
          |    val arr = new Array[ItemBox](if (n > 2) n else 2)
          |    arr(0) = makeBox(n)
          |    if (sideEffect(n) > 0) {
          |      arr(0) = makeBox(n + 1)
          |    }
          |    arr
          |  }
          |
          |  @noinline def storeAfterEscapeAcrossSafepoint(n: Int): Array[ItemBox] = {
          |    val arr = new Array[ItemBox](if (n > 2) n else 2)
          |    arr(0) = makeBox(n)
          |    val _ = escapeArr(arr)
          |    arr(1) = makeBox(n + 1)
          |    arr
          |  }
          |
          |  @noinline def selfRefStoreAcrossSafepoint(n: Int): Array[AnyRef] = {
          |    val arr = new Array[AnyRef](if (n > 3) n else 3)
          |    arr(0) = makeBox(n)
          |    arr(1) = arr
          |    arr(2) = makeBox(n + 1)
          |    arr
          |  }
          |
          |  def main(args: Array[String]): Unit = {
          |    val a = buildFreshArrayAcrossSafepoints(args.length)
          |    val b = overwriteSlotAcrossSafepoint(args.length)
          |    val c = storeAfterEscapeAcrossSafepoint(args.length)
          |    val d = selfRefStoreAcrossSafepoint(args.length)
          |    val p: Ptr[Byte] = null
          |    val p2 = takePtr(p)
          |    val rw1 = new BaseRawWrap(null)
          |    val rw2 = new SubRawWrap(null, null)
          |    val rw3 = new MutableRawWrap(null)
          |    val rw4 = new VolatileRawWrap(null)
          |    val rw5 = new RawWithRefWrap(null, a)
          |    rw2.extraRaw = rw1.raw
          |    rw3.raw = rw1.raw
          |    rw4.raw = rw1.raw
          |    sinkRef = Array[AnyRef](rw1, rw2, rw3, rw4, rw5)
          |    if (a(0).tag + b(0).tag + c(1).tag == -999 && d(0) != null && d(1) != null && d(2) != null && p2 != null &&
          |        sinkRef != null)
          |      println("x")
          |  }
          |}
          |""".stripMargin
    )

    Seq(true, false).foreach { compressed =>
      optimize(
        entry = "Main",
        sources = sources,
        setupConfig = _.withBaseName("Main")
          .withGC(build.GC.helix)
          .withMode(build.Mode.releaseFast)
          .withMultithreading(true)
          .withOptimize(true)
          .withGarbageCollectorConfig(_.withCompressedReferences(compressed))
      ) { (config, optimized) =>
        import scala.concurrent.Await
        import scala.concurrent.ExecutionContext.Implicits.global
        import scala.concurrent.duration._
        val proxies =
          GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
        implicit val platform: PlatformInfo = PlatformInfo(config)
        implicit val metadata: Metadata =
          new Metadata(optimized, config, proxies)
        implicit val logger: build.Logger = config.logger

        val origGenerated = Generate(
          build.ScalaNative.encodedMainClass(config),
          optimized.defns ++ proxies
        )
        val loweredDefns =
          Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

        def findDefnByName(defns: Seq[nir.Defn], sub: String): nir.Defn.Define =
          defns
            .collectFirst {
              case d: nir.Defn.Define if d.name.show.contains(sub) => d
            }
            .getOrElse(sys.error(s"Missing defn containing $sub"))

        def countSatbCalls(insts: Seq[nir.Inst]): Int =
          insts.count {
            case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
                if g == HelixBarriers.GCHelixSatbBarrierName ||
                  g == HelixBarriers.GCHelixSatbBarrierWideName ||
                  g == HelixBarriers.GCHelixSatbFastName ||
                  g == HelixBarriers.GCHelixSatbWideFastName =>
              true
            case _ => false
          }

        def countCardLoads(insts: Seq[nir.Inst]): Int =
          insts.count {
            case nir.Inst.Let(
                  _,
                  nir.Op.Elem(
                    _,
                    nir.Val.Global(g, _),
                    Seq(_, nir.Val.Int(idx))
                  ),
                  _
                )
                if g == HelixBarriers.GCHelixStateName &&
                  (idx == HelixBarriers.GCHelixStateCardTableBiasIdx.value ||
                  idx == HelixBarriers.GCHelixStateCardTableIdx.value) =>
              true
            case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
                if g == HelixBarriers.GCHelixCardFastName =>
              true
            case _ => false
          }

        def stripSatbCalls(insts: Seq[nir.Inst]): Seq[nir.Inst] =
          insts.filterNot {
            case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
                if g == HelixBarriers.GCHelixSatbBarrierName ||
                  g == HelixBarriers.GCHelixSatbBarrierWideName ||
                  g == HelixBarriers.GCHelixSatbFastName ||
                  g == HelixBarriers.GCHelixSatbWideFastName =>
              true
            case _ => false
          }

        // Turns each inline encode of a pinned reference into one call of a late
        // encode helper, as precise stack scanning emits it; also returns the ids
        // of those calls.
        def withLateEncodes(
            insts: Seq[nir.Inst]
        ): (Seq[nir.Inst], Seq[nir.Local]) = {
          val ops = insts.collect {
            case nir.Inst.Let(id, op, _) => id -> op
          }.toMap
          def from(v: nir.Val)(
              operand: PartialFunction[nir.Op, nir.Val]
          ): Option[nir.Val] = v match {
            case nir.Val.Local(id, _) => ops.get(id).collect(operand)
            case _                    => None
          }
          val dead = Set.newBuilder[nir.Local]
          val encodes = Seq.newBuilder[nir.Local]
          val helper = HelixBarriers.LateRefHelper.encode(
            HelixBarriers.LateRefHelper.HeapOnly,
            nonNull = true
          )
          val rewritten = insts.flatMap {
            case let @ nir.Inst.Let(
                  id,
                  nir.Op.Conv(nir.Conv.Trunc, nir.Type.Int, shifted),
                  _
                ) =>
              val source = for {
                offset <- from(shifted) {
                  case nir.Op.Bin(nir.Bin.Lshr, _, v, _) => v
                }
                addr <- from(offset) {
                  case nir.Op.Bin(nir.Bin.Isub, _, v, _) => v
                }
                pinned <- from(addr) {
                  case nir.Op.Conv(nir.Conv.Ptrtoint, _, v) => v
                }
                ptr <- from(pinned) {
                  case nir.Op.Call(_, nir.Val.Global(pin, _), Seq(v))
                      if pin.show.contains("pin_ref_reg") =>
                    v
                }
                ref <- from(ptr) {
                  case nir.Op.Conv(nir.Conv.Bitcast, _, v) => v
                }
              } yield {
                Seq(shifted, offset, addr, pinned).foreach {
                  case nir.Val.Local(l, _) => dead += l
                  case _                   => ()
                }
                ref
              }
              source.fold(Seq[nir.Inst](let)) { ref =>
                encodes += id
                val obj = nir.Local(id.id + 1000000000L)
                Seq(
                  nir.Inst.Let(
                    obj,
                    nir.Op.Conv(nir.Conv.Bitcast, nir.Rt.Object, ref),
                    nir.Next.None
                  )(let.pos, let.scopeId),
                  nir.Inst.Let(
                    id,
                    nir.Op.Call(
                      helper.sig,
                      helper.value,
                      Seq(nir.Val.Local(obj, nir.Rt.Object))
                    ),
                    nir.Next.None
                  )(let.pos, let.scopeId)
                )
              }
            case inst => Seq(inst)
          }
          val unused = dead.result()
          (
            rewritten.filter {
              case nir.Inst.Let(id, _, _) => !unused(id)
              case _                      => true
            },
            encodes.result()
          )
        }

        // 1. Positive: non-escaping fresh array initializing distinct const slots
        // across safepoints elides all SATB barriers while preserving Card marks.
        val buildOrig =
          findDefnByName(origGenerated, "buildFreshArrayAcrossSafepoints")
        val buildLow =
          findDefnByName(loweredDefns, "buildFreshArrayAcrossSafepoints")
        HelixBarrierVerifier.verify(buildLow, buildOrig.insts, buildLow.insts)
        assertEquals(
          "buildFreshArrayAcrossSafepoints must elide SATB on all 3 distinct unwritten const array slots",
          0,
          countSatbCalls(buildLow.insts)
        )
        assertTrue(
          "buildFreshArrayAcrossSafepoints must preserve generational card marks after intervening safepoints",
          countCardLoads(buildLow.insts) >= 1
        )

        // 2. Negative: second write to the same const slot across a safepoint
        // must retain SATB, and stripping it must fail HelixBarrierVerifier.
        val overOrig =
          findDefnByName(origGenerated, "overwriteSlotAcrossSafepoint")
        val overLow =
          findDefnByName(loweredDefns, "overwriteSlotAcrossSafepoint")
        HelixBarrierVerifier.verify(overLow, overOrig.insts, overLow.insts)
        assertTrue(
          "overwriteSlotAcrossSafepoint must retain SATB barrier for second write to arr(0)",
          countSatbCalls(overLow.insts) >= 1
        )
        val exOver = assertThrows(
          classOf[HelixBarrierVerificationException],
          () =>
            HelixBarrierVerifier.verify(
              overLow,
              overOrig.insts,
              stripSatbCalls(overLow.insts)
            )
        )
        assertTrue(
          s"Stripping SATB on repeated slot overwrite must fail V3/V6, got ${exOver.rule}",
          exOver.rule == "V3" || exOver.rule == "V6"
        )

        // 3. Negative: writing an unwritten slot AFTER the array escapes to a call
        // must retain SATB, and stripping it must fail HelixBarrierVerifier.
        val escOrig =
          findDefnByName(origGenerated, "storeAfterEscapeAcrossSafepoint")
        val escLow =
          findDefnByName(loweredDefns, "storeAfterEscapeAcrossSafepoint")
        HelixBarrierVerifier.verify(escLow, escOrig.insts, escLow.insts)
        assertTrue(
          "storeAfterEscapeAcrossSafepoint must retain SATB barrier after escapeArr(arr)",
          countSatbCalls(escLow.insts) >= 1
        )
        val exEsc = assertThrows(
          classOf[HelixBarrierVerificationException],
          () =>
            HelixBarrierVerifier.verify(
              escLow,
              escOrig.insts,
              stripSatbCalls(escLow.insts)
            )
        )
        assertTrue(
          s"Stripping SATB after array escape must fail V3/V6, got ${exEsc.rule}",
          exEsc.rule == "V3" || exEsc.rule == "V6"
        )

        // 4. Self-reference store into an unwritten slot of an unescaped fresh
        // object after a safepoint (e.g. `Query$.<init>`) elides SATB on the
        // self-store itself (both compressed and wide) and kills unescaped state
        // so subsequent post-safepoint writes retain SATB.
        val selfOrig =
          findDefnByName(origGenerated, "selfRefStoreAcrossSafepoint")
        val selfLow =
          findDefnByName(loweredDefns, "selfRefStoreAcrossSafepoint")
        HelixBarrierVerifier.verify(selfLow, selfOrig.insts, selfLow.insts)
        assertEquals(
          s"selfRefStoreAcrossSafepoint (compressed=$compressed) must elide SATB on first & selfRef stores while retaining 1 SATB on afterSelf",
          1,
          countSatbCalls(selfLow.insts)
        )
        assertTrue(
          s"selfRefStoreAcrossSafepoint (compressed=$compressed) must preserve card marks after safepoints",
          countCardLoads(selfLow.insts) >= 1
        )
        val exSelf = assertThrows(
          classOf[HelixBarrierVerificationException],
          () =>
            HelixBarrierVerifier.verify(
              selfLow,
              selfOrig.insts,
              stripSatbCalls(selfLow.insts)
            )
        )
        assertTrue(
          s"Stripping SATB on store after self-reference must fail V3/V6 (compressed=$compressed), got ${exSelf.rule}",
          exSelf.rule == "V3" || exSelf.rule == "V6"
        )
        if (compressed) {
          // The same method with out-of-line encodes, as precise stack scanning
          // emits them: the encode call alone does not escape the object.
          val (lateInsts, encodes) = withLateEncodes(selfLow.insts)
          assertEquals("late encodes", 1, encodes.size)
          HelixBarrierVerifier.verify(selfLow, selfOrig.insts, lateInsts)
          val exLateSelf = assertThrows(
            classOf[HelixBarrierVerificationException],
            () =>
              HelixBarrierVerifier.verify(
                selfLow,
                selfOrig.insts,
                stripSatbCalls(lateInsts)
              )
          )
          assertEquals("V6", exLateSelf.rule)

          // An encoding that goes anywhere but into a store does escape it.
          val leaked = lateInsts.flatMap {
            case let @ nir.Inst.Let(id, _, _) if id == encodes.head =>
              Seq(
                let,
                nir.Inst.Let(
                  nir.Local(id.id + 2000000000L),
                  nir.Op.Call(
                    nir.Type.Function(Seq(nir.Type.Int), nir.Type.Unit),
                    nir.Val.Global(
                      nir.Global.Member(
                        nir.Global.Top("__extern"),
                        nir.Sig.Extern("takes_an_encoding")
                      ),
                      nir.Type.Ptr
                    ),
                    Seq(nir.Val.Local(id, nir.Type.Int))
                  ),
                  nir.Next.None
                )(let.pos, let.scopeId)
              )
            case inst => Seq(inst)
          }
          val exLeaked = assertThrows(
            classOf[HelixBarrierVerificationException],
            () => HelixBarrierVerifier.verify(selfLow, selfOrig.insts, leaked)
          )
          assertEquals("V6", exLeaked.rule)
        }

        // 5. RTTI flags for scala.scalanative.unsafe.Ptr (BoxedPtr):
        // HasConservativeFields + ImmutableRawPtrFields + SingleRawPtrAt0,
        // with HasInlineRefMap strictly clear.
        val boxedPtrInfo = optimized.infos
          .get(nir.Rt.BoxedPtr.name)
          .collect { case cls: scala.scalanative.linker.Class => cls }
          .getOrElse(sys.error("Missing BoxedPtr class info"))
        val ptrFlags = RuntimeTypeInformation.Flags(boxedPtrInfo)
        assertTrue(
          "BoxedPtr RTTI must set HasConservativeFields",
          (ptrFlags & RuntimeTypeInformation.Flags.HasConservativeFields) != 0
        )
        assertEquals(
          "BoxedPtr RTTI must keep HasInlineRefMap clear",
          0,
          ptrFlags & RuntimeTypeInformation.Flags.HasInlineRefMap
        )
        assertTrue(
          "BoxedPtr RTTI must set ImmutableRawPtrFields",
          (ptrFlags & RuntimeTypeInformation.Flags.ImmutableRawPtrFields) != 0
        )
        assertTrue(
          "BoxedPtr RTTI must set SingleRawPtrAt0",
          (ptrFlags & RuntimeTypeInformation.Flags.SingleRawPtrAt0) != 0
        )
        assertEquals(
          "BoxedPtr RTTI must keep HasObjectTracer clear",
          0,
          ptrFlags & RuntimeTypeInformation.Flags.HasObjectTracer
        )
        // Mirror HelixObject_HasImmutableRawPtrFields / HasSingleRawPtrAt0
        // (bits 11-12 are repurposed only when HasConservativeFields is set and
        // IsArray / IsInterface / HasInlineRefMap are all clear).
        def matchesRawPtrFastBit(flags: Int, bit: Int): Boolean = {
          val F = RuntimeTypeInformation.Flags
          val mask = F.IsArray | F.IsInterface | F.HasInlineRefMap |
            F.HasConservativeFields | bit
          (flags & mask) == (F.HasConservativeFields | bit)
        }
        assertTrue(
          "BoxedPtr must match masked ImmutableRawPtrFields",
          matchesRawPtrFastBit(
            ptrFlags,
            RuntimeTypeInformation.Flags.ImmutableRawPtrFields
          )
        )
        assertTrue(
          "BoxedPtr must match masked SingleRawPtrAt0",
          matchesRawPtrFastBit(
            ptrFlags,
            RuntimeTypeInformation.Flags.SingleRawPtrAt0
          )
        )
        Seq(
          "BaseRawWrap",
          "SubRawWrap",
          "MutableRawWrap",
          "VolatileRawWrap",
          "RawWithRefWrap"
        ).foreach { clsName =>
          val info = optimized.infos
            .collectFirst {
              case (nir.Global.Top(id), cls: scala.scalanative.linker.Class)
                  if id == clsName =>
                cls
            }
            .getOrElse(sys.error(s"Missing $clsName class info"))
          val flags = RuntimeTypeInformation.Flags(info)
          assertEquals(
            s"$clsName RTTI must keep HasConservativeFields clear",
            0,
            flags & RuntimeTypeInformation.Flags.HasConservativeFields
          )
          assertFalse(
            s"$clsName RTTI must NOT match ImmutableRawPtrFields",
            matchesRawPtrFastBit(
              flags,
              RuntimeTypeInformation.Flags.ImmutableRawPtrFields
            )
          )
          assertFalse(
            s"$clsName RTTI must NOT match SingleRawPtrAt0",
            matchesRawPtrFastBit(
              flags,
              RuntimeTypeInformation.Flags.SingleRawPtrAt0
            )
          )
        }
        val arrInfo = optimized.infos
          .get(nir.Rt.ObjectArray.name)
          .collect { case cls: scala.scalanative.linker.Class => cls }
          .getOrElse(sys.error("Missing ObjectArray class info"))
        val arrFlags = RuntimeTypeInformation.Flags(arrInfo)
        assertFalse(
          "Array RTTI must NOT match ImmutableRawPtrFields",
          matchesRawPtrFastBit(
            arrFlags,
            RuntimeTypeInformation.Flags.ImmutableRawPtrFields
          )
        )
        assertFalse(
          "Array RTTI must NOT match SingleRawPtrAt0",
          matchesRawPtrFastBit(
            arrFlags,
            RuntimeTypeInformation.Flags.SingleRawPtrAt0
          )
        )
      }
    }
  }

  @Test def helixColdLazyInitAndCompactCompressedRefHelpers(): Unit = {
    val sources = Map(
      "Main.scala" ->
        """import java.util.concurrent.atomic.AtomicInteger
          |import java.util.concurrent.locks.LockSupport
          |import scala.scalanative.unsafe._
          |
          |final class ColdBox(var a: AnyRef, var b: AnyRef)
          |
          |final class LazyHost(seed: ColdBox, extra: AnyRef) {
          |  @volatile var volCount: Int = 64
          |  val atomicCount = new AtomicInteger(64)
          |
          |  lazy val simpleLazy: ColdBox = {
          |    val cur = seed.a
          |    seed.b = cur
          |    new ColdBox(cur, extra)
          |  }
          |
          |  lazy val loopingLazy: Int = {
          |    var i = 0
          |    var acc = 0
          |    while (i < 64) {
          |      val x = seed.a
          |      if (x != null) acc += 1
          |      i += 1
          |    }
          |    acc
          |  }
          |
          |  lazy val volatileLoopLazy: Int = {
          |    var acc = 0
          |    while (volCount > 0) {
          |      val cur = volCount
          |      volCount = cur - 1
          |      val box = new ColdBox(seed, extra)
          |      if (box.a != null) acc += 1
          |    }
          |    acc
          |  }
          |
          |  lazy val atomicLoopLazy: Int = {
          |    var acc = 0
          |    var done = false
          |    while (!done) {
          |      val cur = atomicCount.get()
          |      if (cur <= 0) {
          |        done = true
          |      } else if (atomicCount.compareAndSet(cur, cur - 1)) {
          |        val box = new ColdBox(seed, extra)
          |        if (box.b != null) acc += 1
          |      } else {
          |        LockSupport.parkNanos(1L)
          |      }
          |    }
          |    acc
          |  }
          |
          |  lazy val otherLazy: Int = {
          |    val cur = seed.a
          |    if (cur != null) 7 else 3
          |  }
          |
          |  lazy val loopReadingOwnOtherLazy: Int = {
          |    var i = 0
          |    var acc = 0
          |    while (i < 64) {
          |      acc += otherLazy
          |      val box = new ColdBox(seed, extra)
          |      if (box.a != null) acc += 1
          |      i += 1
          |    }
          |    acc
          |  }
          |
          |  lazy val volatileLoopWithOtherLazy: Int = {
          |    var acc = 0
          |    while (volCount > 0) {
          |      val cur = volCount
          |      volCount = cur - 1
          |      acc += otherLazy
          |      val box = new ColdBox(seed, extra)
          |      if (box.a != null) acc += 1
          |    }
          |    acc
          |  }
          |}
          |
          |object Main {
          |  @noinline def failWithStore(b: ColdBox, v: AnyRef): Nothing = {
          |    b.a = v
          |    val cur = b.b
          |    throw new RuntimeException(String.valueOf(cur))
          |  }
          |
          |  @noinline def failWithBoxedPtrStore(b: ColdBox, p: Ptr[Byte]): Nothing = {
          |    b.a = p
          |    throw new RuntimeException("ptr")
          |  }
          |
          |  def main(args: Array[String]): Unit = {
          |    val b = new ColdBox(args, new Object)
          |    val h = new LazyHost(b, new Object)
          |    println(h.simpleLazy.b)
          |    println(h.loopingLazy)
          |    println(h.volatileLoopLazy)
          |    println(h.atomicLoopLazy)
          |    println(h.loopReadingOwnOtherLazy)
          |    println(h.volatileLoopWithOtherLazy)
          |    if (args.length == 777) failWithStore(b, new Object)
          |    if (args.length == 888) {
          |      val p = stackalloc[Byte](8)
          |      failWithBoxedPtrStore(b, p)
          |    }
          |  }
          |}
          |""".stripMargin
    )

    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withBaseName("Main")
        .withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(true)
        .withOptimize(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) { (config, optimized) =>
      import scala.concurrent.Await
      import scala.concurrent.ExecutionContext.Implicits.global
      import scala.concurrent.duration._
      val proxies =
        GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
      implicit val platform: PlatformInfo = PlatformInfo(config)
      implicit val metadata: Metadata =
        new Metadata(optimized, config, proxies)
      implicit val logger: build.Logger = config.logger

      val origGenerated = Generate(
        build.ScalaNative.encodedMainClass(config),
        optimized.defns ++ proxies
      )
      val loweredDefns =
        Await.result(llvm.CodeGen.lower(origGenerated), 1.minute)

      def findDefn(
          defns: Seq[nir.Defn],
          pred: nir.Defn.Define => Boolean
      ): nir.Defn.Define =
        defns
          .collectFirst { case d: nir.Defn.Define if pred(d) => d }
          .getOrElse(sys.error("Missing expected defn"))

      // 1. Cold neverReturns method emits compact 1-call compressed load & store helpers
      val failOrig =
        findDefn(origGenerated, _.name.show.contains("failWithStore"))
      val failLow =
        findDefn(loweredDefns, _.name.show.contains("failWithStore"))
      HelixBarrierVerifier.verify(failLow, failOrig.insts, failLow.insts)
      val coldLoadCalls = failLow.insts.count {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
            if g == HelixBarriers.GCHelixLoadRefCompressedColdName =>
          true
        case _ => false
      }
      val coldStoreCalls = failLow.insts.count {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
            if g == HelixBarriers.GCHelixStoreRefCompressedColdName =>
          true
        case _ => false
      }
      assertTrue(
        s"failWithStore should emit 1-call scalanative_GC_helix_load_ref_compressed_cold, got $coldLoadCalls",
        coldLoadCalls >= 1
      )
      assertTrue(
        s"failWithStore should emit 1-call scalanative_GC_helix_store_ref_compressed_cold, got $coldStoreCalls",
        coldStoreCalls >= 1
      )

      // 2. BoxedPtr stored via 1-call cold store helper retains V5 owner registration
      //    and stripping register_raw_ptr_owner must fail HelixBarrierVerifier V5.
      val bpOrig =
        findDefn(origGenerated, _.name.show.contains("failWithBoxedPtrStore"))
      val bpLow =
        findDefn(loweredDefns, _.name.show.contains("failWithBoxedPtrStore"))
      HelixBarrierVerifier.verify(bpLow, bpOrig.insts, bpLow.insts)
      val bpColdStores = bpLow.insts.count {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
            if g == HelixBarriers.GCHelixStoreRefCompressedColdName =>
          true
        case _ => false
      }
      assertTrue(
        s"failWithBoxedPtrStore should emit cold compressed store helper, got $bpColdStores",
        bpColdStores >= 1
      )
      val strippedReg = bpLow.insts.filterNot {
        case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
            if g == HelixBarriers.GCHelixRegisterRawPtrOwnerName =>
          true
        case _ => false
      }
      val exV5 = assertThrows(
        classOf[HelixBarrierVerificationException],
        () => HelixBarrierVerifier.verify(bpLow, bpOrig.insts, strippedReg)
      )
      assertEquals(
        "Stripping register_raw_ptr_owner before cold store must fail V5",
        "V5",
        exV5.rule
      )

      // 3. Lazy-val initializer classification:
      //    - `simpleLazy` outer CAS retry loop is stripped by `computeHotLoopBlocks`
      //      so its body uses cold compact compressed load/store helpers.
      //    - `loopingLazy` preserves its nested user compute loop as hot.
      val lazyDefns = origGenerated.collect {
        case d: nir.Defn.Define
            if d.name.sig.isMethod && AllocationFastPath.isLazyInitSig(
              d.name.sig
            ) =>
          d
      }
      val simpleLazyOpt = lazyDefns.find(_.name.show.contains("simpleLazy"))
      val loopingLazyOpt = lazyDefns.find(_.name.show.contains("loopingLazy"))
      val volatileLazyOpt =
        lazyDefns.find(_.name.show.contains("volatileLoopLazy"))
      val atomicLazyOpt = lazyDefns.find(_.name.show.contains("atomicLoopLazy"))
      val loopReadingLazyOpt =
        lazyDefns.find(_.name.show.contains("loopReadingOwnOtherLazy"))
      val volWithOtherLazyOpt =
        lazyDefns.find(_.name.show.contains("volatileLoopWithOtherLazy"))
      assertTrue(
        "Expected standalone simpleLazy initializer defn",
        simpleLazyOpt.isDefined
      )
      assertTrue(
        "Expected standalone loopingLazy initializer defn",
        loopingLazyOpt.isDefined
      )
      assertTrue(
        "Expected standalone volatileLoopLazy initializer defn",
        volatileLazyOpt.isDefined
      )
      assertTrue(
        "Expected standalone atomicLoopLazy initializer defn",
        atomicLazyOpt.isDefined
      )
      assertTrue(
        "Expected standalone loopReadingOwnOtherLazy initializer defn",
        loopReadingLazyOpt.isDefined
      )
      assertTrue(
        "Expected standalone volatileLoopWithOtherLazy initializer defn",
        volWithOtherLazyOpt.isDefined
      )
      simpleLazyOpt.foreach { sOrig =>
        val hotBlocks = AllocationFastPath.computeHotLoopBlocks(
          sOrig,
          nir.ControlFlow.Graph(sOrig.insts)
        )
        assertEquals(
          s"simpleLazy (${sOrig.name.show}) outer CAS/wait retry loop must not be classified as a hot loop",
          0,
          hotBlocks.size
        )
        val sLow = findDefn(loweredDefns, _.name == sOrig.name)
        HelixBarrierVerifier.verify(sLow, sOrig.insts, sLow.insts)
        val sLowHotBlocks = AllocationFastPath.computeHotLoopBlocks(
          sLow,
          nir.ControlFlow.Graph(sLow.insts)
        )
        assertEquals(
          s"simpleLazy (${sLow.name.show}) lowered IR must also strip outer CAS/wait retry loop",
          0,
          sLowHotBlocks.size
        )
        val sColdHelpers = sLow.insts.count {
          case nir.Inst.Let(_, nir.Op.Call(_, nir.Val.Global(g, _), _), _)
              if g == HelixBarriers.GCHelixLoadRefCompressedColdName ||
                g == HelixBarriers.GCHelixStoreRefCompressedColdName =>
            true
          case _ => false
        }
        assertTrue(
          s"simpleLazy (${sOrig.name.show}) should emit compact cold compressed ref helpers, got $sColdHelpers",
          sColdHelpers >= 1
        )
      }
      loopingLazyOpt.foreach { lOrig =>
        val hotBlocks = AllocationFastPath.computeHotLoopBlocks(
          lOrig,
          nir.ControlFlow.Graph(lOrig.insts)
        )
        assertTrue(
          s"loopingLazy (${lOrig.name.show}) must preserve its nested user compute loop as hot (got ${hotBlocks.size})",
          hotBlocks.nonEmpty
        )
        val lLow = findDefn(loweredDefns, _.name == lOrig.name)
        HelixBarrierVerifier.verify(lLow, lOrig.insts, lLow.insts)
        // Regression guard for post-lowering AbstractCodeGen: HelixLowering
        // lowers ordinary reference loads/stores to `MemoryOrder.Unordered` and
        // may emit `scalanative_GC_helix_load_ref_compressed_cold`, neither of
        // which may cause `computeHotLoopBlocks` to strip the nested user loop.
        val lLowHotBlocks = AllocationFastPath.computeHotLoopBlocks(
          lLow,
          nir.ControlFlow.Graph(lLow.insts)
        )
        assertTrue(
          s"loopingLazy (${lLow.name.show}) lowered IR must preserve its nested user compute loop as hot (got ${lLowHotBlocks.size})",
          lLowHotBlocks.nonEmpty
        )
      }
      Seq(
        "volatileLoopLazy" -> volatileLazyOpt,
        "atomicLoopLazy" -> atomicLazyOpt,
        "loopReadingOwnOtherLazy" -> loopReadingLazyOpt,
        "volatileLoopWithOtherLazy" -> volWithOtherLazyOpt
      ).foreach {
        case (label, optDefn) =>
          optDefn.foreach { origD =>
            val origHot = AllocationFastPath.computeHotLoopBlocks(
              origD,
              nir.ControlFlow.Graph(origD.insts)
            )
            assertTrue(
              s"$label (${origD.name.show}) must preserve its nested user volatile/atomic loop as hot pre-lowering (got ${origHot.size})",
              origHot.nonEmpty
            )
            val lowD = findDefn(loweredDefns, _.name == origD.name)
            HelixBarrierVerifier.verify(lowD, origD.insts, lowD.insts)
            val lowHot = AllocationFastPath.computeHotLoopBlocks(
              lowD,
              nir.ControlFlow.Graph(lowD.insts)
            )
            assertTrue(
              s"$label (${lowD.name.show}) must preserve its nested user volatile/atomic loop as hot post-lowering (got ${lowHot.size})",
              lowHot.nonEmpty
            )
          }
      }

      // 4. Direct synthetic regression tests for `AllocationFastPath.computeHotLoopBlocks`:
      //    (a) a retry loop containing only singular `scalanative_lazyval_wait`
      //        must be stripped;
      //    (b) an inner user loop with `MemoryOrder.Unordered` ref load/store or
      //        `scalanative_GC_helix_load_ref_compressed_cold` must stay hot.
      {
        implicit val pos: nir.SourcePosition = nir.SourcePosition.NoPosition
        implicit val scopeId: nir.ScopeId = nir.ScopeId.TopLevel
        val fresh = nir.Fresh()
        val lzyName = nir.Global.Member(
          nir.Global.Top("SyntheticLazy"),
          nir.Sig.Method("foo$lzyINIT1", Seq(nir.Type.Ptr, nir.Type.Int))
        )
        val entryId = fresh()
        val retryHdr = fresh()
        val userHdr = fresh()
        val exitId = fresh()
        val pSlot = nir.Val.Local(fresh(), nir.Type.Ptr)
        val cond1 = nir.Val.Local(fresh(), nir.Type.Bool)
        val cond2 = nir.Val.Local(fresh(), nir.Type.Bool)
        val waitFn = nir.Val.Global(
          nir.Global.Member(
            nir.Global.Top("__extern"),
            nir.Sig.Extern("scalanative_lazyval_wait")
          ),
          nir.Type.Ptr
        )
        val coldLoadFn = nir.Val.Global(
          HelixBarriers.GCHelixLoadRefCompressedColdName,
          nir.Type.Ptr
        )
        val waitOnlyInsts = Seq(
          nir.Inst.Label(entryId, Seq(pSlot)),
          nir.Inst.Jump(nir.Next.Label(retryHdr, Nil)),
          nir.Inst.Label(retryHdr, Nil),
          nir.Inst.Let(
            fresh(),
            nir.Op.Call(
              nir.Type.Function(Seq(nir.Type.Int, nir.Type.Int), nir.Type.Unit),
              waitFn,
              Seq(nir.Val.Int(0), nir.Val.Int(0))
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            cond1.id,
            nir.Op
              .Comp(nir.Comp.Ieq, nir.Type.Int, nir.Val.Int(0), nir.Val.Int(0)),
            nir.Next.None
          ),
          nir.Inst.If(
            cond1,
            nir.Next.Label(retryHdr, Nil),
            nir.Next.Label(exitId, Nil)
          ),
          nir.Inst.Label(exitId, Nil),
          nir.Inst.Ret(nir.Val.Int(1))
        )
        val waitOnlyDefn = nir.Defn.Define(
          nir.Attrs.None,
          lzyName,
          nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Int),
          waitOnlyInsts
        )
        assertEquals(
          "Outer loop calling singular scalanative_lazyval_wait must be stripped",
          0,
          AllocationFastPath
            .computeHotLoopBlocks(
              waitOnlyDefn,
              nir.ControlFlow.Graph(waitOnlyInsts)
            )
            .size
        )

        val userUnorderedInsts = Seq(
          nir.Inst.Label(entryId, Seq(pSlot)),
          nir.Inst.Jump(nir.Next.Label(retryHdr, Nil)),
          nir.Inst.Label(retryHdr, Nil),
          nir.Inst.Let(
            fresh(),
            nir.Op.Call(
              nir.Type.Function(Seq(nir.Type.Int, nir.Type.Int), nir.Type.Unit),
              waitFn,
              Seq(nir.Val.Int(0), nir.Val.Int(0))
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            cond1.id,
            nir.Op
              .Comp(nir.Comp.Ieq, nir.Type.Int, nir.Val.Int(0), nir.Val.Int(0)),
            nir.Next.None
          ),
          nir.Inst.If(
            cond1,
            nir.Next.Label(retryHdr, Nil),
            nir.Next.Label(userHdr, Nil)
          ),
          nir.Inst.Label(userHdr, Nil),
          nir.Inst.Let(
            fresh(),
            nir.Op.Load(
              nir.Type.Int,
              pSlot,
              Some(nir.MemoryOrder.Unordered)
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            fresh(),
            nir.Op.Store(
              nir.Type.Int,
              pSlot,
              nir.Val.Int(0),
              Some(nir.MemoryOrder.Unordered)
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            fresh(),
            nir.Op.Call(
              nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr),
              coldLoadFn,
              Seq(pSlot)
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            cond2.id,
            nir.Op
              .Comp(nir.Comp.Ieq, nir.Type.Int, nir.Val.Int(0), nir.Val.Int(0)),
            nir.Next.None
          ),
          nir.Inst.If(
            cond2,
            nir.Next.Label(userHdr, Nil),
            nir.Next.Label(exitId, Nil)
          ),
          nir.Inst.Label(exitId, Nil),
          nir.Inst.Ret(nir.Val.Int(2))
        )
        val userUnorderedDefn = nir.Defn.Define(
          nir.Attrs.None,
          lzyName,
          nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Int),
          userUnorderedInsts
        )
        val remainingHot = AllocationFastPath.computeHotLoopBlocks(
          userUnorderedDefn,
          nir.ControlFlow.Graph(userUnorderedInsts)
        )
        assertTrue(
          "Nested user loop with MemoryOrder.Unordered load and cold compressed load helper must remain hot",
          remainingHot.exists(_.id == userHdr) && !remainingHot.exists(
            _.id == retryHdr
          )
        )

        // (c) Synthetic objCAS LazyVals outer loop (`LazyVals$Evaluating$` /
        //     `LazyVals$Waiting`) + inner user `@volatile`/CAS/`LockSupport`
        //     loop: outer LazyVals loop MUST be stripped while the inner user
        //     volatile/CAS/LockSupport loop MUST remain hot.
        val objCasEntry = fresh()
        val objCasRetry = fresh()
        val objCasUser = fresh()
        val objCasExit = fresh()
        val selfParam = nir.Val.Local(fresh(), nir.Type.Ptr)
        val otherPtr = nir.Val.Local(fresh(), nir.Type.Ptr)
        val evalMod = nir.Val.Local(fresh(), nir.Type.Ptr)
        val slotPtr = nir.Val.Local(fresh(), nir.Type.Ptr)
        val curVal = nir.Val.Local(fresh(), nir.Type.Ptr)
        val isEval = nir.Val.Local(fresh(), nir.Type.Bool)
        val condUser = nir.Val.Local(fresh(), nir.Type.Bool)
        val lockSupportPark = nir.Val.Global(
          nir.Global.Member(
            nir.Global.Top("java.util.concurrent.locks.LockSupport"),
            nir.Sig.Method("parkNanos", Seq(nir.Type.Long, nir.Type.Unit))
          ),
          nir.Type.Ptr
        )
        val objCasInsts = Seq(
          nir.Inst.Label(objCasEntry, Seq(selfParam, otherPtr)),
          nir.Inst.Let(
            evalMod.id,
            nir.Op.Module(nir.Global.Top("scala.runtime.LazyVals$Evaluating$")),
            nir.Next.None
          ),
          nir.Inst.Let(
            slotPtr.id,
            nir.Op.Elem(
              nir.Type.Ptr,
              selfParam,
              Seq(nir.Val.Int(0), nir.Val.Int(1))
            ),
            nir.Next.None
          ),
          nir.Inst.Jump(nir.Next.Label(objCasRetry, Nil)),
          nir.Inst.Label(objCasRetry, Nil),
          nir.Inst.Let(
            curVal.id,
            nir.Op.Load(
              nir.Type.Ptr,
              slotPtr,
              Some(nir.MemoryOrder.Acquire)
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            isEval.id,
            nir.Op.Comp(nir.Comp.Ieq, nir.Type.Ptr, curVal, evalMod),
            nir.Next.None
          ),
          nir.Inst.If(
            isEval,
            nir.Next.Label(objCasRetry, Nil),
            nir.Next.Label(objCasUser, Nil)
          ),
          nir.Inst.Label(objCasUser, Nil),
          nir.Inst.Let(
            fresh(),
            nir.Op.Load(
              nir.Type.Int,
              otherPtr,
              Some(nir.MemoryOrder.Acquire)
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            fresh(),
            nir.Op.CmpXchg(
              nir.Type.Int,
              otherPtr,
              nir.Val.Int(0),
              nir.Val.Int(1),
              weak = false,
              nir.Val.Int(nir.MemoryOrder.Value.AcqRel),
              nir.Val.Int(nir.MemoryOrder.Value.Acquire)
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            fresh(),
            nir.Op.Call(
              nir.Type.Function(Seq(nir.Type.Long), nir.Type.Unit),
              lockSupportPark,
              Seq(nir.Val.Long(1L))
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            condUser.id,
            nir.Op
              .Comp(nir.Comp.Ieq, nir.Type.Int, nir.Val.Int(0), nir.Val.Int(0)),
            nir.Next.None
          ),
          nir.Inst.If(
            condUser,
            nir.Next.Label(objCasUser, Nil),
            nir.Next.Label(objCasExit, Nil)
          ),
          nir.Inst.Label(objCasExit, Nil),
          nir.Inst.Ret(nir.Val.Int(3))
        )
        val objCasDefn = nir.Defn.Define(
          nir.Attrs.None,
          lzyName,
          nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Ptr), nir.Type.Int),
          objCasInsts
        )
        val objCasHot = AllocationFastPath.computeHotLoopBlocks(
          objCasDefn,
          nir.ControlFlow.Graph(objCasInsts)
        )
        assertTrue(
          "objCAS outer LazyVals retry loop must be stripped while inner user volatile/CmpXchg/LockSupport loop stays hot",
          objCasHot.exists(_.id == objCasUser) && !objCasHot.exists(
            _.id == objCasRetry
          )
        )

        // (d) Synthetic regression for Bug 3:
        //     - A user loop whose header checks `i < n` and whose 1-hop body
        //       calls `scalanative_lazyval_wait` (e.g. inlined foreign/other
        //       lazy val read) must NOT be stripped.
        //     - A user loop whose header syncs on `self`'s ordinary `@volatile`
        //       field (`volPtr`) while its body invokes `LazyVals.wait4Notification`
        //       on a distinct `bitmapPtr` must NOT be stripped.
        val b3Entry = fresh()
        val b3UserHdr = fresh()
        val b3UserBody = fresh()
        val b3Exit = fresh()
        val b3Self = nir.Val.Local(fresh(), nir.Type.Ptr)
        val b3VolPtr = nir.Val.Local(fresh(), nir.Type.Ptr)
        val b3BitPtr = nir.Val.Local(fresh(), nir.Type.Ptr)
        val b3VolVal = nir.Val.Local(fresh(), nir.Type.Int)
        val b3Cond = nir.Val.Local(fresh(), nir.Type.Bool)
        val b3Mod = nir.Val.Local(fresh(), nir.Type.Ptr)
        val wait4Fn = nir.Val.Global(
          nir.Global.Member(
            nir.Global.Top("scala.scalanative.runtime.LazyVals$"),
            nir.Sig.Method(
              "wait4Notification",
              Seq(nir.Type.Ptr, nir.Type.Long, nir.Type.Int, nir.Type.Unit)
            )
          ),
          nir.Type.Ptr
        )
        val volSelfWithLazyBodyInsts = Seq(
          nir.Inst.Label(b3Entry, Seq(b3Self)),
          nir.Inst.Let(
            b3Mod.id,
            nir.Op.Module(
              nir.Global.Top("scala.scalanative.runtime.LazyVals$")
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            b3VolPtr.id,
            nir.Op.Elem(
              nir.Type.Ptr,
              b3Self,
              Seq(nir.Val.Int(0), nir.Val.Int(2))
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            b3BitPtr.id,
            nir.Op.Elem(
              nir.Type.Ptr,
              b3Self,
              Seq(nir.Val.Int(0), nir.Val.Int(1))
            ),
            nir.Next.None
          ),
          nir.Inst.Jump(nir.Next.Label(b3UserHdr, Nil)),
          nir.Inst.Label(b3UserHdr, Nil),
          nir.Inst.Let(
            b3VolVal.id,
            nir.Op.Load(
              nir.Type.Int,
              b3VolPtr,
              Some(nir.MemoryOrder.Acquire)
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            b3Cond.id,
            nir.Op.Comp(nir.Comp.Sgt, nir.Type.Int, b3VolVal, nir.Val.Int(0)),
            nir.Next.None
          ),
          nir.Inst.If(
            b3Cond,
            nir.Next.Label(b3UserBody, Nil),
            nir.Next.Label(b3Exit, Nil)
          ),
          nir.Inst.Label(b3UserBody, Nil),
          nir.Inst.Let(
            fresh(),
            nir.Op.Call(
              nir.Type.Function(
                Seq(nir.Type.Ptr, nir.Type.Ptr, nir.Type.Long, nir.Type.Int),
                nir.Type.Unit
              ),
              wait4Fn,
              Seq(b3Mod, b3BitPtr, nir.Val.Long(1L), nir.Val.Int(0))
            ),
            nir.Next.None
          ),
          nir.Inst.Jump(nir.Next.Label(b3UserHdr, Nil)),
          nir.Inst.Label(b3Exit, Nil),
          nir.Inst.Ret(nir.Val.Int(0))
        )
        val volSelfDefn = nir.Defn.Define(
          nir.Attrs.None,
          lzyName,
          nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Int),
          volSelfWithLazyBodyInsts
        )
        val volSelfHot = AllocationFastPath.computeHotLoopBlocks(
          volSelfDefn,
          nir.ControlFlow.Graph(volSelfWithLazyBodyInsts)
        )
        assertTrue(
          "User loop header syncing on `self`'s ordinary @volatile field with LazyVals in its body must stay hot",
          volSelfHot.exists(_.id == b3UserHdr) && volSelfHot.exists(
            _.id == b3UserBody
          )
        )

        // (e) Post-`Lower` + post-`HelixLowering` Scala 3 reference-type
        //     `$lzyINIT1` regression: `Op.Field` has been lowered to `Op.Elem`,
        //     `Op.Load(Ref, Acquire)` to `scalanative_GC_helix_atomic_load_ref`,
        //     and `Op.CmpXchg(Ref, ...)` to `scalanative_GC_helix_atomic_cas_ref`
        //     with a `Stackalloc` expected slot. The outer retry loop MUST be
        //     stripped (0 hot blocks) so cold + optsize stay enabled.
        val eEntry = fresh()
        val eRetry = fresh()
        val eDone = fresh()
        val eSelf = nir.Val.Local(fresh(), nir.Type.Ptr)
        val eSlot = nir.Val.Local(fresh(), nir.Type.Ptr)
        val eEval = nir.Val.Local(fresh(), nir.Type.Ptr)
        val eExpSlot = nir.Val.Local(fresh(), nir.Type.Ptr)
        val eCur = nir.Val.Local(fresh(), nir.Type.Ptr)
        val eIsEval = nir.Val.Local(fresh(), nir.Type.Bool)
        val eCasOk = nir.Val.Local(fresh(), nir.Type.Bool)
        val eLoweredObjCasInsts = Seq(
          nir.Inst.Label(eEntry, Seq(eSelf)),
          nir.Inst.Let(
            eEval.id,
            nir.Op.Module(
              nir.Global.Top("scala.runtime.LazyVals$Evaluating$")
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            eSlot.id,
            nir.Op.Elem(
              nir.Type.Ptr,
              eSelf,
              Seq(nir.Val.Int(0), nir.Val.Int(1))
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            eExpSlot.id,
            nir.Op.Stackalloc(nir.Type.Ptr, nir.Val.Int(1)),
            nir.Next.None
          ),
          nir.Inst.Jump(nir.Next.Label(eRetry, Nil)),
          nir.Inst.Label(eRetry, Nil),
          nir.Inst.Let(
            eCur.id,
            nir.Op.Call(
              HelixBarriers.GCHelixAtomicLoadRefSig,
              HelixBarriers.GCHelixAtomicLoadRef,
              Seq(eSlot, nir.Val.Int(2))
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            fresh(),
            nir.Op.Store(nir.Type.Ptr, eExpSlot, eEval),
            nir.Next.None
          ),
          nir.Inst.Let(
            eCasOk.id,
            nir.Op.Call(
              HelixBarriers.GCHelixAtomicCasRefSig,
              HelixBarriers.GCHelixAtomicCasRef,
              Seq(
                eSlot,
                eExpSlot,
                eEval,
                nir.Val.Int(4),
                nir.Val.Int(2),
                nir.Val.False
              )
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            eIsEval.id,
            nir.Op.Comp(nir.Comp.Ieq, nir.Type.Ptr, eCur, eEval),
            nir.Next.None
          ),
          nir.Inst.If(
            eIsEval,
            nir.Next.Label(eRetry, Nil),
            nir.Next.Label(eDone, Nil)
          ),
          nir.Inst.Label(eDone, Nil),
          nir.Inst.Ret(eCur)
        )
        val eLoweredDefn = nir.Defn.Define(
          nir.Attrs.None,
          lzyName,
          nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr),
          eLoweredObjCasInsts
        )
        val eLoweredHot = AllocationFastPath.computeHotLoopBlocks(
          eLoweredDefn,
          nir.ControlFlow.Graph(eLoweredObjCasInsts)
        )
        assertEquals(
          "Post-Lower + post-HelixLowering Scala 3 reference-type `$lzyINIT1` retry loop must be stripped",
          0,
          eLoweredHot.size
        )

        // (f) Post-Lower + post-HelixLowering compressed-ref Scala 3.9.0
        //     `$lzyINIT1` pattern: header and body emit SEPARATE `Op.Elem`
        //     instructions for the same lazy slot `[0, 3]`, decode goes through
        //     branchless `xor`/`and` + `scalanative_GC_helix_pin_ref_reg_nonnull`
        //     + merge block param, and `CmpXchg` encodes `Evaluating$.instance`
        //     through `pin_ref_reg_nonnull`. Outer retry MUST be stripped while
        //     a distinct `@volatile` field `[0, 2]` on `self` MUST stay hot.
        val fEntry = fresh()
        val fRetryTramp = fresh()
        val fRetryHdr = fresh()
        val fDecode = fresh()
        val fMerge = fresh()
        val fCasBlk = fresh()
        val fUserHdr = fresh()
        val fExit = fresh()
        val fSelf = nir.Val.Local(fresh(), nir.Type.Ptr)
        val fSlotHdr = nir.Val.Local(fresh(), nir.Type.Ptr)
        val fRaw32 = nir.Val.Local(fresh(), nir.Type.Int)
        val fIsZero = nir.Val.Local(fresh(), nir.Type.Bool)
        val fZext = nir.Val.Local(fresh(), nir.Type.Long)
        val fShl = nir.Val.Local(fresh(), nir.Type.Long)
        val fAdd1 = nir.Val.Local(fresh(), nir.Type.Long)
        val fAdd2 = nir.Val.Local(fresh(), nir.Type.Long)
        val fXor1 = nir.Val.Local(fresh(), nir.Type.Long)
        val fAnd1 = nir.Val.Local(fresh(), nir.Type.Long)
        val fXor2 = nir.Val.Local(fresh(), nir.Type.Long)
        val fPtr = nir.Val.Local(fresh(), nir.Type.Ptr)
        val fPinned = nir.Val.Local(fresh(), nir.Type.Ptr)
        val fMerged = nir.Val.Local(fresh(), nir.Type.Ptr)
        val fIsNull = nir.Val.Local(fresh(), nir.Type.Bool)
        val fSlotCas = nir.Val.Local(fresh(), nir.Type.Ptr)
        val fEvalCast = nir.Val.Local(fresh(), nir.Type.Ptr)
        val fEvalPin = nir.Val.Local(fresh(), nir.Type.Ptr)
        val fEvalInt = nir.Val.Local(fresh(), nir.Type.Long)
        val fEvalSub = nir.Val.Local(fresh(), nir.Type.Long)
        val fEvalShr = nir.Val.Local(fresh(), nir.Type.Long)
        val fEvalEnc = nir.Val.Local(fresh(), nir.Type.Int)
        val fCasRes = nir.Val.Local(fresh(), nir.Type.Bool)
        val fUserVolSlot = nir.Val.Local(fresh(), nir.Type.Ptr)
        val fUserVolVal = nir.Val.Local(fresh(), nir.Type.Int)
        val fUserCond = nir.Val.Local(fresh(), nir.Type.Bool)
        val fEvalGlobal = nir.Val.Global(
          nir.Global.Member(
            nir.Global.Top("scala.runtime.LazyVals$Evaluating$"),
            nir.Sig.Generated("instance")
          ),
          nir.Type.Ptr
        )
        val fStructTy =
          nir.Type.StructValue(
            Seq(nir.Type.Long, nir.Type.Int, nir.Type.Int, nir.Type.Int)
          )
        val fInsts = Seq(
          nir.Inst.Label(fEntry, Seq(fSelf)),
          nir.Inst.Jump(nir.Next.Label(fRetryTramp, Nil)),
          nir.Inst.Label(fRetryTramp, Nil),
          nir.Inst.Jump(nir.Next.Label(fRetryHdr, Nil)),
          nir.Inst.Label(fRetryHdr, Nil),
          nir.Inst.Let(
            fSlotHdr.id,
            nir.Op.Elem(fStructTy, fSelf, Seq(nir.Val.Int(0), nir.Val.Int(3))),
            nir.Next.None
          ),
          nir.Inst.Let(
            fRaw32.id,
            nir.Op.Load(nir.Type.Int, fSlotHdr, Some(nir.MemoryOrder.SeqCst)),
            nir.Next.None
          ),
          nir.Inst.Let(
            fIsZero.id,
            nir.Op.Comp(nir.Comp.Ieq, nir.Type.Int, fRaw32, nir.Val.Int(0)),
            nir.Next.None
          ),
          nir.Inst.If(
            fIsZero,
            nir.Next.Label(fMerge, Seq(nir.Val.Null)),
            nir.Next.Label(fDecode, Nil)
          ),
          nir.Inst.Label(fDecode, Nil),
          nir.Inst.Let(
            fZext.id,
            nir.Op.Conv(nir.Conv.Zext, nir.Type.Long, fRaw32),
            nir.Next.None
          ),
          nir.Inst.Let(
            fShl.id,
            nir.Op.Bin(nir.Bin.Shl, nir.Type.Long, fZext, nir.Val.Long(3L)),
            nir.Next.None
          ),
          nir.Inst.Let(
            fAdd1.id,
            nir.Op.Bin(nir.Bin.Iadd, nir.Type.Long, nir.Val.Long(4096L), fShl),
            nir.Next.None
          ),
          nir.Inst.Let(
            fAdd2.id,
            nir.Op.Bin(nir.Bin.Iadd, nir.Type.Long, nir.Val.Long(8192L), fShl),
            nir.Next.None
          ),
          nir.Inst.Let(
            fXor1.id,
            nir.Op.Bin(nir.Bin.Xor, nir.Type.Long, fAdd1, fAdd2),
            nir.Next.None
          ),
          nir.Inst.Let(
            fAnd1.id,
            nir.Op.Bin(nir.Bin.And, nir.Type.Long, fXor1, nir.Val.Long(-1L)),
            nir.Next.None
          ),
          nir.Inst.Let(
            fXor2.id,
            nir.Op.Bin(nir.Bin.Xor, nir.Type.Long, fAdd1, fAnd1),
            nir.Next.None
          ),
          nir.Inst.Let(
            fPtr.id,
            nir.Op.Conv(nir.Conv.Inttoptr, nir.Type.Ptr, fXor2),
            nir.Next.None
          ),
          nir.Inst.Let(
            fPinned.id,
            nir.Op.Call(
              HelixBarriers.GCHelixPinRefRegSig,
              HelixBarriers.GCHelixPinRefRegNonNull,
              Seq(fPtr)
            ),
            nir.Next.None
          ),
          nir.Inst.Jump(nir.Next.Label(fMerge, Seq(fPinned))),
          nir.Inst.Label(fMerge, Seq(fMerged)),
          nir.Inst.Let(
            fIsNull.id,
            nir.Op.Comp(nir.Comp.Ieq, nir.Type.Ptr, fMerged, nir.Val.Null),
            nir.Next.None
          ),
          nir.Inst.If(
            fIsNull,
            nir.Next.Label(fCasBlk, Nil),
            nir.Next.Label(fRetryTramp, Nil)
          ),
          nir.Inst.Label(fCasBlk, Nil),
          nir.Inst.Let(
            fSlotCas.id,
            nir.Op.Elem(fStructTy, fSelf, Seq(nir.Val.Int(0), nir.Val.Int(3))),
            nir.Next.None
          ),
          nir.Inst.Let(
            fEvalCast.id,
            nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, fEvalGlobal),
            nir.Next.None
          ),
          nir.Inst.Let(
            fEvalPin.id,
            nir.Op.Call(
              HelixBarriers.GCHelixPinRefRegSig,
              HelixBarriers.GCHelixPinRefRegNonNull,
              Seq(fEvalCast)
            ),
            nir.Next.None
          ),
          nir.Inst.Let(
            fEvalInt.id,
            nir.Op.Conv(nir.Conv.Ptrtoint, nir.Type.Long, fEvalPin),
            nir.Next.None
          ),
          nir.Inst.Let(
            fEvalSub.id,
            nir.Op
              .Bin(nir.Bin.Isub, nir.Type.Long, fEvalInt, nir.Val.Long(8192L)),
            nir.Next.None
          ),
          nir.Inst.Let(
            fEvalShr.id,
            nir.Op.Bin(nir.Bin.Lshr, nir.Type.Long, fEvalSub, nir.Val.Long(3L)),
            nir.Next.None
          ),
          nir.Inst.Let(
            fEvalEnc.id,
            nir.Op.Conv(nir.Conv.Trunc, nir.Type.Int, fEvalShr),
            nir.Next.None
          ),
          nir.Inst.Let(
            fCasRes.id,
            nir.Op.CmpXchg(
              nir.Type.Int,
              fSlotCas,
              nir.Val.Int(0),
              fEvalEnc,
              weak = false,
              nir.Val.Int(nir.MemoryOrder.Value.AcqRel),
              nir.Val.Int(nir.MemoryOrder.Value.Acquire)
            ),
            nir.Next.None
          ),
          nir.Inst.If(
            fCasRes,
            nir.Next.Label(fUserHdr, Nil),
            nir.Next.Label(fRetryTramp, Nil)
          ),
          nir.Inst.Label(fUserHdr, Nil),
          nir.Inst.Let(
            fUserVolSlot.id,
            nir.Op.Elem(fStructTy, fSelf, Seq(nir.Val.Int(0), nir.Val.Int(2))),
            nir.Next.None
          ),
          nir.Inst.Let(
            fUserVolVal.id,
            nir.Op
              .Load(nir.Type.Int, fUserVolSlot, Some(nir.MemoryOrder.Acquire)),
            nir.Next.None
          ),
          nir.Inst.Let(
            fUserCond.id,
            nir.Op
              .Comp(nir.Comp.Sgt, nir.Type.Int, fUserVolVal, nir.Val.Int(0)),
            nir.Next.None
          ),
          nir.Inst.If(
            fUserCond,
            nir.Next.Label(fUserHdr, Nil),
            nir.Next.Label(fExit, Nil)
          ),
          nir.Inst.Label(fExit, Nil),
          nir.Inst.Ret(fMerged)
        )
        val fDefn = nir.Defn.Define(
          nir.Attrs.None,
          lzyName,
          nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr),
          fInsts
        )
        val fHot = AllocationFastPath.computeHotLoopBlocks(
          fDefn,
          nir.ControlFlow.Graph(fInsts)
        )
        assertTrue(
          "Split-Elem compressed-ref `$lzyINIT1` retry loop must be stripped while distinct `@volatile` field `[0, 2]` loop stays hot",
          fHot.exists(_.id == fUserHdr) &&
            !fHot.exists(_.id == fRetryTramp) &&
            !fHot.exists(_.id == fRetryHdr)
        )

        // (g) Pre-`Lower` Scala 3.9.0 `Op.Fieldload` + `Op.Field` pattern
        //     (used by `AllocationFastPath.ColdBlocks` before `Lower` turns
        //     `Fieldload` into `Elem` + `Load`): retry header reads the lazy
        //     slot via `Op.Fieldload(self, foo$lzy1)` and body CASes via
        //     `Op.Field(self, foo$lzy1)` with `Evaluating$`. Retry loop MUST
        //     be stripped so `LazyVals$Waiting` does not get inline TLAB fast
        //     paths, while a distinct `@volatile` `Op.Fieldload(self, userVol)`
        //     loop stays hot.
        val gEntry = fresh()
        val gRetryHdr = fresh()
        val gCasBlk = fresh()
        val gUserHdr = fresh()
        val gExit = fresh()
        val gSelf = nir.Val.Local(fresh(), nir.Type.Ptr)
        val gCur = nir.Val.Local(fresh(), nir.Type.Ptr)
        val gIsEval = nir.Val.Local(fresh(), nir.Type.Bool)
        val gSlotPtr = nir.Val.Local(fresh(), nir.Type.Ptr)
        val gCasOk = nir.Val.Local(fresh(), nir.Type.Bool)
        val gUserVal = nir.Val.Local(fresh(), nir.Type.Int)
        val gUserCond = nir.Val.Local(fresh(), nir.Type.Bool)
        val gLazyField = nir.Global.Member(
          nir.Global.Top("SyntheticLazy"),
          nir.Sig.Field("foo$lzy1")
        )
        val gVolField = nir.Global.Member(
          nir.Global.Top("SyntheticLazy"),
          nir.Sig.Field("userVol")
        )
        val gInsts = Seq(
          nir.Inst.Label(gEntry, Seq(gSelf)),
          nir.Inst.Jump(nir.Next.Label(gRetryHdr, Nil)),
          nir.Inst.Label(gRetryHdr, Nil),
          nir.Inst.Let(
            gCur.id,
            nir.Op.Fieldload(nir.Type.Ptr, gSelf, gLazyField),
            nir.Next.None
          ),
          nir.Inst.Let(
            gIsEval.id,
            nir.Op.Comp(nir.Comp.Ieq, nir.Type.Ptr, gCur, fEvalGlobal),
            nir.Next.None
          ),
          nir.Inst.If(
            gIsEval,
            nir.Next.Label(gRetryHdr, Nil),
            nir.Next.Label(gCasBlk, Nil)
          ),
          nir.Inst.Label(gCasBlk, Nil),
          nir.Inst.Let(
            gSlotPtr.id,
            nir.Op.Field(gSelf, gLazyField),
            nir.Next.None
          ),
          nir.Inst.Let(
            gCasOk.id,
            nir.Op.CmpXchg(
              nir.Type.Ptr,
              gSlotPtr,
              nir.Val.Null,
              fEvalGlobal,
              weak = false,
              nir.Val.Int(nir.MemoryOrder.Value.AcqRel),
              nir.Val.Int(nir.MemoryOrder.Value.Acquire)
            ),
            nir.Next.None
          ),
          nir.Inst.If(
            gCasOk,
            nir.Next.Label(gUserHdr, Nil),
            nir.Next.Label(gRetryHdr, Nil)
          ),
          nir.Inst.Label(gUserHdr, Nil),
          nir.Inst.Let(
            gUserVal.id,
            nir.Op.Fieldload(nir.Type.Int, gSelf, gVolField),
            nir.Next.None
          ),
          nir.Inst.Let(
            gUserCond.id,
            nir.Op.Comp(nir.Comp.Sgt, nir.Type.Int, gUserVal, nir.Val.Int(0)),
            nir.Next.None
          ),
          nir.Inst.If(
            gUserCond,
            nir.Next.Label(gUserHdr, Nil),
            nir.Next.Label(gExit, Nil)
          ),
          nir.Inst.Label(gExit, Nil),
          nir.Inst.Ret(gCur)
        )
        val gDefn = nir.Defn.Define(
          nir.Attrs.None,
          lzyName,
          nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr),
          gInsts
        )
        val gHot = AllocationFastPath.computeHotLoopBlocks(
          gDefn,
          nir.ControlFlow.Graph(gInsts)
        )
        assertTrue(
          "Pre-Lower `Op.Fieldload` `$lzyINIT1` retry loop must be stripped while distinct `@volatile` `Op.Fieldload` loop stays hot",
          gHot.exists(_.id == gUserHdr) && !gHot.exists(_.id == gRetryHdr)
        )

        // (h) Sibling `$lzy` isolation (BOTH pre-`Lower` `Op.Fieldload`/`Op.Field`
        //     and post-`Lower` `Op.Elem` offsets): inside `foo$lzyINIT1`, a nested
        //     user loop whose header reads an inlined sibling `bar$lzy1` on `self`
        //     (even with `bar`'s `objCAS(..., Evaluating$)` inlined inside the
        //     user loop SCC) MUST stay hot while `foo$lzyINIT1`'s own outer retry
        //     loop is stripped.
        val hEntry = fresh()
        val hRetryHdr = fresh()
        val hCasBlk = fresh()
        val hUserHdr = fresh()
        val hExit = fresh()
        val hSelf = nir.Val.Local(fresh(), nir.Type.Ptr)
        val hCur = nir.Val.Local(fresh(), nir.Type.Ptr)
        val hIsEval = nir.Val.Local(fresh(), nir.Type.Bool)
        val hOwnSlot = nir.Val.Local(fresh(), nir.Type.Ptr)
        val hOwnCas = nir.Val.Local(fresh(), nir.Type.Bool)
        val hSibCur = nir.Val.Local(fresh(), nir.Type.Ptr)
        val hSibSlot = nir.Val.Local(fresh(), nir.Type.Ptr)
        val hSibCas = nir.Val.Local(fresh(), nir.Type.Bool)
        val hSibField = nir.Global.Member(
          nir.Global.Top("SyntheticLazy"),
          nir.Sig.Field("bar$lzy1")
        )
        val hPreInsts = Seq(
          nir.Inst.Label(hEntry, Seq(hSelf)),
          nir.Inst.Jump(nir.Next.Label(hRetryHdr, Nil)),
          nir.Inst.Label(hRetryHdr, Nil),
          nir.Inst.Let(
            hCur.id,
            nir.Op.Fieldload(nir.Type.Ptr, hSelf, gLazyField),
            nir.Next.None
          ),
          nir.Inst.Let(
            hIsEval.id,
            nir.Op.Comp(nir.Comp.Ieq, nir.Type.Ptr, hCur, fEvalGlobal),
            nir.Next.None
          ),
          nir.Inst.If(
            hIsEval,
            nir.Next.Label(hRetryHdr, Nil),
            nir.Next.Label(hCasBlk, Nil)
          ),
          nir.Inst.Label(hCasBlk, Nil),
          nir.Inst.Let(
            hOwnSlot.id,
            nir.Op.Field(hSelf, gLazyField),
            nir.Next.None
          ),
          nir.Inst.Let(
            hOwnCas.id,
            nir.Op.CmpXchg(
              nir.Type.Ptr,
              hOwnSlot,
              nir.Val.Null,
              fEvalGlobal,
              weak = false,
              nir.Val.Int(nir.MemoryOrder.Value.AcqRel),
              nir.Val.Int(nir.MemoryOrder.Value.Acquire)
            ),
            nir.Next.None
          ),
          nir.Inst.If(
            hOwnCas,
            nir.Next.Label(hUserHdr, Nil),
            nir.Next.Label(hRetryHdr, Nil)
          ),
          nir.Inst.Label(hUserHdr, Nil),
          nir.Inst.Let(
            hSibCur.id,
            nir.Op.Fieldload(nir.Type.Ptr, hSelf, hSibField),
            nir.Next.None
          ),
          nir.Inst.Let(
            hSibSlot.id,
            nir.Op.Field(hSelf, hSibField),
            nir.Next.None
          ),
          nir.Inst.Let(
            hSibCas.id,
            nir.Op.CmpXchg(
              nir.Type.Ptr,
              hSibSlot,
              nir.Val.Null,
              fEvalGlobal,
              weak = false,
              nir.Val.Int(nir.MemoryOrder.Value.AcqRel),
              nir.Val.Int(nir.MemoryOrder.Value.Acquire)
            ),
            nir.Next.None
          ),
          nir.Inst.If(
            hSibCas,
            nir.Next.Label(hExit, Nil),
            nir.Next.Label(hUserHdr, Nil)
          ),
          nir.Inst.Label(hExit, Nil),
          nir.Inst.Ret(hSibCur)
        )
        val hPreDefn = nir.Defn.Define(
          nir.Attrs.None,
          lzyName,
          nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr),
          hPreInsts
        )
        val hPreHot = AllocationFastPath.computeHotLoopBlocks(
          hPreDefn,
          nir.ControlFlow.Graph(hPreInsts)
        )
        assertTrue(
          "Pre-Lower sibling `bar$lzy1` inlined inside `foo$lzyINIT1`'s user loop must stay hot while `foo$lzy1` retry loop is stripped",
          hPreHot.exists(_.id == hUserHdr) && !hPreHot.exists(_.id == hRetryHdr)
        )

        // Post-Lower variant with distinct `Op.Elem` offsets `[0, 3]` (own) vs `[0, 2]` (sibling)
        val h2Entry = fresh()
        val h2RetryHdr = fresh()
        val h2CasBlk = fresh()
        val h2UserHdr = fresh()
        val h2Exit = fresh()
        val h2Self = nir.Val.Local(fresh(), nir.Type.Ptr)
        val h2OwnHdrSlot = nir.Val.Local(fresh(), nir.Type.Ptr)
        val h2OwnCasSlot = nir.Val.Local(fresh(), nir.Type.Ptr)
        val h2Cur = nir.Val.Local(fresh(), nir.Type.Ptr)
        val h2IsEval = nir.Val.Local(fresh(), nir.Type.Bool)
        val h2OwnCas = nir.Val.Local(fresh(), nir.Type.Bool)
        val h2SibSlot = nir.Val.Local(fresh(), nir.Type.Ptr)
        val h2SibCur = nir.Val.Local(fresh(), nir.Type.Ptr)
        val h2SibCas = nir.Val.Local(fresh(), nir.Type.Bool)
        val h2PostInsts = Seq(
          nir.Inst.Label(h2Entry, Seq(h2Self)),
          nir.Inst.Jump(nir.Next.Label(h2RetryHdr, Nil)),
          nir.Inst.Label(h2RetryHdr, Nil),
          nir.Inst.Let(
            h2OwnHdrSlot.id,
            nir.Op.Elem(fStructTy, h2Self, Seq(nir.Val.Int(0), nir.Val.Int(3))),
            nir.Next.None
          ),
          nir.Inst.Let(
            h2Cur.id,
            nir.Op
              .Load(nir.Type.Ptr, h2OwnHdrSlot, Some(nir.MemoryOrder.SeqCst)),
            nir.Next.None
          ),
          nir.Inst.Let(
            h2IsEval.id,
            nir.Op.Comp(nir.Comp.Ieq, nir.Type.Ptr, h2Cur, fEvalGlobal),
            nir.Next.None
          ),
          nir.Inst.If(
            h2IsEval,
            nir.Next.Label(h2RetryHdr, Nil),
            nir.Next.Label(h2CasBlk, Nil)
          ),
          nir.Inst.Label(h2CasBlk, Nil),
          nir.Inst.Let(
            h2OwnCasSlot.id,
            nir.Op.Elem(fStructTy, h2Self, Seq(nir.Val.Int(0), nir.Val.Int(3))),
            nir.Next.None
          ),
          nir.Inst.Let(
            h2OwnCas.id,
            nir.Op.CmpXchg(
              nir.Type.Ptr,
              h2OwnCasSlot,
              nir.Val.Null,
              fEvalGlobal,
              weak = false,
              nir.Val.Int(nir.MemoryOrder.Value.AcqRel),
              nir.Val.Int(nir.MemoryOrder.Value.Acquire)
            ),
            nir.Next.None
          ),
          nir.Inst.If(
            h2OwnCas,
            nir.Next.Label(h2UserHdr, Nil),
            nir.Next.Label(h2RetryHdr, Nil)
          ),
          nir.Inst.Label(h2UserHdr, Nil),
          nir.Inst.Let(
            h2SibSlot.id,
            nir.Op.Elem(fStructTy, h2Self, Seq(nir.Val.Int(0), nir.Val.Int(2))),
            nir.Next.None
          ),
          nir.Inst.Let(
            h2SibCur.id,
            nir.Op.Load(nir.Type.Ptr, h2SibSlot, Some(nir.MemoryOrder.SeqCst)),
            nir.Next.None
          ),
          nir.Inst.Let(
            h2SibCas.id,
            nir.Op.CmpXchg(
              nir.Type.Ptr,
              h2SibSlot,
              nir.Val.Null,
              fEvalGlobal,
              weak = false,
              nir.Val.Int(nir.MemoryOrder.Value.AcqRel),
              nir.Val.Int(nir.MemoryOrder.Value.Acquire)
            ),
            nir.Next.None
          ),
          nir.Inst.If(
            h2SibCas,
            nir.Next.Label(h2Exit, Nil),
            nir.Next.Label(h2UserHdr, Nil)
          ),
          nir.Inst.Label(h2Exit, Nil),
          nir.Inst.Ret(h2SibCur)
        )
        val h2PostDefn = nir.Defn.Define(
          nir.Attrs.None,
          lzyName,
          nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr),
          h2PostInsts
        )
        val h2PostHot = AllocationFastPath.computeHotLoopBlocks(
          h2PostDefn,
          nir.ControlFlow.Graph(h2PostInsts)
        )
        assertTrue(
          "Post-Lower inlined sibling slot `[0, 2]` inside `foo$lzyINIT1`'s user loop must stay hot after own `[0, 3]` outer retry loop is stripped",
          h2PostHot.exists(_.id == h2UserHdr) && !h2PostHot.exists(
            _.id == h2RetryHdr
          )
        )
      }
    }

    // 5. Single-threaded build regression: user `@volatile`/atomic loops inside
    //    `$lzyINIT*` must remain hot even without an outer multithreaded CAS loop.
    optimize(
      entry = "Main",
      sources = sources,
      setupConfig = _.withBaseName("MainST")
        .withGC(build.GC.helix)
        .withMode(build.Mode.releaseFast)
        .withMultithreading(false)
        .withOptimize(true)
        .withGarbageCollectorConfig(_.withCompressedReferences(true))
    ) { (config, optimized) =>
      val proxies =
        GenerateReflectiveProxies(optimized.dynimpls, optimized.defns)
      implicit val platform: PlatformInfo = PlatformInfo(config)
      implicit val metadata: Metadata =
        new Metadata(optimized, config, proxies)
      val origST = Generate(
        build.ScalaNative.encodedMainClass(config),
        optimized.defns ++ proxies
      )
      val lazyST = origST.collect {
        case d: nir.Defn.Define
            if d.name.sig.isMethod && AllocationFastPath.isLazyInitSig(
              d.name.sig
            ) =>
          d
      }
      Seq(
        "volatileLoopLazy",
        "atomicLoopLazy",
        "loopReadingOwnOtherLazy",
        "volatileLoopWithOtherLazy"
      ).foreach { label =>
        lazyST.find(_.name.show.contains(label)).foreach { d =>
          val hot = AllocationFastPath.computeHotLoopBlocks(
            d,
            nir.ControlFlow.Graph(d.insts)
          )
          assertTrue(
            s"Single-threaded $label (${d.name.show}) must preserve user volatile/atomic loop as hot",
            hot.nonEmpty
          )
        }
      }
    }
  }
}
