// SPDX-License-Identifier: Apache-2.0
// Licensed to the Apache Software Foundation (ASF) under one or more
// contributor license agreements.  See the NOTICE file distributed with
// this work for additional information regarding copyright ownership.
// The ASF licenses this file to You under the Apache License, Version 2.0
// (the "License"); you may not use this file except in compliance with
// the License.  You may obtain a copy of the License at
//
//    http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

// scalafmt: {maxColumn = 160}
package scala.scalanative
package codegen

import org.junit.Assert._
import org.junit.Test

class HelixCompilerOptsTest {

  implicit private val pos: nir.SourcePosition = nir.SourcePosition.NoPosition
  implicit private val scope: nir.ScopeId = nir.ScopeId.TopLevel

  private def envOf(pairs: (String, String)*): String => Option[String] = {
    val map = pairs.toMap
    map.get
  }

  private def makeLambdaDefn(
      insts: Seq[nir.Inst],
      implName: nir.Global = nir.Global.Member(
        nir.Global.Top("test.Owner"),
        nir.Sig.Method("applyImpl", Seq(nir.Type.Int, nir.Type.Int))
      ),
      captureTypes: Seq[nir.Type] = Seq(nir.Type.Int),
      captures: Seq[nir.Val] = Seq(nir.Val.Int(42))
  ): (nir.Defn.Define, nir.Local, nir.Op.Lambda) = {
    val lamLocal = nir.Local(1L)
    val lamDesc = nir.LambdaDescriptor(
      traits = Seq(nir.Global.Top("scala.Function1")),
      sam = nir.Sig.Method("apply", Seq(nir.Type.Int, nir.Type.Int)),
      captureTypes = captureTypes,
      bridges = Seq.empty
    )
    val lamOp = nir.Op.Lambda(
      lamDesc,
      nir.Val.Global(implName, nir.Type.Ptr),
      captures
    )
    val defn = nir.Defn.Define(
      nir.Attrs.None,
      nir.Global.Member(
        nir.Global.Top("test.Owner"),
        nir.Sig.Method("caller", Seq(nir.Type.Unit))
      ),
      nir.Type.Function(Seq.empty, nir.Type.Unit),
      insts
    )
    (defn, lamLocal, lamOp)
  }

  @Test def statepointGateDefaultSafe(): Unit = {
    assertFalse(
      "Default must not enable precise statepoint mode",
      HelixStatepointGate.isPreciseStatepointMode(true, envOf())
    )
    assertFalse(
      "Non-Helix GC must disable precise statepoint mode even with SP env set",
      HelixStatepointGate.isPreciseStatepointMode(false, envOf("GC_HELIX_POST_OPT_SP" -> "1"))
    )
    assertFalse(
      "Default must keep GCHelixPinRefReg enabled",
      HelixStatepointGate.shouldElidePinRefReg(true, envOf())
    )
    assertFalse(
      "narrowSlotsSupported = false MUST block elision even when both env flags are set",
      HelixStatepointGate.shouldElidePinRefReg(
        useHelixGCBarriers = true,
        env = envOf("GC_HELIX_POST_OPT_SP" -> "1", "GC_HELIX_ELIDE_PIN_REF_REG" -> "1"),
        narrowSlotsSupported = false
      )
    )
    assertFalse(
      "Precise statepoint mode alone must still keep GCHelixPinRefReg enabled",
      HelixStatepointGate.shouldElidePinRefReg(
        useHelixGCBarriers = true,
        env = envOf("GC_HELIX_POST_OPT_SP" -> "1"),
        narrowSlotsSupported = true
      )
    )
    assertFalse(
      "Opt-in flag without precise statepoint mode must stay off",
      HelixStatepointGate.shouldElidePinRefReg(
        useHelixGCBarriers = true,
        env = envOf("GC_HELIX_ELIDE_PIN_REF_REG" -> "1"),
        narrowSlotsSupported = true
      )
    )
    assertFalse(
      "Non-Helix GC must never elide GCHelixPinRefReg",
      HelixStatepointGate.shouldElidePinRefReg(
        useHelixGCBarriers = false,
        env = envOf("GC_HELIX_POST_OPT_SP" -> "1", "GC_HELIX_ELIDE_PIN_REF_REG" -> "1"),
        narrowSlotsSupported = true
      )
    )
    for (falsy <- Seq("0", "", "  ", "false", "no")) {
      assertFalse(
        s"Falsy opt-in value '$falsy' must keep GCHelixPinRefReg enabled",
        HelixStatepointGate.shouldElidePinRefReg(
          useHelixGCBarriers = true,
          env = envOf("GC_HELIX_POST_OPT_SP" -> "1", "GC_HELIX_ELIDE_PIN_REF_REG" -> falsy),
          narrowSlotsSupported = true
        )
      )
      assertFalse(
        s"Falsy statepoint value '$falsy' must stay off",
        HelixStatepointGate.shouldElidePinRefReg(
          useHelixGCBarriers = true,
          env = envOf("GC_HELIX_POST_OPT_SP" -> falsy, "GC_HELIX_ELIDE_PIN_REF_REG" -> "1"),
          narrowSlotsSupported = true
        )
      )
    }
  }

  @Test def statepointGateElidesOnlyWhenAllPrerequisitesActive(): Unit = {
    assertTrue(
      HelixStatepointGate.shouldElidePinRefReg(
        useHelixGCBarriers = true,
        env = envOf("GC_HELIX_POST_OPT_SP" -> "1", "GC_HELIX_ELIDE_PIN_REF_REG" -> "1"),
        narrowSlotsSupported = true
      )
    )
    assertTrue(HelixStatepointGate.isDirectStatepointEnv(envOf("GC_HELIX_POST_OPT_SP" -> " 1 ")))
    assertFalse(HelixStatepointGate.isDirectStatepointEnv(envOf("GC_HELIX_POST_OPT_SP" -> "false")))
  }

  @Test def compactStackMapsOnlyForTheRuntimeThatReadsThem(): Unit = {
    import HelixStatepointGate.useCompactStackMaps
    val sp = "GC_HELIX_POST_OPT_SP" -> "1"
    assertFalse(useCompactStackMaps(true, envOf()))
    assertTrue(useCompactStackMaps(true, envOf(sp)))
    assertTrue(useCompactStackMaps(true, envOf(sp, "GC_HELIX_STACKFRAME" -> "0")))
    // Read by the code of the other collectors and of the stack slices too
    assertFalse(useCompactStackMaps(false, envOf(sp)))
    assertFalse(useCompactStackMaps(true, envOf(sp, "GC_HELIX_STACKFRAME" -> "1")))
    for (off <- Seq("0", "false", " FALSE "))
      assertFalse(useCompactStackMaps(true, envOf(sp, "GC_HELIX_COMPACT_STACK_MAPS" -> off)))
  }

  @Test def refCapturingLambdasLeaveTheStackInPreciseStatepointMode(): Unit = {
    import HelixStatepointGate.stackLambdasMayCaptureRefs
    val sp = "GC_HELIX_POST_OPT_SP" -> "1"
    // Other collectors and conservative Helix keep them on the stack
    assertTrue(stackLambdasMayCaptureRefs(false, envOf()))
    assertTrue(stackLambdasMayCaptureRefs(false, envOf(sp)))
    assertTrue(stackLambdasMayCaptureRefs(true, envOf()))
    assertTrue(stackLambdasMayCaptureRefs(true, envOf("GC_HELIX_POST_OPT_SP" -> "0")))
    // Precise stack roots come from stack maps, which do not describe them
    assertFalse(stackLambdasMayCaptureRefs(true, envOf(sp)))
    assertFalse(stackLambdasMayCaptureRefs(true, envOf("GC_HELIX_POST_OPT_SP" -> " TRUE ")))
  }

  @Test def inlinePollsFollowPreciseStatepointsAndCanBeTurnedOff(): Unit = {
    val sp = "GC_HELIX_POST_OPT_SP" -> "1"
    def pollsInlined(
        helix: Boolean,
        optimized: Boolean,
        env: (String, String)*
    ) = HelixStatepointGate.useInlinePolls(helix, optimized, envOf(env: _*))
    assertFalse(
      "Without the statepoint plugin nothing expands the poll",
      pollsInlined(true, true)
    )
    assertFalse(
      "Non-Helix GCs read another flag in their poll",
      pollsInlined(false, true, sp)
    )
    assertTrue(pollsInlined(true, true, sp))
    assertTrue(pollsInlined(true, true, sp, "GC_HELIX_INLINE_POLLS" -> "1"))
    Seq("0", "false", " FALSE ").foreach { off =>
      assertFalse(
        off,
        pollsInlined(true, true, sp, "GC_HELIX_INLINE_POLLS" -> off)
      )
    }
  }

  @Test def inlineAllocsFollowPreciseStatepointsLayoutAndMode(): Unit = {
    val sp = "GC_HELIX_POST_OPT_SP" -> "1"
    def inlined(
        helix: Boolean = true,
        layout: Boolean = true,
        optimized: Boolean = true
    )(env: (String, String)*) =
      HelixStatepointGate.useInlineAllocs(
        helix,
        layout,
        optimized,
        envOf(env: _*)
      )
    assertTrue(inlined()(sp))
    assertFalse("Nothing expands the allocation", inlined()())
    assertFalse("Another GC has other buffers", inlined(helix = false)(sp))
    assertFalse("Debug builds keep the call", inlined(optimized = false)(sp))
    Seq("1", "true", " TRUE ").foreach { on =>
      val forced = "GC_HELIX_INLINE_ALLOC" -> on
      assertTrue(on, inlined(optimized = false)(sp, forced))
      assertFalse(
        "The plugin only knows one object layout",
        inlined(layout = false)(sp, forced)
      )
      assertFalse("Needs the statepoint plugin", inlined()(forced))
    }
    Seq("0", "false", " FALSE ").foreach { off =>
      assertFalse(off, inlined()(sp, "GC_HELIX_INLINE_ALLOC" -> off))
    }
    assertEquals("tls", HelixStatepointGate.allocThreadKind(true))
    assertEquals("global", HelixStatepointGate.allocThreadKind(false))
  }

  @Test def inlinePollsStayCallsInUnoptimizedBuildsUnlessForced(): Unit = {
    val sp = "GC_HELIX_POST_OPT_SP" -> "1"
    def pollsInlined(env: (String, String)*) =
      HelixStatepointGate.useInlinePolls(true, false, envOf(env: _*))
    assertFalse(
      "An unoptimized build pays for the merged values with stack slots",
      pollsInlined(sp)
    )
    Seq("1", "true", " TRUE ").foreach { on =>
      assertTrue(on, pollsInlined(sp, "GC_HELIX_INLINE_POLLS" -> on))
    }
    assertFalse(pollsInlined(sp, "GC_HELIX_INLINE_POLLS" -> "0"))
    assertFalse(
      "Forcing it on still needs the statepoint plugin",
      pollsInlined("GC_HELIX_INLINE_POLLS" -> "1")
    )
  }

  @Test def lateCompressedRefsGateNeedsPreciseStatepoints(): Unit = {
    val sp = "GC_HELIX_POST_OPT_SP" -> "1"
    val late = "GC_HELIX_LATE_COMPRESSED_REFS"
    def lateRefs(helix: Boolean, env: (String, String)*): Boolean =
      HelixStatepointGate.useLateCompressedRefs(helix, envOf(env: _*))
    assertTrue(
      "Late helpers must be on by default in precise-statepoint mode",
      lateRefs(helix = true, sp)
    )
    Seq("0", "false").foreach { off =>
      assertFalse(
        "A falsy flag must keep every pin",
        lateRefs(helix = true, sp, late -> off)
      )
    }
    Seq("1", "true").foreach { on =>
      assertTrue(
        "A truthy flag must keep late helpers on",
        lateRefs(helix = true, sp, late -> on)
      )
    }
    assertFalse(
      "Without the statepoint plugin nothing lowers the helpers",
      lateRefs(helix = true)
    )
    assertFalse(
      "Without the statepoint plugin nothing lowers the helpers, so the flag alone MUST NOT enable them",
      lateRefs(helix = true, late -> "1")
    )
    assertFalse(
      "Non-Helix GCs must never emit late helpers",
      lateRefs(helix = false, sp, late -> "1")
    )
    assertFalse(
      "Late helpers are independent from pin elision, which stays blocked by narrowSlotsSupported = false",
      HelixStatepointGate.shouldElidePinRefReg(true, envOf(sp, late -> "1", "GC_HELIX_ELIDE_PIN_REF_REG" -> "1"))
    )
  }

  @Test def lateCompressedRefHelpersAreDistinctAndRoundTrip(): Unit = {
    import HelixBarriers.LateRefHelper
    assertEquals(16, LateRefHelper.all.size)
    assertEquals(16, LateRefHelper.all.map(_.name).distinct.size)
    LateRefHelper.all.foreach { helper =>
      assertEquals(Some(helper), LateRefHelper.get(helper.name))
      assertTrue(helper.name.toString, LateRefHelper.attrs.isExtern)
      assertEquals(nir.Attr.NoInline, LateRefHelper.attrs.inlineHint)
      if (helper.isDecode) {
        assertEquals("helix-late-decode", helper.pluginAttr)
        assertEquals(nir.Type.Function(Seq(nir.Type.Int), nir.Rt.Object), helper.sig)
        assertEquals(helper, LateRefHelper.decode(helper.shape, helper.nonNull))
      } else {
        assertEquals("helix-late-encode", helper.pluginAttr)
        assertEquals(nir.Type.Function(Seq(nir.Rt.Object), nir.Type.Int), helper.sig)
        assertEquals(helper, LateRefHelper.encode(helper.shape, helper.nonNull))
      }
    }
    assertEquals(None, LateRefHelper.get(HelixBarriers.GCHelixPinRefRegName))
    assertEquals(16, LateRefHelper.injects.size)
  }

  @Test def lambdaEscapeOptInFlagDefaultOff(): Unit = {
    assertFalse(HelixLambdaEscape.isOptInEnabled(envOf()))
    for (falsy <- Seq("0", "", "  ", "false", "no")) {
      assertFalse(HelixLambdaEscape.isOptInEnabled(envOf("GC_HELIX_ONESHOT_STACK_LAMBDA" -> falsy)))
    }
    for (truthy <- Seq("1", " 1 ", "true", " true ", "TRUE")) {
      assertTrue(HelixLambdaEscape.isOptInEnabled(envOf("GC_HELIX_ONESHOT_STACK_LAMBDA" -> truthy)))
    }
  }

  @Test def lambdaEscapeHeapRefAndPtrCapturesRejectedUnderHelix(): Unit = {
    val objTy = nir.Type.Ref(nir.Global.Top("java.lang.Object"))
    val optInEnv = envOf("GC_HELIX_ONESHOT_STACK_LAMBDA" -> "1")
    val nonEscapingInsts = Seq(
      nir.Inst.Label(nir.Local(0L), Seq.empty),
      nir.Inst.Ret(nir.Val.Unit)
    )

    val rejectedTypes = Seq(
      objTy,
      nir.Type.Ptr,
      nir.Type.StructValue(Seq(nir.Type.Int, objTy)),
      nir.Type.StructValue(Seq(nir.Type.Long, nir.Type.Ptr)),
      nir.Type.ArrayValue(objTy, 2)
    )
    for (capTy <- rejectedTypes) {
      val (defn, lamLocal, lamOp) = makeLambdaDefn(
        nonEscapingInsts,
        captureTypes = Seq(capTy),
        captures = Seq(nir.Val.Null)
      )
      assertFalse(
        s"Capture type $capTy must stay on heap under Helix barriers in one-shot-only mode",
        HelixLambdaEscape.canStackAllocOneShot(useHelixGCBarriers = true, defn, lamLocal, lamOp, optInEnv)
      )
    }

    val primStructTy = nir.Type.StructValue(Seq(nir.Type.Int, nir.Type.Long))
    val (primDefn, primLamLocal, primLamOp) = makeLambdaDefn(
      nonEscapingInsts,
      captureTypes = Seq(primStructTy),
      captures = Seq(nir.Val.StructValue(Seq(nir.Val.Int(1), nir.Val.Long(2L))))
    )
    assertTrue(
      "Primitive-only StructValue([Int, Long]) capture must be allowed",
      HelixLambdaEscape.canStackAllocOneShot(useHelixGCBarriers = true, primDefn, primLamLocal, primLamOp, optInEnv)
    )
  }

  @Test def lambdaEscapePositivePrimitiveNonEscapingAliases(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val copyVal = nir.Val.Local(nir.Local(2L), nir.Type.Ptr)
    val castVal = nir.Val.Local(nir.Local(3L), nir.Type.Ptr)
    val elemVal = nir.Val.Local(nir.Local(4L), nir.Type.Ptr)
    val fld = nir.Global.Member(nir.Global.Top("test.Lam"), nir.Sig.Field("x"))
    val (defn, lamLocal, lamOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Let(nir.Local(2L), nir.Op.Copy(lamVal), nir.Next.None),
        nir.Inst.Let(nir.Local(3L), nir.Op.Conv(nir.Conv.Bitcast, nir.Type.Ptr, copyVal), nir.Next.None),
        nir.Inst.Let(nir.Local(4L), nir.Op.Elem(nir.Type.Int, castVal, Seq(nir.Val.Int(0))), nir.Next.None),
        nir.Inst.Let(nir.Local(5L), nir.Op.Fieldload(nir.Type.Int, elemVal, fld), nir.Next.None),
        nir.Inst.Ret(nir.Val.Unit)
      )
    )
    assertTrue(
      "Primitive-only lambda with non-escaping Copy/Bitcast/Elem/Fieldload must be allowed under opt-in",
      HelixLambdaEscape.canStackAllocOneShot(
        useHelixGCBarriers = true,
        defn,
        lamLocal,
        lamOp,
        envOf("GC_HELIX_ONESHOT_STACK_LAMBDA" -> "1")
      )
    )
  }

  @Test def lambdaEscapeDirectSelfInvokeFailClosedAndStrictReceiver(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val implName = nir.Global.Member(
      nir.Global.Top("test.Owner"),
      nir.Sig.Method("applyImpl", Seq(nir.Type.Ptr, nir.Type.Int, nir.Type.Int))
    )
    val implVal = nir.Val.Global(implName, nir.Type.Ptr)
    val callSig = nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Int), nir.Type.Int)
    val (defn, lamLocal, lamOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Let(nir.Local(2L), nir.Op.Call(callSig, implVal, Seq(lamVal, nir.Val.Int(7))), nir.Next.None),
        nir.Inst.Ret(nir.Val.Local(nir.Local(2L), nir.Type.Int))
      ),
      implName = implName
    )
    assertTrue(
      "Direct self-invoke MUST be rejected by default without non-suspension proof",
      HelixLambdaEscape.escapesIntraProcedural(defn, lamLocal, lamOp)
    )
    assertFalse(
      "Direct self-invoke with direct Local receiver allowed only when proven non-suspending",
      HelixLambdaEscape.escapesIntraProcedural(defn, lamLocal, lamOp, calleeProvenNonSuspending = true)
    )

    val compoundReceiver = nir.Val.StructValue(Seq(lamVal))
    val (compoundDefn, compoundLocal, compoundOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Let(nir.Local(2L), nir.Op.Call(callSig, implVal, Seq(compoundReceiver, nir.Val.Int(7))), nir.Next.None),
        nir.Inst.Ret(nir.Val.Unit)
      ),
      implName = implName
    )
    assertTrue(
      "isDirectSelfInvoke MUST reject compound StructValue wrapping alias in args.head",
      HelixLambdaEscape.escapesIntraProcedural(compoundDefn, compoundLocal, compoundOp, calleeProvenNonSuspending = true)
    )
  }

  @Test def lambdaEscapeReturnEscapes(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val (defn, lamLocal, lamOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Ret(lamVal)
      )
    )
    assertTrue(HelixLambdaEscape.escapesIntraProcedural(defn, lamLocal, lamOp))
  }

  @Test def lambdaEscapeAggregateAndConstNestedAliasEscapes(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val structAgg = nir.Val.StructValue(Seq(nir.Val.Int(0), lamVal))
    val arrAgg = nir.Val.ArrayValue(nir.Type.Ptr, Seq(lamVal))
    val constAgg = nir.Val.Const(lamVal)

    val (defnStruct, lamLocal1, lamOp1) = makeLambdaDefn(
      Seq(nir.Inst.Label(nir.Local(0L), Seq.empty), nir.Inst.Ret(structAgg))
    )
    assertTrue(HelixLambdaEscape.escapesIntraProcedural(defnStruct, lamLocal1, lamOp1))

    val (defnArr, lamLocal2, lamOp2) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Let(nir.Local(3L), nir.Op.Store(nir.Type.ArrayValue(nir.Type.Ptr, 1), nir.Val.Null, arrAgg), nir.Next.None),
        nir.Inst.Ret(nir.Val.Unit)
      )
    )
    assertTrue(HelixLambdaEscape.escapesIntraProcedural(defnArr, lamLocal2, lamOp2))

    val (defnConst, lamLocal3, lamOp3) = makeLambdaDefn(
      Seq(nir.Inst.Label(nir.Local(0L), Seq.empty), nir.Inst.Ret(constAgg))
    )
    assertTrue(
      "Lambda nested in Val.Const return must escape",
      HelixLambdaEscape.escapesIntraProcedural(defnConst, lamLocal3, lamOp3)
    )
  }

  @Test def lambdaEscapeCopyCycleAndSelfPhiTerminates(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val phiParam = nir.Val.Local(nir.Local(10L), nir.Type.Ptr)
    val copyA = nir.Val.Local(nir.Local(11L), nir.Type.Ptr)
    val copyB = nir.Val.Local(nir.Local(12L), nir.Type.Ptr)
    val (defn, lamLocal, lamOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Let(nir.Local(11L), nir.Op.Copy(copyB), nir.Next.None),
        nir.Inst.Let(nir.Local(12L), nir.Op.Copy(copyA), nir.Next.None),
        nir.Inst.Jump(nir.Next.Label(nir.Local(9L), Seq(lamVal))),
        nir.Inst.Label(nir.Local(9L), Seq(phiParam)),
        nir.Inst.If(nir.Val.True, nir.Next.Label(nir.Local(9L), Seq(phiParam)), nir.Next.Label(nir.Local(13L), Seq.empty)),
        nir.Inst.Label(nir.Local(13L), Seq.empty),
        nir.Inst.Ret(nir.Val.Unit)
      )
    )
    assertFalse(
      "Cyclic Copy chain and self-phi loop must terminate and remain non-escaping",
      HelixLambdaEscape.escapesIntraProcedural(defn, lamLocal, lamOp)
    )
  }

  @Test def lambdaEscapeSwitchCasePhiAndNestedUnwind(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val phiParam = nir.Val.Local(nir.Local(10L), nir.Type.Ptr)
    val excVal = nir.Val.Local(nir.Local(8L), nir.Type.Ptr)

    val (switchDefn, switchLocal, switchOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Switch(
          nir.Val.Int(0),
          nir.Next.Label(nir.Local(11L), Seq.empty),
          Seq(nir.Next.Case(nir.Val.Int(1), nir.Next.Label(nir.Local(9L), Seq(lamVal))))
        ),
        nir.Inst.Label(nir.Local(9L), Seq(phiParam)),
        nir.Inst.Ret(phiParam),
        nir.Inst.Label(nir.Local(11L), Seq.empty),
        nir.Inst.Ret(nir.Val.Unit)
      )
    )
    assertTrue(
      "Switch Next.Case phi propagation into Ret must escape",
      HelixLambdaEscape.escapesIntraProcedural(switchDefn, switchLocal, switchOp)
    )

    val nestedUnwind = nir.Next.Unwind(
      excVal,
      nir.Next.Case(lamVal, nir.Next.Label(nir.Local(7L), Seq.empty))
    )
    val (unwindCaseDefn, unwindLocal, unwindOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Throw(nir.Val.Null, nestedUnwind),
        nir.Inst.Label(nir.Local(7L), Seq.empty),
        nir.Inst.Ret(nir.Val.Unit)
      )
    )
    assertTrue(
      "Alias nested in Next.Case inside Next.Unwind must escape",
      HelixLambdaEscape.escapesIntraProcedural(unwindCaseDefn, unwindLocal, unwindOp)
    )
  }

  @Test def lambdaEscapeUnwindHandlerArgEscapes(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val excVal = nir.Val.Local(nir.Local(8L), nir.Type.Ptr)
    val handlerParam = nir.Val.Local(nir.Local(9L), nir.Type.Ptr)
    val unwindNext = nir.Next.Unwind(excVal, nir.Next.Label(nir.Local(7L), Seq(lamVal)))
    val (defn, lamLocal, lamOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Throw(nir.Val.Null, unwindNext),
        nir.Inst.Label(nir.Local(7L), Seq(handlerParam)),
        nir.Inst.Ret(nir.Val.Unit)
      )
    )
    assertTrue(
      "Lambda passed as Next.Unwind handler argument must escape",
      HelixLambdaEscape.escapesIntraProcedural(defn, lamLocal, lamOp)
    )
  }

  @Test def lambdaEscapePhiAliasReturnEscapes(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val phiParam = nir.Val.Local(nir.Local(10L), nir.Type.Ptr)
    val (defn, lamLocal, lamOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Jump(nir.Next.Label(nir.Local(9L), Seq(lamVal))),
        nir.Inst.Label(nir.Local(9L), Seq(phiParam)),
        nir.Inst.Ret(phiParam)
      )
    )
    assertTrue(HelixLambdaEscape.escapesIntraProcedural(defn, lamLocal, lamOp))
  }

  @Test def lambdaEscapeAllStoreMethodBoxUnboxAndCalleeEscapes(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val boxVal = nir.Val.Local(nir.Local(5L), nir.Type.Ptr)
    val fld = nir.Global.Member(nir.Global.Top("test.Box"), nir.Sig.Field("f"))
    val callSig = nir.Type.Function(Seq.empty, nir.Type.Unit)

    val cases: Seq[(String, nir.Op)] = Seq(
      "Fieldstore value" -> nir.Op.Fieldstore(nir.Type.Ptr, boxVal, fld, lamVal),
      "Arraystore value" -> nir.Op.Arraystore(nir.Type.Ptr, boxVal, nir.Val.Int(0), lamVal),
      "Store value" -> nir.Op.Store(nir.Type.Ptr, boxVal, lamVal),
      "Varstore value" -> nir.Op.Varstore(boxVal, lamVal),
      "Method receiver" -> nir.Op.Method(lamVal, nir.Sig.Method("apply", Seq(nir.Type.Unit))),
      "Box" -> nir.Op.Box(nir.Type.Ref(nir.Global.Top("java.lang.Object")), lamVal),
      "Unbox" -> nir.Op.Unbox(nir.Type.Ref(nir.Global.Top("java.lang.Object")), lamVal),
      "Call callee" -> nir.Op.Call(callSig, lamVal, Seq.empty)
    )
    for ((label, op) <- cases) {
      val (defn, lamLocal, lamOp) = makeLambdaDefn(
        Seq(
          nir.Inst.Label(nir.Local(0L), Seq.empty),
          nir.Inst.Let(nir.Local(6L), op, nir.Next.None),
          nir.Inst.Ret(nir.Val.Unit)
        )
      )
      assertTrue(
        s"$label with lambda alias must escape",
        HelixLambdaEscape.escapesIntraProcedural(defn, lamLocal, lamOp)
      )
    }
  }

  @Test def lambdaEscapeUnknownCallEscapes(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val other = nir.Val.Global(
      nir.Global.Member(nir.Global.Top("test.Other"), nir.Sig.Method("sink", Seq(nir.Type.Ptr, nir.Type.Unit))),
      nir.Type.Ptr
    )
    val callSig = nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Unit)
    val (defn, lamLocal, lamOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Let(nir.Local(2L), nir.Op.Call(callSig, other, Seq(lamVal)), nir.Next.None),
        nir.Inst.Ret(nir.Val.Unit)
      )
    )
    assertTrue(HelixLambdaEscape.escapesIntraProcedural(defn, lamLocal, lamOp))
  }

  @Test def lambdaEscapePtrtointEscapes(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val (defn, lamLocal, lamOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Let(nir.Local(2L), nir.Op.Conv(nir.Conv.Ptrtoint, nir.Type.Long, lamVal), nir.Next.None),
        nir.Inst.Ret(nir.Val.Unit)
      )
    )
    assertTrue(HelixLambdaEscape.escapesIntraProcedural(defn, lamLocal, lamOp))
  }

  @Test def lambdaEscapeSelfInvokeNonReceiverArgEscapes(): Unit = {
    val lamVal = nir.Val.Local(nir.Local(1L), nir.Type.Ptr)
    val implName = nir.Global.Member(
      nir.Global.Top("test.Owner"),
      nir.Sig.Method("applyImpl", Seq(nir.Type.Ptr, nir.Type.Ptr, nir.Type.Int))
    )
    val implVal = nir.Val.Global(implName, nir.Type.Ptr)
    val callSig = nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Ptr), nir.Type.Int)
    val (defn, lamLocal, lamOp) = makeLambdaDefn(
      Seq(
        nir.Inst.Label(nir.Local(0L), Seq.empty),
        nir.Inst.Let(nir.Local(2L), nir.Op.Call(callSig, implVal, Seq(lamVal, lamVal)), nir.Next.None),
        nir.Inst.Ret(nir.Val.Unit)
      ),
      implName = implName
    )
    assertTrue(
      HelixLambdaEscape.escapesIntraProcedural(defn, lamLocal, lamOp, calleeProvenNonSuspending = true)
    )
  }
}
