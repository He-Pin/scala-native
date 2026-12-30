package scala.scalanative
package codegen.llvm
package compat.os

import scala.scalanative.codegen.llvm.AbstractCodeGen

private[codegen] class WindowsLandingPadsCompat(codegen: AbstractCodeGen)
    extends OsCompat(codegen) {

  private var personalityFn, windowsEhLand: ir.GlobalId = _
  private lazy val helixEh = new HelixEhCompat(codegen)

  def personality: ir.Value = ir.Value.global(personalityFn)

  // The landing pads receive no unwind header to resume
  def supportsCleanupLandingPads: Boolean = false

  def genCleanupLandingPad(
      unwind: nir.Next.Unwind,
      pos: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = util.unsupported("cleanup landing pads")

  def cleanupRethrow: ir.GlobalId = util.unsupported("cleanup landing pads")

  def genPrelude(): Unit = {
    personalityFn =
      declare("scalanative_personality", types.i32, Nil, varargs = true)
    windowsEhLand =
      declare("scalanative_windows_eh_land", types.ptr, Seq(types.ptr))
    helixEh.declareTakeCurrentException((name, ret, args, attrs) =>
      declare(name, ret, args, attributeList = attrs)
    )
  }

  def genBlockAlloca(block: nir.ControlFlow.Block): Unit = ()

  /** Unlike on Unix, the landing pad receives the exception itself, which is
   *  refreshed via `scalanative_windows_eh_land` so any moving-GC relocation
   *  during Unmanaged host cleanups updates the landed reference.
   */
  def genLandingPad(
      unwind: nir.Next.Unwind,
      pos: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = if (helixEh.useTokenLandingPads) {
    // The runtime keeps the exception, up to date, until the pad takes it
    helixEh.genTokenLandingPad(
      unwind,
      cleanup = false,
      runsOnCatchHook = false,
      pos,
      scopeId
    )
  } else {
    val nir.Next.Unwind(nir.Val.Local(excname, _), next) = unwind: @unchecked
    val rawExc = codegen.freshLocal(types.ptr)
    startLandingPad(excname, cleanup = false, rawExc)
    genReference(codegen.localOf(excname, types.ptr)) { result =>
      functionBuilder
        .call(windowsEhLand, ir.Values(ir.Value.local(rawExc)), result)
      codegen.dbgLocation(pos, scopeId)
    }
    functionBuilder.br(codegen.target(next))
  }
}
