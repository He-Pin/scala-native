package scala.scalanative
package codegen.llvm
package compat.os

/** Isolated Helix GC exception-handling helpers for `landingpad token` modes
 *  (`SCALANATIVE_HELIX_DIRECT_SP` and `GC_HELIX_POST_OPT_SP`).
 *
 *  Kept outside `UnixCompat.scala` so upstream merges stay minimal.
 */
private[os] final class HelixEhCompat(codegen: AbstractCodeGen) {

  private var scalanativeTakeCurrentException: ir.GlobalId = _

  def useTokenLandingPads: Boolean =
    codegen.helixDirectStatepointEnabled ||
      codegen.helixPostOptStatepointEnabled

  def declareTakeCurrentException(
      declare: (String, ir.TypeId, Seq[ir.TypeId], ir.AttributeListId) => ir.GlobalId
  ): Unit = {
    if (!useTokenLandingPads) return
    val mb = codegen.moduleBuilder
    val leafAttr = mb.attributes.list(
      fn = mb.attributes.set(ir.Attribute.Str("gc-leaf-function", ""))
    )
    scalanativeTakeCurrentException = declare(
      "scalanative_take_current_exception",
      codegen.gcPtrType,
      Nil,
      leafAttr
    )
  }

  def genTokenLandingPad(
      unwind: nir.Next.Unwind,
      cleanup: Boolean,
      pos: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    val nir.Next.Unwind(nir.Val.Local(excname, _), next) = unwind: @unchecked
    val fb = codegen.functionBuilder
    val mb = codegen.moduleBuilder
    val types = codegen.types
    val ptr = types.ptr

    val excpad = codegen.landingPadOf(excname)
    val excsucc = codegen.landingPadSuccOf(excname)
    val exc = codegen.localOf(excname, codegen.gcPtrType)
    val lpToken = codegen.freshLocal(types.token)

    fb.startBlock(excpad)
    if (cleanup)
      fb.landingPad(
        types.token,
        cleanup = true,
        ir.Values.empty,
        Array.empty,
        lpToken
      )
    else {
      val catchAll = ir.Value.const(mb.constants.nullOf(ptr))
      fb.landingPad(
        types.token,
        cleanup = false,
        ir.Values(catchAll),
        Array(false),
        lpToken
      )
    }
    codegen.emitLandingPadRelocates(excname, ir.Value.local(lpToken))
    fb.br(excsucc)

    fb.startBlock(excsucc)
    fb.call(scalanativeTakeCurrentException, ir.Values.empty, exc)
    codegen.dbgLocation(pos, scopeId)
    codegen.recordLandingPadExit(excname, excsucc, exc)
    fb.br(codegen.target(next))
  }
}
