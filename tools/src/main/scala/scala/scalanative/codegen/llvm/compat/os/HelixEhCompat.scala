package scala.scalanative
package codegen.llvm
package compat.os

/** Isolated Helix GC exception-handling helpers for `landingpad token` mode
 *  (`GC_HELIX_POST_OPT_SP`).
 *
 *  Kept outside `UnixCompat.scala` so upstream merges stay minimal.
 */
private[os] final class HelixEhCompat(codegen: AbstractCodeGen) {

  private var scalanativeTakeCurrentException: ir.GlobalId = _

  def useTokenLandingPads: Boolean =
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

  /** @param runsOnCatchHook
   *    whether the pad runs the hook of the exception, on targets where the
   *    handlers that `Lower` emits do not
   */
  def genTokenLandingPad(
      unwind: nir.Next.Unwind,
      cleanup: Boolean,
      runsOnCatchHook: Boolean,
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
    // Handler phis name `excsucc` as their predecessor, so the exception is
    // taken in a block of its own and `excsucc` stays the only way out.
    val exctake = fb.newBlock(codegen.nirName(excname.id, ".landingpad.take"))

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
    fb.br(exctake)

    fb.startBlock(exctake)
    fb.call(scalanativeTakeCurrentException, ir.Values.empty, exc)
    codegen.dbgLocation(pos, scopeId)
    if (runsOnCatchHook && codegen.isLinked(OnCatchHandlerName))
      genOnCatchHook(excname, exc, excsucc, pos, scopeId)
    else fb.br(excsucc)

    fb.startBlock(excsucc)
    fb.br(codegen.target(next))
  }

  /** Runs the hook the exception carries for being caught, as
   *  `scalanative_catch` and `scalanative_enter_cleanup` do for the landing
   *  pads that are not token ones: a `StackOverflowError` re-arms the stack
   *  guard of its thread there.
   *
   *  `scalanative_take_current_exception` is a leaf and cannot run it: the
   *  hook is Scala code, and its callers need a stack map entry. The two calls
   *  here are ordinary ones, statepoints after the rewrite, with the exception
   *  as a live root across them.
   */
  private def genOnCatchHook(
      excname: nir.Local,
      exc: ir.LocalId,
      excsucc: ir.BlockId,
      pos: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    val fb = codegen.functionBuilder
    val mb = codegen.moduleBuilder
    val types = codegen.types
    val ptr = types.ptr

    val hook = codegen.freshLocal(ptr)
    val noHook = codegen.freshLocal(types.i1)
    val exchook = fb.newBlock(codegen.nirName(excname.id, ".landingpad.hook"))
    val excArg = ir.Values(ir.Value.local(exc))

    fb.call(codegen.globalRef(OnCatchHandlerName), excArg, hook)
    codegen.dbgLocation(pos, scopeId)
    fb.icmp(
      ir.IntPredicate.Eq,
      ir.Value.local(hook),
      ir.Value.const(mb.constants.nullOf(ptr)),
      noHook
    )
    fb.condBr(ir.Value.local(noHook), excsucc, exchook)

    fb.startBlock(exchook)
    fb.call(
      types.function(
        types.void,
        new ir.TypeIds(Array(codegen.gcPtrType.raw)),
        varargs = false
      ),
      ir.Value.local(hook),
      excArg
    )
    codegen.dbgLocation(pos, scopeId)
    fb.br(excsucc)
  }

  /** `scala.scalanative.runtime.Throwable.onCatchHandler`, exported to C: the
   *  hook of the exception, or null.
   */
  private val OnCatchHandlerName: nir.Global.Member =
    nir.Global
      .Top("scala.scalanative.runtime.Throwable$")
      .member(nir.Sig.Extern("scalanative_Throwable_onCatchHandler"))
}
