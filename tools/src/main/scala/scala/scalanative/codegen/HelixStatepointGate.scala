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

/** Isolated gating helper for Helix GC precise-statepoint optimizations.
 *
 *  == Mode-selector semantics ==
 *  `isDirectStatepointEnv` / `isPreciseStatepointMode` check
 *  `GC_HELIX_POST_OPT_SP`. A truthy value (`"1"` or case-insensitive `"true"`,
 *  after `.trim`) enables precise-statepoint mode when Helix GC barriers are
 *  active.
 *
 *  == `GCHelixPinRefReg` elision safety invariant ==
 *  In default conservative stack-scanning mode, Helix inspects 64-bit pointer
 *  words in stack slots and callee-saved registers. For 32-bit compressed
 *  references, `GCHelixPinRefReg` prevents LLVM from:
 *    - sinking a decode (`uint32_t -> ptr`) past a GC safepoint, or
 *    - hoisting/CSE-ing an encode (`ptr -> uint32_t`) across a GC safepoint
 *      while killing the 64-bit base pointer register.
 *
 *  In precise-statepoint mode, live GC base pointers are tracked explicitly
 *  via `gc.statepoint` / `gc.relocate` in `addrspace(1)` and recorded in
 *  `ReferenceMap`.
 *
 *  **Critical `REFMAP_FLAG_NARROW_SLOTS` prerequisite**:
 *  Removing `GCHelixPinRefReg` allows LLVM to keep only a 32-bit compressed
 *  index (`i32`) live across a safepoint and recompute
 *  `heapDecodeBase + (zext(enc) << shift)` afterwards. That is sound ONLY if:
 *    1. Every compressed value live across a safepoint is derived from a live
 *       64-bit `addrspace(1)` base pointer already present in the statepoint's
 *       GC bundle (e.g., reloaded from its owning object field after relocation),
 *       OR
 *    2. The stack map emitter/walker records narrow 32-bit slots using
 *       `REFMAP_FLAG_NARROW_SLOTS (0x01)`. Note that in `ReferenceMap.h`,
 *       `REFMAP_FLAG_NARROW_SLOTS` is mutually exclusive with
 *       `REFMAP_FLAG_HAS_REG_ROOTS (0x02)` and `REFMAP_FLAG_HAS_DERIVED (0x04)`,
 *       so a single `ReferenceMap` entry cannot mix narrow slots with register
 *       roots or derived-pointer entries.
 *
 *  Precise-statepoint mode meets the first condition, with the late helpers
 *  below. The second is an alternative design that nothing uses:
 *  `REFMAP_FLAG_NARROW_SLOTS` is NOT emitted/enforced by the LLVM statepoint
 *  plugin or GC runtime, so `narrowSlotsSupported` defaults to `false`
 *  (strictly fail-closed). Even when `GC_HELIX_ELIDE_PIN_REF_REG=1` is set in
 *  precise-statepoint mode, `shouldElidePinRefReg` returns `false` until a
 *  caller explicitly supplies `narrowSlotsSupported = true`. That it is
 *  `false` does not mean that compressed references are pinned or missed.
 *
 *  == Late compressed-reference helpers ==
 *  `useLateCompressedRefs` is how precise-statepoint mode covers compressed
 *  references, in every such build unless `GC_HELIX_LATE_COMPRESSED_REFS=0`.
 *  It removes the same pins without narrow slots. Each boundary that would be
 *  pinned becomes a call to a `noinline` helper defined in the same module
 *  (`"helix-late-decode"` / `"helix-late-encode"`), which the optimizer cannot
 *  split into a 32-bit half and a 64-bit half. Before it rewrites statepoints,
 *  `HelixStatepointPlugin` moves every helper call that ended up on the wrong
 *  side of a safepoint, rejects what it cannot move, and inlines the helpers.
 *  No compressed `i32` is then live across a safepoint, so prerequisite 1
 *  above holds by construction and the stack map format is unchanged.
 */
private[scalanative] object HelixStatepointGate {

  /** Shared truthy parser for Helix env flags (`"1"` or case-insensitive
   *  `"true"`, after `.trim`).
   */
  private[codegen] def isTruthy(raw: Option[String]): Boolean =
    raw.exists { s =>
      val v = s.trim
      v == "1" || v.equalsIgnoreCase("true")
    }

  /** Returns `true` when `GC_HELIX_POST_OPT_SP` is truthy. */
  def isDirectStatepointEnv(
      env: String => Option[String] = sys.env.get
  ): Boolean =
    isTruthy(env("GC_HELIX_POST_OPT_SP"))

  /** Returns `true` when Helix GC is running in precise statepoint mode
   *  (`useHelixGCBarriers && GC_HELIX_POST_OPT_SP`).
   */
  def isPreciseStatepointMode(
      useHelixGCBarriers: Boolean,
      env: String => Option[String] = sys.env.get
  ): Boolean =
    useHelixGCBarriers && isDirectStatepointEnv(env)

  def isPreciseStatepointMode(meta: Metadata): Boolean =
    isPreciseStatepointMode(meta.platform.useHelixGCBarriers, sys.env.get)

  /** Returns `true` iff `GCHelixPinRefReg` should be skipped at compressed-ref
   *  decode/encode boundaries to free 64-bit registers and unlock cross-block
   *  LLVM optimizations.
   *
   *  Strictly fail-closed: returns `false` unless ALL four hold:
   *  `narrowSlotsSupported == true`, `useHelixGCBarriers == true`,
   *  precise-statepoint mode is active, and `GC_HELIX_ELIDE_PIN_REF_REG` is
   *  truthy.
   */
  def shouldElidePinRefReg(
      useHelixGCBarriers: Boolean,
      env: String => Option[String] = sys.env.get,
      narrowSlotsSupported: Boolean = false
  ): Boolean =
    narrowSlotsSupported &&
      isPreciseStatepointMode(useHelixGCBarriers, env) &&
      isTruthy(env("GC_HELIX_ELIDE_PIN_REF_REG"))

  def shouldElidePinRefReg(meta: Metadata): Boolean =
    shouldElidePinRefReg(
      meta.platform.useHelixGCBarriers,
      sys.env.get,
      narrowSlotsSupported = false
    )

  /** Returns `true` iff compressed-ref decode/encode boundaries that would be
   *  pinned are emitted as calls to late helpers instead (see above).
   *
   *  Requires Helix barriers and precise-statepoint mode, since the helpers
   *  only exist for `HelixStatepointPlugin` to lower. There it is on, with and
   *  without link-time optimization, unless `GC_HELIX_LATE_COMPRESSED_REFS=0`
   *  (or `false`), which keeps every pin.
   */
  def useLateCompressedRefs(
      useHelixGCBarriers: Boolean,
      env: String => Option[String]
  ): Boolean =
    isPreciseStatepointMode(useHelixGCBarriers, env) &&
      !env("GC_HELIX_LATE_COMPRESSED_REFS")
        .map(_.trim.toLowerCase)
        .exists(v => v == "0" || v == "false")

  def useLateCompressedRefs(meta: Metadata): Boolean =
    meta.usesCompressedRefs &&
      useLateCompressedRefs(meta.platform.useHelixGCBarriers, sys.env.get)

  /** Returns `true` iff methods lose the poll at their entry where other polls
   *  suffice, see [[HelixEntryPolls]]. On in precise-statepoint mode unless
   *  `GC_HELIX_PRUNE_ENTRY_POLLS=0` (or `false`).
   */
  def pruneEntryPolls(
      useHelixGCBarriers: Boolean,
      env: String => Option[String]
  ): Boolean =
    isPreciseStatepointMode(useHelixGCBarriers, env) &&
      !env("GC_HELIX_PRUNE_ENTRY_POLLS")
        .map(_.trim.toLowerCase)
        .exists(v => v == "0" || v == "false")

  /** Returns `true` iff fields that no longer change are read once where
   *  possible, see [[FrozenFields]]. On in precise-statepoint mode unless
   *  `GC_HELIX_REUSE_FROZEN_FIELDS=0` (or `false`). In the other mode, each
   *  reference that a method holds for longer keeps an object from moving.
   */
  def reuseFrozenFields(
      useHelixGCBarriers: Boolean,
      env: String => Option[String]
  ): Boolean =
    isPreciseStatepointMode(useHelixGCBarriers, env) &&
      !env("GC_HELIX_REUSE_FROZEN_FIELDS")
        .map(_.trim.toLowerCase)
        .exists(v => v == "0" || v == "false")

  /** Returns `true` iff a lambda that captures references may be allocated in
   *  the frame of the method creating it.
   *
   *  The collector learns of the references in such a lambda from a root frame
   *  that the method links into a list of its thread and unlinks before it
   *  returns or throws. An exception thrown by a callee leaves the method
   *  without unlinking, and so does a continuation that moves to another stack.
   *  The frame then stays in the list while its memory is reused, and in
   *  precise-statepoint mode, where the collector walks that list, the next
   *  collection reads whatever is there. Until the stack map of a statepoint
   *  describes these slots, such lambdas go to the heap in that mode. Lambdas
   *  that capture no reference need no root frame and stay on the stack.
   */
  def stackLambdasMayCaptureRefs(
      useHelixGCBarriers: Boolean,
      env: String => Option[String] = sys.env.get
  ): Boolean =
    !isPreciseStatepointMode(useHelixGCBarriers, env)

  def stackLambdasMayCaptureRefs(meta: Metadata): Boolean =
    stackLambdasMayCaptureRefs(meta.platform.useHelixGCBarriers, sys.env.get)

  /** The word of the Helix runtime that `scalanative_GC_yield` reads: non-zero
   *  while the collector wants mutator threads to stop or to hand over what
   *  they recorded for it. It has to be the word the function itself tests, or
   *  threads in loops without calls never answer.
   */
  final val PollFlagSymbol = "scalanative_GC_helix_safepoint_action"

  /** String attribute that names `PollFlagSymbol` on the declaration of the
   *  poll, for `HelixStatepointPlugin`.
   */
  final val PollFlagAttr = "helix-poll-flag"

  /** String attribute with the width of `PollFlagSymbol` in bits. */
  final val PollFlagBitsAttr = "helix-poll-flag-bits"
  final val PollFlagBits = "32"

  /** Returns `true` iff the declaration of `scalanative_GC_yield` names the
   *  flag the poll reads. `HelixStatepointPlugin` then turns each poll that is
   *  left after the optimizer into a load and a test of the flag, and keeps
   *  the call, the statepoint and its spills on a cold path.
   *
   *  On by default in precise-statepoint mode for optimized builds. A build
   *  that LLVM does not optimize gives every value its own stack slot, and
   *  the values merged after the cold path grow the frame of a small function
   *  by about a quarter (208 to 256 bytes for a three-argument recursive
   *  method on x86-64), which deep recursion on a fixed-size stack cannot
   *  afford, so there every poll stays a call by default.
   *  `GC_HELIX_INLINE_POLLS=0` (or `false`) keeps every poll a call;
   *  `GC_HELIX_INLINE_POLLS=1` (or `true`) expands them in any build.
   */
  def useInlinePolls(
      useHelixGCBarriers: Boolean,
      optimizedBuild: Boolean,
      env: String => Option[String]
  ): Boolean =
    isPreciseStatepointMode(useHelixGCBarriers, env) &&
      (env("GC_HELIX_INLINE_POLLS").map(_.trim.toLowerCase) match {
        case Some("0") | Some("false") => false
        case Some("1") | Some("true")  => true
        case _                         => optimizedBuild
      })

  def useInlinePolls(meta: Metadata): Boolean =
    useInlinePolls(
      meta.platform.useHelixGCBarriers,
      optimizedBuild = meta.config.mode != build.Mode.debug,
      sys.env.get
    )

  /** The variable of the Helix runtime that holds the current thread: one for
   *  each thread with multithreading, a plain variable without.
   */
  final val AllocThreadSymbol = "currentMutatorThread_storage"

  /** String attribute that names `AllocThreadSymbol` on the declaration of
   *  `scalanative_GC_alloc_small` and `scalanative_GC_alloc_array`, for
   *  `HelixStatepointPlugin`.
   */
  final val AllocThreadAttr = "helix-alloc-thread"

  /** String attribute that tells which kind of variable `AllocThreadSymbol` is,
   *  see `allocThreadKind`.
   */
  final val AllocThreadKindAttr = "helix-alloc-thread-kind"

  /** String attribute that names the symbol class references are relative to. */
  final val AllocClassBaseAttr = "helix-alloc-class-base"

  /** String attribute that names the class of `BlobArray`, whose instances never
   *  go to the buffer of the thread, on the declaration of
   *  `scalanative_GC_alloc_array`.
   */
  final val AllocPinnedClassAttr = "helix-alloc-pinned-class"

  /** String attribute that says what the runtime rounds the size of an object
   *  up to, on the declarations of `scalanative_GC_alloc_small` and
   *  `scalanative_GC_alloc_array`. It is more than 8 bytes with compressed
   *  references that reach a larger heap.
   */
  final val AllocAlignmentAttr = "helix-alloc-alignment"

  /** String attribute that names the classes of arrays without references,
   *  with a comma in between, on the declaration of
   *  `scalanative_GC_alloc_array`, see `AllocLeafBytesAttr`.
   */
  final val AllocLeafClassesAttr = "helix-alloc-leaf-classes"

  /** String attribute that gives the size from which on the runtime keeps the
   *  arrays of `AllocLeafClassesAttr` apart from other objects, on the
   *  declaration of `scalanative_GC_alloc_array`. The plugin leaves those to
   *  the runtime.
   */
  final val AllocLeafBytesAttr = "helix-alloc-leaf-bytes"

  /** The classes for `AllocLeafClassesAttr`, in a fixed order. Instances of
   *  `BlobArray` never go to the buffer of the thread anyway.
   */
  val leafArrayClasses: Seq[nir.Global.Top] =
    nir.Type.typeToArray.values.filterNot(_ == nir.Rt.ObjectArray.name).toSeq
      .sortBy(_.id)

  /** String attribute on the declarations of `scalanative_GC_alloc_small` and
   *  `scalanative_GC_alloc_array` in programs that can resume a continuation
   *  more than once. A call may then return again, to an object whose fields
   *  are written already, so the plugin keeps the barrier in front of the first
   *  write of a new object.
   */
  final val AllocCodeRunsAgainAttr = "helix-code-runs-again"

  def allocThreadKind(isMultithreadingEnabled: Boolean): String =
    if (isMultithreadingEnabled) "tls" else "global"

  /** Returns `true` iff the declarations of `scalanative_GC_alloc_small` and
   *  `scalanative_GC_alloc_array` tell `HelixStatepointPlugin` how to take a
   *  small object out of the buffer of the current thread. Allocations then
   *  only make the call, which is a safepoint, when the buffer has no room;
   *  otherwise nothing is spilled around them. `Lower` allocates arrays with
   *  that call, instead of through the companion of the array class.
   *
   *  The plugin does it for the targets whose thread register it knows and
   *  leaves the call elsewhere. It writes a compact header, so other layouts
   *  keep the call as well. The address of a thread-local is a constant offset
   *  only in an executable, and a library may end up in a shared object, so
   *  only applications qualify. Builds with link-time optimization reach the
   *  thread-locals of the runtime through functions and keep the call.
   *
   *  On by default in precise-statepoint mode for builds that are optimized
   *  for speed: the code is about 6% larger, and in a build that LLVM does not
   *  optimize so are the frames, see `useInlinePolls`.
   *  `GC_HELIX_INLINE_ALLOC=0` (or `false`) keeps every allocation a call;
   *  `GC_HELIX_INLINE_ALLOC=1` (or `true`) expands them in debug builds too.
   */
  def useInlineAllocs(
      useHelixGCBarriers: Boolean,
      layoutSupported: Boolean,
      optimizedForSpeed: Boolean,
      env: String => Option[String]
  ): Boolean =
    layoutSupported && isPreciseStatepointMode(useHelixGCBarriers, env) &&
      (env("GC_HELIX_INLINE_ALLOC").map(_.trim.toLowerCase) match {
        case Some("0") | Some("false") => false
        case Some("1") | Some("true")  => true
        case _                         => optimizedForSpeed
      })

  def useInlineAllocs(meta: Metadata): Boolean =
    useInlineAllocs(
      meta.platform.useHelixGCBarriers,
      layoutSupported = meta.usesCompactHeaders &&
        meta.config.buildTarget == build.BuildTarget.application &&
        meta.config.lto == build.LTO.none,
      optimizedForSpeed = meta.config.mode != build.Mode.debug &&
        meta.config.mode != build.Mode.releaseSize,
      sys.env.get
    )

  /** Name of the module flag that has `HelixStatepointPlugin` write stack maps
   *  in the format that the Helix runtime uses in place, see
   *  `HelixStackMapPrinter.h`, instead of the one of LLVM.
   */
  final val StackMapsFlag = "helix-stack-maps"

  /** On in precise-statepoint mode unless `GC_HELIX_COMPACT_STACK_MAPS=0` (or
   *  `false`). Targets without ELF keep the format of LLVM either way. So do
   *  builds with `GC_HELIX_STACKFRAME`, whose second reader knows no other.
   */
  def useCompactStackMaps(
      useHelixGCBarriers: Boolean,
      env: String => Option[String]
  ): Boolean =
    isPreciseStatepointMode(useHelixGCBarriers, env) &&
      !isTruthy(env("GC_HELIX_STACKFRAME")) &&
      !env("GC_HELIX_COMPACT_STACK_MAPS")
        .map(_.trim.toLowerCase)
        .exists(v => v == "0" || v == "false")

  def useCompactStackMaps(meta: Metadata): Boolean =
    useCompactStackMaps(meta.platform.useHelixGCBarriers, sys.env.get)
}
