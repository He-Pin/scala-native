// scalafmt: { maxColumn = 120 }
package scala.scalanative
package codegen

import scala.collection.mutable

import scala.scalanative.build.{Discover, GC, Mode, NativeConfig}
import scala.scalanative.linker.{ClassRef, ReachabilityAnalysis}
import scala.scalanative.nir.ControlFlow.{Block, Graph}

/** Bump allocation of Immix, Commix, and Helix generated inline.
 *    - Immix/Commix: the mutator thread starts with its allocator, and object
 *      metadata is a byte at `address / 16` from `objectMetaBase` (checked by
 *      `gc/immix_commix/AllocationFastPath.h`).
 *    - Helix: `helixCurrentTlab_storage` points to the current thread's
 *      `HelixAllocBuffer` (or `helixEmptyTlabSentinel` where `cursor == limit
 *      == 0` when unattached). TLAB slices are pre-zeroed and anchor-marked in
 *      `allocBitmap` on refill, so the inline fast path needs zero bitmap RMWs
 *      (checked by `gc/helix/HelixAllocationFastPath.h`).
 */
private[scalanative] object AllocationFastPath {
  val CurrentMutatorThreadName = Extern("currentMutatorThread")
  private val CurrentMutatorThread = nir.Val.Global(CurrentMutatorThreadName, nir.Type.Ptr)

  val HelixCurrentTlabName = Extern("helixCurrentTlab_storage")
  private val HelixCurrentTlab = nir.Val.Global(HelixCurrentTlabName, nir.Type.Ptr)

  // The address of a thread-local, LLVM hoists it like a load of a constant
  val ThreadLocalAddressName = Extern("llvm.threadlocal.address.p0")
  private val ThreadLocalAddress = nir.Val.Global(ThreadLocalAddressName, nir.Type.Ptr)
  private val ThreadLocalAddressSig = nir.Type.Function(Seq(nir.Type.Ptr), nir.Type.Ptr)

  // As the C fast path, prefetch the memory after the object
  private val PrefetchName = Extern("llvm.prefetch.p0")
  private val Prefetch = nir.Val.Global(PrefetchName, nir.Type.Ptr)
  private val PrefetchSig =
    nir.Type.Function(Seq(nir.Type.Ptr, nir.Type.Int, nir.Type.Int, nir.Type.Int), nir.Type.Unit)

  // The fast path is likely, as UNLIKELY marks the slow one in C
  private val ExpectName = Extern("llvm.expect.i1")
  private[codegen] val Expect = nir.Val.Global(ExpectName, nir.Type.Ptr)
  private[codegen] val ExpectSig = nir.Type.Function(Seq(nir.Type.Bool, nir.Type.Bool), nir.Type.Bool)

  private final val AllocatorOffset = 0
  private final val ObjectMetaBaseOffset = 0
  private final val CursorOffset = 8
  private final val LimitOffset = 16
  private final val AlignmentShift = 4
  private final val Alignment = 1 << AlignmentShift
  private final val Allocated = 2
  private final val PrefetchDistance = 36 * 8
  private final val MaxSize = Lower.LARGE_OBJECT_MIN_SIZE

  private final val HelixCursorOffset = 0
  private final val HelixLimitOffset = 8
  // Must stay in sync with `HELIX_YOUNG_LEAF_MIN_BYTES` in `HelixConstants.h`.
  private[codegen] final val HelixYoungLeafMinBytes = 512

  private final val CDefine = "SCALANATIVE_INLINE_ALLOC"
  private final val HelixCDefine = "SCALANATIVE_HELIX_INLINE_ALLOC"

  /** What the generated code relies on, the GC checks each value */
  private val layout = Seq(
    "MUTATOR_THREAD_ALLOCATOR" -> AllocatorOffset,
    "ALLOCATOR_OBJECT_META_BASE" -> ObjectMetaBaseOffset,
    "ALLOCATOR_CURSOR" -> CursorOffset,
    "ALLOCATOR_LIMIT" -> LimitOffset,
    "ALIGNMENT" -> Alignment,
    "OBJECT_ALLOCATED" -> Allocated,
    "MAX_SIZE" -> MaxSize
  )

  private[codegen] def helixAlignment(config: NativeConfig): Int =
    CompressedReferences
      .shiftFor(config)
      .map(s => math.max(8, 1 << s))
      .getOrElse(8)

  private def helixLayout(config: NativeConfig): Seq[(String, Int)] = Seq(
    "CURSOR" -> HelixCursorOffset,
    "LIMIT" -> HelixLimitOffset,
    "ALIGNMENT" -> helixAlignment(config),
    "MAX_SIZE" -> MaxSize
  )

  /** release-fast and release-full builds with Immix, Commix, or Helix on 64-bit targets, unless the GC checks its
   *  allocations (release-size keeps the call: the fast path adds code to each allocation). Programs that suspend
   *  continuations with multithreading keep the call: a resumed frame can run on another thread than the one it read
   *  the thread-local from.
   *
   *  Helix with precise stack roots keeps the call as well: the raw cursor would be a root without an object. There
   *  `HelixStatepointPlugin` expands the calls after LLVM optimized the code, see `HelixStatepointGate.useInlineAllocs`.
   */
  def isUsed(config: NativeConfig, analysis: ReachabilityAnalysis.Result): Boolean = {
    def threadLocalIsSafe =
      !config.multithreadingSupport ||
        !analysis.usesContinuations && Discover.features.threadLocalAddress(config).isAvailable
    (config.gc == GC.Immix || config.gc == GC.Commix || config.gc == GC.Helix) &&
      !(config.gc == GC.Helix && HelixStatepointGate.isPreciseStatepointMode(useHelixGCBarriers = true)) &&
      !config.is32BitPlatform &&
      (config.mode == Mode.ReleaseFast || config.mode == Mode.ReleaseFull) &&
      !assertsAllocations(config.compileOptions ++ config.cOptions) &&
      threadLocalIsSafe
  }

  // -DGC_ASSERTIONS[=value], also split as -D GC_ASSERTIONS
  private def assertsAllocations(options: Seq[String]): Boolean = {
    def isAssertions(define: String) = define == "GC_ASSERTIONS" || define.startsWith("GC_ASSERTIONS=")
    options.exists(o => o.startsWith("-D") && isAssertions(o.drop(2))) ||
      options.zip(options.drop(1)).exists { case (flag, define) => flag == "-D" && isAssertions(define) }
  }

  def compileOptions(config: NativeConfig, analysis: ReachabilityAnalysis.Result): Seq[String] =
    if (!isUsed(config, analysis)) Nil
    else if (config.gc == GC.Helix)
      s"-D$HelixCDefine" +: helixLayout(config).map { case (name, value) => s"-D${HelixCDefine}_$name=$value" }
    else
      s"-D$CDefine" +: layout.map { case (name, value) => s"-D${CDefine}_$name=$value" }

  /** Declarations of what the fast path uses */
  def injects(implicit meta: Metadata): Seq[nir.Defn] = {
    implicit val pos: nir.SourcePosition = nir.SourcePosition.NoPosition
    val extern = nir.Attrs.None.withIsExtern(true)
    val threadLocalAddress =
      if (meta.platform.isMultithreadingEnabled)
        Seq(nir.Defn.Declare(extern, ThreadLocalAddressName, ThreadLocalAddressSig))
      else Nil
    val tlabGlobal =
      if (meta.platform.useHelixGCBarriers) HelixCurrentTlabName
      else CurrentMutatorThreadName
    Seq(
      nir.Defn.Var(extern, tlabGlobal, nir.Type.Ptr, nir.Val.Null),
      nir.Defn.Declare(extern, PrefetchName, PrefetchSig),
      nir.Defn.Declare(extern, ExpectName, ExpectSig)
    ) ++ threadLocalAddress
  }

  private val none = nir.Next.None

  private[codegen] def isLazyInitSig(sig: nir.Sig): Boolean =
    sig.unmangled match {
      case nir.Sig.Method(id, _, _) =>
        id.contains("$lzyINIT") || id.contains("$lzycompute")
      case _ => false
    }

  private def isLazyRetryBlock(b: Block): Boolean =
    b.insts.exists {
      case nir.Inst.Let(_, op, _) =>
        op match {
          case _: nir.Op.CmpXchg | _: nir.Op.AtomicLoad | _: nir.Op.AtomicStore | _: nir.Op.AtomicUpdate =>
            true
          case nir.Op.Load(_, _, Some(ord), _, _) if ord != nir.MemoryOrder.Unordered =>
            true
          case nir.Op.Store(_, _, _, Some(ord), _, _) if ord != nir.MemoryOrder.Unordered =>
            true
          case nir.Op.Is(nir.Type.Ref(n, _, _), _) =>
            n.id.startsWith("scala.runtime.LazyVals$") ||
              n.id.startsWith("scala.scalanative.runtime.LazyVals$")
          case nir.Op.Classalloc(n, _) =>
            n.id.startsWith("scala.runtime.LazyVals$") ||
              n.id.startsWith("scala.scalanative.runtime.LazyVals$")
          case nir.Op.Call(_, nir.Val.Global(g, _), _) =>
            val top = g.top.id
            top.startsWith("scala.scalanative.runtime.LazyVals") ||
              top.startsWith("scala.runtime.LazyVals") ||
              top == "java.util.concurrent.locks.LockSupport" ||
              (g match {
                case nir.Global.Member(_, sig) =>
                  sig.unmangled match {
                    case nir.Sig.Extern(nm) =>
                      nm.startsWith("scalanative_atomic_") ||
                        nm.startsWith("scalanative_GC_helix_atomic_") ||
                        nm.startsWith("scalanative_lazyval_")
                    case _ => false
                  }
                case _ => false
              })
          case _ => false
        }
      case _ => false
    }

  /** Computes loop-member blocks that should stay hot inside a method. For Scala 3 `$lzyINIT*` / Scala 2 `$lzycompute`
   *  one-shot initializers, strips back-edges targeting compiler-synthesized CAS/wait retry loop headers (including
   *  inlined `LazyVals` / `Waiting` spin-wait loops) so the one-shot `<rhs>` body stays cold while any genuine nested
   *  user computation loop inside `<rhs>` remains hot.
   */
  private[codegen] def computeHotLoopBlocks(
      defn: nir.Defn.Define,
      graph: Graph
  ): collection.Set[Block] = {
    var curLoops = util.Cycles.members(graph.all.iterator)(_.outEdges.iterator.map(_.to))
    if (!isLazyInitSig(defn.name.sig) || curLoops.isEmpty) return curLoops

    val strippedHeaders = mutable.HashSet.empty[Block]
    var changed = true
    while (changed && curLoops.nonEmpty) {
      changed = false
      // Find outermost loop entry headers reachable from `graph.entry` without
      // traversing into any earlier active loop block or stripped back-edge.
      val outerHeaders = mutable.HashSet.empty[Block]
      val visited = mutable.HashSet.empty[Block]
      val queue = mutable.Queue.empty[Block]
      visited += graph.entry
      queue.enqueue(graph.entry)
      while (queue.nonEmpty) {
        val cur = queue.dequeue()
        if (curLoops.contains(cur)) {
          outerHeaders += cur
        } else {
          cur.outEdges.foreach { e =>
            if (!e.next.isInstanceOf[nir.Next.Unwind] &&
                !strippedHeaders.contains(e.to) &&
                visited.add(e.to)) {
              queue.enqueue(e.to)
            }
          }
        }
      }
      val newRetryHeaders = outerHeaders.filter { h =>
        !strippedHeaders.contains(h) && (
          isLazyRetryBlock(h) ||
          h.outEdges.exists { e =>
            !e.next.isInstanceOf[nir.Next.Unwind] && curLoops.contains(e.to) && (
              isLazyRetryBlock(e.to) ||
              e.to.outEdges.exists(e2 =>
                !e2.next.isInstanceOf[nir.Next.Unwind] &&
                  curLoops.contains(e2.to) &&
                  isLazyRetryBlock(e2.to)
              )
            )
          }
        )
      }
      if (newRetryHeaders.nonEmpty) {
        strippedHeaders ++= newRetryHeaders
        curLoops = util.Cycles.members(graph.all.iterator)(b =>
          b.outEdges.iterator.map(_.to).filterNot(strippedHeaders.contains)
        )
        changed = true
      }
    }
    curLoops
  }

  /** Blocks of a method where an allocation keeps the call, as speed does not pay for the size of the fast path:
   *    - all paths from the block end with a throw, most allocate the exception and its message
   *    - the block runs once: initialization of a module, class, lazy val, or cold outlined slow path, outside of loops
   */
  final class ColdBlocks(defn: nir.Defn.Define, graph: Graph)(implicit analysis: ReachabilityAnalysis.Result) {
    def contains(block: Block): Boolean = neverReturns.contains(block) || (isInitializer && !inLoops.contains(block))

    private def isUnwind(edge: nir.ControlFlow.Edge) = edge.next.isInstanceOf[nir.Next.Unwind]

    // Computed for methods that allocate only
    private lazy val neverReturns: collection.Set[Block] = {
      val found = mutable.HashSet.empty[Block]
      var todo = graph.all
        .filter(_.insts.last match {
          case _: nir.Inst.Throw | _: nir.Inst.Unreachable => true
          case _                                           => false
        })
        .toList
      found ++= todo
      while (todo.nonEmpty) {
        val block = todo.head
        todo = todo.tail
        block.inEdges.foreach { edge =>
          val pred = edge.from
          if (!isUnwind(edge) && !found(pred) && pred.outEdges.forall(e => isUnwind(e) || found(e.to))) {
            found += pred
            todo ::= pred
          }
        }
      }
      found
    }

    private lazy val isInitializer = defn.name match {
      case nir.Global.Member(ClassRef(cls), sig) =>
        sig.isClinit || (cls.isModule && sig.isCtor) ||
          AllocationFastPath.isLazyInitSig(sig) ||
          HelixColdOutliner.isColdOutlinedName(defn.name)
      case nir.Global.Member(_, sig) =>
        AllocationFastPath.isLazyInitSig(sig) ||
          HelixColdOutliner.isColdOutlinedName(defn.name)
    }

    private lazy val inLoops = AllocationFastPath.computeHotLoopBlocks(defn, graph)
  }

  /** Binds `n` to `bytes` of zeroed memory from the allocator of the current mutator thread, `init` writes the header.
   *  A size that does not fit or is large calls `slowPath`.
   */
  def genAlloc(
      buf: nir.InstructionBuilder,
      fresh: nir.Fresh,
      n: nir.Local,
      ty: nir.Type.RefKind,
      bytes: nir.Val,
      slowPath: nir.Op,
      unwind: nir.Next
  )(init: nir.Val => Unit)(implicit meta: Metadata, srcPosition: nir.SourcePosition, scopeId: nir.ScopeId): Unit =
    genAllocWithSlow(buf, fresh, n, ty, bytes, None, unwind)(buf.let(slowPath, unwind))(init)

  def genAllocWithSlow(
      buf: nir.InstructionBuilder,
      fresh: nir.Fresh,
      n: nir.Local,
      ty: nir.Type.RefKind,
      bytes: nir.Val,
      precomputedSmall: Option[nir.Val],
      unwind: nir.Next
  )(genSlow: => nir.Val)(init: nir.Val => Unit)(implicit
      meta: Metadata,
      srcPosition: nir.SourcePosition,
      scopeId: nir.ScopeId
  ): Unit = {
    def field(base: nir.Val, offset: Long) =
      if (offset == 0) base else buf.elem(nir.Type.Byte, base, Seq(nir.Val.Long(offset)), none)

    val isHelix = meta.platform.useHelixGCBarriers
    val alignment: Long =
      if (isHelix) helixAlignment(meta.config).toLong
      else Alignment.toLong

    def bump(size: nir.Val, small: nir.Val): Unit = {
      val fastL, slowL, joinL = fresh()
      if (isHelix) {
        // PITFALL: `helixCurrentTlab_storage` is a pointer to `self->tlab` (or
        // `&helixEmptyTlabSentinel` with cursor == limit == 0 when unattached).
        // Atomic monotonic loads prevent LLVM from hoisting cursor/limit across
        // STW safepoints (which retire TLABs to 0/0) and avoid load-pair
        // store-forwarding stalls against the previous cursor store.
        val tlabAddr =
          if (meta.platform.isMultithreadingEnabled)
            buf.call(ThreadLocalAddressSig, ThreadLocalAddress, Seq(HelixCurrentTlab), none)
          else HelixCurrentTlab
        val tlab = buf.load(nir.Type.Ptr, tlabAddr, none)
        val cursorField = field(tlab, HelixCursorOffset)
        val start = buf.load(nir.Type.Ptr, cursorField, none, Some(nir.MemoryOrder.Monotonic))
        val limit = buf.load(nir.Type.Ptr, field(tlab, HelixLimitOffset), none, Some(nir.MemoryOrder.Monotonic))
        val end = buf.elem(nir.Type.Byte, start, Seq(size), none)
        val inLimit = buf.comp(nir.Comp.Ule, nir.Type.Ptr, end, limit, none)
        val fits = if (small == nir.Val.True) inLimit else buf.bin(nir.Bin.And, nir.Type.Bool, small, inLimit, none)
        val likely = buf.call(ExpectSig, Expect, Seq(fits, nir.Val.True), none)
        buf.branch(likely, nir.Next(fastL), nir.Next(slowL))

        buf.label(fastL)
        // Atomic monotonic store matches HelixGC.c's relaxed atomic cursor store
        // so concurrent heap-metric readers stay TSan-clean at zero extra cost.
        buf.store(nir.Type.Ptr, cursorField, end, none, Some(nir.MemoryOrder.Monotonic))
        // Prefetch ahead (288B = 36 words, matching HelixGC.c); zero allocBitmap RMWs.
        val ahead = field(start, PrefetchDistance)
        buf.call(PrefetchSig, Prefetch, Seq(ahead, nir.Val.Int(0), nir.Val.Int(3), nir.Val.Int(1)), none)
        init(start)
        buf.jump(joinL, Seq(buf.conv(nir.Conv.Bitcast, ty, start, none)))
      } else {
        val mutatorThread =
          if (meta.platform.isMultithreadingEnabled)
            buf.call(ThreadLocalAddressSig, ThreadLocalAddress, Seq(CurrentMutatorThread), none)
          else CurrentMutatorThread
        val allocator = buf.load(nir.Type.Ptr, field(mutatorThread, AllocatorOffset), none)
        val cursorField = field(allocator, CursorOffset)
        /* The collector clears the allocator of a thread stopped at a safepoint poll, which LLVM sees as touching no
         * memory: atomic loads keep it from reusing a cursor or limit read before the poll. They also keep it from
         * loading both as a pair, which would overlap the store of the previous allocation and wait for it.
         */
        val start = buf.load(nir.Type.Ptr, cursorField, none, Some(nir.MemoryOrder.Monotonic))
        val limit = buf.load(nir.Type.Ptr, field(allocator, LimitOffset), none, Some(nir.MemoryOrder.Monotonic))
        // Without a block both are null, no size fits
        val end = buf.elem(nir.Type.Byte, start, Seq(size), none)
        val inLimit = buf.comp(nir.Comp.Ule, nir.Type.Ptr, end, limit, none)
        val fits = if (small == nir.Val.True) inLimit else buf.bin(nir.Bin.And, nir.Type.Bool, small, inLimit, none)
        val likely = buf.call(ExpectSig, Expect, Seq(fits, nir.Val.True), none)
        buf.branch(likely, nir.Next(fastL), nir.Next(slowL))

        buf.label(fastL)
        buf.store(nir.Type.Ptr, cursorField, end, none)
        val objectMetaBase = buf.load(nir.Type.Ptr, field(allocator, ObjectMetaBaseOffset), none)
        val address = buf.conv(nir.Conv.Ptrtoint, nir.Type.Long, start, none)
        val index = buf.bin(nir.Bin.Lshr, nir.Type.Long, address, nir.Val.Long(AlignmentShift), none)
        val objectMeta = buf.elem(nir.Type.Byte, objectMetaBase, Seq(index), none)
        buf.store(nir.Type.Byte, objectMeta, nir.Val.Byte(Allocated.toByte), none)
        // Prefetch for reading, high locality, data
        val ahead = field(start, PrefetchDistance)
        buf.call(PrefetchSig, Prefetch, Seq(ahead, nir.Val.Int(0), nir.Val.Int(3), nir.Val.Int(1)), none)
        init(start)
        buf.jump(joinL, Seq(buf.conv(nir.Conv.Bitcast, ty, start, none)))
      }

      buf.label(slowL)
      buf.jump(joinL, Seq(genSlow))
      buf.label(joinL, Seq(nir.Val.Local(n, ty)))
    }

    precomputedSmall match {
      case Some(small) =>
        bump(bytes, small)
      case None =>
        bytes match {
          case nir.Val.Size(bytes) =>
            val size = math.max(alignment, MemoryLayout.align(bytes, alignment))
            if (size < MaxSize) bump(nir.Val.Size(size), nir.Val.True)
            else buf.let(n, nir.Op.Copy(genSlow), none)
          case _ =>
            val unaligned = buf.bin(nir.Bin.Iadd, nir.Type.Size, bytes, nir.Val.Size(alignment - 1), none)
            val size = buf.bin(nir.Bin.And, nir.Type.Size, unaligned, nir.Val.Size(-alignment), none)
            bump(size, buf.comp(nir.Comp.Ult, nir.Type.Size, size, nir.Val.Size(MaxSize), none))
        }
    }
  }
}
