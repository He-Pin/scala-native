package scala.scalanative
package runtime

import scala.scalanative.annotation.alwaysinline
import scalanative.unsafe._

/** The Boehm GC conservative garbage collector
 *
 *  @see
 *    [[http://hboehm.info/gc/gcinterface.html C Interface]]
 */
@extern
object GC {
  // Sizes and lengths are size_t in C, as in the code Lower generates
  @name("scalanative_GC_alloc")
  private[runtime] def alloc(cls: Class[_], size: RawSize): RawPtr = extern
  @name("scalanative_GC_alloc_small")
  private[runtime] def alloc_small(cls: Class[_], size: RawSize): RawPtr =
    extern
  @name("scalanative_GC_alloc_large")
  private[runtime] def alloc_large(cls: Class[_], size: RawSize): RawPtr =
    extern
  // `cls` is the RTTI of an array class
  @name("scalanative_GC_alloc_array")
  private[runtime] def alloc_array(
      cls: RawPtr,
      length: RawSize,
      stride: RawSize
  ): RawPtr = extern

  @name("scalanative_GC_collect")
  private[runtime] def collect(): Unit = extern

  /** Advisory end-of-frame hint for real-time game loops and UI renderers. Call
   *  immediately after rendering a frame with the remaining VSync idle slack in
   *  microseconds (`budgetUs >= 0`). Under Helix GC, keeps `PowerMode.Eco`
   *  interactive hysteresis smooth, shifts proactive concurrent Young/Old GC
   *  into VSync sleep, and drains time-bounded assist slices without mid-frame
   *  stutter. No-op on other collectors.
   */
  @name("scalanative_GC_frame_hint")
  def frameHint(budgetUs: Long): Unit = extern

  private[runtime] type WeakReferencesCollectedCallback = CFuncPtr0[Unit]
  @name("scalanative_GC_set_weak_references_collected_callback")
  private[runtime] def setWeakReferencesCollectedCallback(
      callback: WeakReferencesCollectedCallback
  ): Unit = extern

  @blocking
  @name("scalanative_GC_wait_weak_refs_collected")
  private[runtime] def waitWeakRefsCollected(lastEpoch: Long): Long = extern

  @name("scalanative_GC_notify_weak_refs_collected")
  private[runtime] def notifyWeakRefsCollected(): Unit = extern

  @name("scalanative_GC_init")
  private[runtime] def init(): Unit = extern

  @name("scalanative_GC_get_init_heapsize")
  def getInitHeapSize(): CSize = extern
  @name("scalanative_GC_get_max_heapsize")
  def getMaxHeapSize(): CSize = extern
  @name("scalanative_GC_get_max_direct_memory_size")
  def getMaxDirectMemorySize(): CSize = extern
  @name("scalanative_GC_get_used_heapsize")
  def getUsedHeapSize(): CSize = extern
  // The memory held by the heap for objects, allocated or not
  @name("scalanative_GC_get_total_heapsize")
  def getTotalHeapSize(): CSize = extern
  // The part of the total heap size not taken by objects
  @name("scalanative_GC_get_free_heapsize")
  def getFreeHeapSize(): CSize = extern
  // Both of the above, read at once
  @name("scalanative_GC_get_heap_usage")
  def getHeapUsage(total: Ptr[CSize], free: Ptr[CSize]): Unit = extern
  // The size the heap does not grow beyond, at least the total heap size and
  // the maximal CSize if unlimited
  @name("scalanative_GC_get_heap_limit")
  def getHeapLimit(): CSize = extern

  // The total (cumulative) number of GC runs
  @name("scalanative_GC_stats_collection_total")
  def getStatsCollectionTotal(): CSize = extern
  // The total (cumulative) time in nanos spent on GC runs
  @name("scalanative_GC_stats_collection_duration_total")
  def getStatsCollectionDurationTotal(): CSize = extern

  /** Total STW pauses recorded in the collector's zero-allocation pause ring (0
   *  if the active collector does not expose structured pause snapshots).
   */
  @name("scalanative_GC_get_pause_info_count")
  def getPauseInfoCount(): CSize = extern

  /** Copies a consistent snapshot of the `recentIndex`-th most recent STW pause
   *  relative to the pause count observed during this call (`0` = latest,
   *  within the collector's bounded ring capacity) into `outFields` (`uint64_t`
   *  / 64-bit `Long` slots) without heap allocation: `[0]=seq, [1]=startNs,
   *  [2]=ttspNs, [3]=workNs, [4]=totalNs, [5]=phase,
   *  [6]=flags(bit0=young,bit1=old), [7]=freeBytes, [8]=committedBytes,
   *  [9]=pinnedRegions`. Copies the first `fieldCount` slots when `fieldCount <
   *  10` and zero-fills slots `[10 .. fieldCount)` when `fieldCount > 10`.
   *  Returns `false` if unsupported, out of range, overwritten, or
   *  retry-exhausted.
   */
  @name("scalanative_GC_get_pause_info")
  def getPauseInfo(
      recentIndex: CSize,
      outFields: Ptr[Long],
      fieldCount: CSize
  ): CBool = extern

  /** Queries heap-wide active region counts carrying explicit permanent pins
   *  (`GC.pin`) and scoped transient pins (`GC.pinScoped`), excluding transient
   *  per-cycle conservative or raw-pointer stack roots. Returns `false` on
   *  collectors without region-level pin accounting.
   */
  @name("scalanative_GC_get_explicit_pinned_regions")
  def getExplicitPinnedRegions(
      outPermanentRegions: Ptr[Long],
      outTransientRegions: Ptr[Long]
  ): CBool = extern

  /** Copies cumulative mutator allocation-stall statistics into `outFields` (up
   *  to 8 `Long` slots: `[0]=stallCount, [1]=totalWallNs, [2]=maxWallNs,
   *  [3]=totalCpuNs, [4]=youngWaitNs, [5]=oldWaitNs, [6]=assistNs,
   *  [7]=timeoutCount`). Returns `false` on collectors without allocation-stall
   *  accounting.
   */
  @name("scalanative_GC_get_alloc_stall_summary")
  def getAllocStallSummary(
      outFields: Ptr[Long],
      fieldCount: CSize
  ): CBool = extern

  /** Lock-free memory pressure gauge in permille (`0..1000`) for elastic
   *  application admission control (`0..899` normal/yellow, `900..1000` Redline
   *  at the active heap ceiling; returns `0` on collectors without pressure
   *  telemetry).
   */
  @name("scalanative_GC_get_memory_pressure_permille")
  def getMemoryPressurePermille(): CInt = extern

  /** Reports an off-heap / direct native memory allocation (`deltaBytes > 0`)
   *  or release (`deltaBytes < 0`) to the collector using lock-free saturating
   *  accounting. Designed for off-heap direct buffer pools and cleaner-backed
   *  native handles: under Helix GC, steady-state live pools anchor the
   *  baseline with zero extra collections, while uncollected off-heap growth
   *  proactively schedules concurrent Old GC to trigger weak/cleaner
   *  reclamation. No-op on other collectors.
   */
  @name("scalanative_GC_add_memory_pressure")
  def addMemoryPressure(deltaBytes: Long): Unit = extern

  /** Returns the collector's currently tracked off-heap / direct external
   *  memory pressure in bytes (`0L` on collectors without external pressure
   *  tracking).
   */
  @name("scalanative_GC_get_external_memory_bytes")
  def getExternalMemoryBytes(): Long = extern

  @name("scalanative_GC_set_alloc_deadline_ns")
  def setAllocDeadlineNanos(deadlineMonoNs: CUnsignedLongLong): Unit = extern

  @name("scalanative_GC_get_alloc_deadline_ns")
  def getAllocDeadlineNanos(): CUnsignedLongLong = extern

  @name("scalanative_GC_set_alloc_timeout_ns")
  def setAllocTimeoutNanos(
      timeoutNs: CUnsignedLongLong
  ): CUnsignedLongLong = extern

  @name("scalanative_GC_set_alloc_stall_exempt")
  def setAllocStallExempt(exempt: CBool): Unit = extern

  @name("scalanative_GC_is_alloc_stall_exempt")
  def isAllocStallExempt(): CBool = extern

  @name("scalanative_GC_swap_alloc_deadline_context")
  def swapAllocDeadlineContext(
      packedCtx: CUnsignedLongLong
  ): CUnsignedLongLong = extern

  /** Bitmask flags for [[dumpHeapHprof]] (kept in sync with `GC_HPROF_FLAG_*`
   *  in `ScalaNativeGC.h`).
   */
  object HprofFlags {

    /** Emit primitive arrays with `numElements = 0` for tiny topology-only
     *  snapshots.
     */
    final val OmitPrimitives: CInt = 1

    /** Preserve exact primitive array element counts and shallow/retained sizes
     *  while zero-filling payload bytes (zero PII, highly compressible).
     */
    final val RedactPrimitives: CInt = 2

    /** Run a Full STW collection before taking the heap snapshot so dead
     *  objects are excluded.
     */
    final val LiveOnly: CInt = 4

    /** Emit Helix pin forensics roots (`ROOT_JNI_LOCAL` with
     *  `HELIX_HPROF_THREAD_SERIAL_PERM_PIN` /
     *  `HELIX_HPROF_THREAD_SERIAL_CYCLE_PIN` and `frameNumber = regionId`) so
     *  Eclipse MAT and `scripts/inspect-helix-hprof.py` can attribute retained
     *  memory to pinned regions.
     */
    final val PinRoots: CInt = 8

    /** Allow `GC_HELIX_DUMP_ON_OOM` to capture an HPROF snapshot on
     *  allocation-stall timeout OOMs as well (disabled by default so transient
     *  request shedding never freezes the server).
     */
    final val OnStallTimeout: CInt = 16
  }

  /** Streams a standard HPROF 1.0.2 binary heap snapshot to `path` without
   *  GC-heap allocations (single STW pause by default; when
   *  [[HprofFlags.LiveOnly]] is set, runs a Full STW GC prior to the snapshot
   *  pause). Supported by Helix GC on MMU platforms; returns `false` on
   *  unsupported collectors or NO_MMU builds.
   */
  @name("scalanative_GC_dump_heap_hprof")
  def dumpHeapHprof(path: CString, flags: CInt): CBool = extern

  /** Enables or disables the collector's in-memory Perfetto / Chrome Trace
   *  Event JSON ring buffer (supported by Helix GC on 64-bit POSIX MMU
   *  platforms; returns `false` on other collectors or NO_MMU builds).
   */
  @name("scalanative_GC_set_perfetto_trace_enabled")
  def setPerfettoTraceEnabled(enabled: CBool): CBool = extern

  /** Returns `true` when the collector's in-memory Perfetto Trace Event JSON
   *  ring buffer is currently recording events.
   */
  @name("scalanative_GC_is_perfetto_trace_enabled")
  def isPerfettoTraceEnabled(): CBool = extern

  /** Writes the buffered Perfetto / Chrome Trace Event JSON timeline to `path`
   *  (openable directly in `ui.perfetto.dev` or `chrome://tracing`).
   */
  @blocking
  @name("scalanative_GC_dump_perfetto_trace")
  def dumpPerfettoTrace(path: CString): CBool = extern

  /** Configures TLAB-boundary geometric allocation sampling (`meanBytes == 0`
   *  disables sampling; returns `false` on unsupported collectors or NO_MMU).
   */
  @name("scalanative_GC_set_alloc_sample_rate")
  def setAllocSampleRate(meanBytes: CSize): CBool = extern

  /** Active mean byte interval for TLAB-boundary allocation sampling (`0` when
   *  disabled or unsupported).
   */
  @name("scalanative_GC_get_alloc_sample_rate")
  def getAllocSampleRate(): CSize = extern

  /** Writes the aggregated allocation profile (summary header comments plus
   *  Speedscope / `flamegraph.pl` collapsed stacks) to `path`.
   */
  @blocking
  @name("scalanative_GC_dump_alloc_profile")
  def dumpAllocProfile(path: CString): CBool = extern

  /** Inspects why `[targetAddr, targetAddr + targetSize)` remains retained or
   *  pinned, writing a NUL-terminated report into `outBuf` and returning the
   *  number of retaining root/pin/heap-reference hits found.
   */
  @name("scalanative_GC_explain_retention")
  def explainRetention(
      targetAddr: RawPtr,
      targetSize: CSize,
      outBuf: CString,
      outBufSize: CSize
  ): CSize = extern

  /** Inspects why heap region `regionId` remains retained or pinned, writing a
   *  NUL-terminated report into `outBuf` and returning the number of retaining
   *  root/pin/heap-reference hits found.
   */
  @name("scalanative_GC_explain_region_retention")
  def explainRegionRetention(
      regionId: CInt,
      outBuf: CString,
      outBufSize: CSize
  ): CSize = extern

  /** Captures a zero-allocation structured snapshot of native memory footprint
   *  into `outFields` (up to 24 `Long` slots covering heap page states, mapped
   *  GC metadata categories, internal GC buffer current/peak bytes, zone/libc
   *  stats, OS RSS, thread stacks, and residual native bytes). Returns `false`
   *  on collectors that do not support native memory footprint accounting.
   */
  @name("scalanative_GC_get_native_memory_summary")
  def getNativeMemorySummary(
      outFields: Ptr[Long],
      fieldCount: CSize
  ): CBool = extern

  /** Formats a human-readable native memory footprint report into `outBuf`
   *  without heap allocation and returns the number of non-NUL bytes written
   *  (or required length if `outBuf` is null / `outBufLen == 0`).
   */
  @name("scalanative_GC_format_native_memory_summary")
  def formatNativeMemorySummary(
      outBuf: CString,
      outBufLen: CSize
  ): CSize = extern

  /** Handle of the calling thread for [[getThreadAllocatedBytes]]. */
  @name("scalanative_GC_get_current_thread_handle")
  def getCurrentThreadHandle(): RawPtr = extern

  /** Bytes allocated by the calling thread, with header and alignment. */
  @name("scalanative_GC_get_current_thread_allocated_bytes")
  def getCurrentThreadAllocatedBytes(): Long = extern

  /** Bytes allocated by the handle's thread, -1 if it ended. */
  @blocking
  @name("scalanative_GC_get_thread_allocated_bytes")
  def getThreadAllocatedBytes(threadHandle: RawPtr): Long = extern

  /** Bytes allocated by all threads, including ended ones. */
  @blocking
  @name("scalanative_GC_get_total_allocated_bytes")
  def getTotalAllocatedBytes(): Long = extern

  /** Logs once if the metrics were disabled in the build. */
  @name("scalanative_GC_warn_metrics_disabled")
  def warnMetricsDisabled(): Unit = extern

  /** The number of memory pools of the heap, 0 without metrics. */
  @name("scalanative_GC_memory_pool_count")
  def getMemoryPoolCount(): CInt = extern

  /** Name of pool `0 until getMemoryPoolCount`. */
  @name("scalanative_GC_memory_pool_name")
  def getMemoryPoolName(pool: CInt): CString = extern

  /** Kinds of pool usage, `GC_MemoryPoolUsage` in ScalaNativeGC.h */
  type MemoryPoolUsage = CInt
  object MemoryPoolUsage {
    final val Current = 0
    final val Peak = 1
    final val AfterCollection = 2
  }

  /** Writes init, used, committed and max bytes of the pool's `kind` usage;
   *  false if unknown.
   */
  @blocking
  @name("scalanative_GC_memory_pool_usage")
  def getMemoryPoolUsage(
      pool: CInt,
      kind: MemoryPoolUsage,
      usage: Ptr[Long]
  ): CBool = extern

  /** Resets the peak usage to the current usage. */
  @blocking
  @name("scalanative_GC_memory_pool_reset_peak")
  def resetMemoryPoolPeak(pool: CInt): Unit = extern

  /*  Multithreading awareness for GC Every implementation of GC supported in
   *  ScalaNative needs to register a given thread The main thread is
   *  automatically registered. Every additional thread needs to explicitly
   *  notify GC about its creation and termination. For that purpose we follow
   *  the Boehm GC convention for overloading the pthread_create/CreateThread
   *  functions respectively for POSIX and Windows.
   */
  private type pthread_t = CUnsignedLongInt
  private type pthread_attr_t = CUnsignedLongLong
  private type Handle = CVoidPtr
  private type DWord = CUnsignedInt
  private type SecurityAttributes = CStruct3[DWord, CVoidPtr, Boolean]
  type ThreadRoutineArg = NativeThread
  type ThreadStartRoutine = CFuncPtr1[NativeThread, CVoidPtr]

  /** Proxy to pthread_create which registers created thread in the GC */
  @name("scalanative_GC_pthread_create")
  def pthread_create(
      thread: Ptr[pthread_t],
      attr: Ptr[pthread_attr_t],
      startroutine: ThreadStartRoutine,
      args: ThreadRoutineArg
  ): CInt = extern

  /** Proxy to CreateThread which registers created thread in the GC */
  @name("scalanative_GC_CreateThread")
  def CreateThread(
      threadAttributes: Ptr[SecurityAttributes],
      stackSize: CSize,
      startRoutine: ThreadStartRoutine,
      routineArg: ThreadRoutineArg,
      creationFlags: DWord,
      threadId: Ptr[DWord]
  ): Handle = extern

  private[runtime] type MutatorThreadState = CInt
  private[runtime] object MutatorThreadState {

    /** Thread executes Scala Native code using GC following cooperative mode -
     *  it periodically polls for synchronization events.
     */
    @alwaysinline final def Managed = 0

    /** Thread executes foreign code (syscalls, C functions) and is not able to
     *  modify the state of the GC. Upon synchronization event garbage collector
     *  would ignore this thread. Upon returning from foreign execution thread
     *  would stop until synchronization event would finish.
     */
    @alwaysinline final def Unmanaged = 1
  }

  /** Notifies change of internal state of thread to the GC. Used by Scala
   *  Native runtime on calls/returns from potentially blocking extern functions
   */
  @name("scalanative_GC_set_mutator_thread_state")
  private[runtime] def setMutatorThreadState(
      newState: MutatorThreadState
  ): Unit = extern

  /** A call to GC yield mechanism used for polling the GC StopTheWorld event.
   *  If the GarbageCollector wants to perform collection it would stop the
   *  calling thread until GC is done and it's safe to continue execution.
   *  Lowering phase would introduce calls of this function to check if it
   *  should stop execution of the thread.
   */
  @name("scalanative_GC_yield")
  private[runtime] def `yield`(): Unit = extern

  /** Pointer to the trap page polled by all mutators. The GC protects the page
   *  to stop the world. Used only with trap-based yieldpoints when
   *  multithreading is enabled (same condition as the
   *  `SCALANATIVE_GC_USE_YIELDPOINT_TRAPS` nativelib define).
   */
  @name("scalanative_GC_yieldpoint_trap")
  private[runtime] var yieldPointTrap: RawPtr = extern

  /** Notify the Garbage Collector about the range of memory which should be
   *  scanned when marking the objects. The range should contain only memory NOT
   *  allocated using the GC, e.g. using malloc. Otherwise it might lead to the
   *  undefined behaviour at runtime.
   *
   *  @param addressLow
   *    Start of the range including the first address that should be scanned
   *    when marking
   *  @param addressHigh
   *    End of the range including the last address that should be scanned when
   *    marking
   */
  @name("scalanative_GC_add_roots")
  def addRoots(addressLow: CVoidPtr, addressHigh: CVoidPtr): Unit = extern

  /** Internal variant of [[addRoots]] for mutable off-heap Zone memory arenas.
   *  Allows collectors to tag Zone ranges explicitly without size heuristics.
   */
  @name("scalanative_GC_add_zone_roots")
  private[scalanative] def addZoneRoots(
      addressLow: CVoidPtr,
      addressHigh: CVoidPtr
  ): Unit = extern

  /** Notify the Garbage Collector about the range of memory which should no
   *  longer should be scanned when marking the objects. Every previously
   *  registered range of addressed using [[addRoots]] which is fully contained
   *  withen the range of addressLow and addressHigh would be exluded from the
   *  subsequent scanning during the GC. It is safe to pass a range of addressed
   *  which doesn't match any of the previously registered memory regions.
   *
   *  @param addressLow
   *    Start of the range including the first address that should be scanned
   *    when marking
   *  @param addressHigh
   *    End of the range including the last address that should be scanned when
   *    marking
   */
  @name("scalanative_GC_remove_roots")
  def removeRoots(addressLow: CVoidPtr, addressHigh: CVoidPtr): Unit = extern

  /** Keeps `obj` reachable up to this call, see
   *  java.lang.ref.Reference.reachabilityFence
   */
  @name("scalanative_reachability_fence")
  private[scalanative] def reachabilityFence(obj: AnyRef): Unit = extern

  /** Pins an object at its current address for moving collectors (e.g. Helix).
   *  Code generation drops calls to this function for non-moving collectors.
   */
  @noinline
  @name("scalanative_GC_pin")
  def pin(obj: RawPtr): Unit = extern

  /** Temporarily pins `obj` at a fixed address until [[unpinScoped]] is called,
   *  returning the pinned object's address (relocated to To-Space if called
   *  during an active evacuation cycle). No-op pass-through on non-moving
   *  collectors.
   */
  @noinline
  @name("scalanative_GC_pin_scoped")
  def pinScoped(obj: RawPtr): RawPtr = extern

  /** Releases a transient pin previously acquired via [[pinScoped]]. */
  @noinline
  @name("scalanative_GC_unpin_scoped")
  def unpinScoped(pinnedObj: RawPtr): Unit = extern

  /** Allocates an off-heap indirect GC root handle referencing `obj` without
   *  pinning its GC region (for moving collectors).
   */
  @name("scalanative_GC_stable_ref_create")
  private[scalanative] def stableRefCreate(obj: RawPtr): CVoidPtr = extern

  /** Dereferences an active [[stableRefCreate]] handle (returns null if
   *  disposed).
   */
  @name("scalanative_GC_stable_ref_get")
  private[scalanative] def stableRefGet(handle: CVoidPtr): RawPtr = extern

  /** Disposes a [[stableRefCreate]] handle, releasing its strong GC root and
   *  returning its off-heap slot for reuse.
   */
  @name("scalanative_GC_stable_ref_dispose")
  private[scalanative] def stableRefDispose(handle: CVoidPtr): Unit = extern

  /** Helix GC barrier-aware reference array copy (supports overlapping ranges).
   */
  @name("scalanative_GC_helix_arraycopy_refs")
  private[runtime] def arraycopyRefs(
      dst: RawPtr,
      src: RawPtr,
      count: RawSize
  ): Unit = extern

  @name("scalanative_GC_helix_alloc_array_1")
  private[runtime] def helixAllocArray1(
      cls: RawPtr,
      length: RawSize
  ): RawPtr = extern

  @name("scalanative_GC_helix_alloc_array_2")
  private[runtime] def helixAllocArray2(
      cls: RawPtr,
      length: RawSize
  ): RawPtr = extern

  @name("scalanative_GC_helix_alloc_array_4")
  private[runtime] def helixAllocArray4(
      cls: RawPtr,
      length: RawSize
  ): RawPtr = extern

  @name("scalanative_GC_helix_alloc_array_8")
  private[runtime] def helixAllocArray8(
      cls: RawPtr,
      length: RawSize
  ): RawPtr = extern

  @name("scalanative_GC_helix_alloc_blob_array")
  private[runtime] def helixAllocBlobArray(
      cls: RawPtr,
      length: RawSize
  ): RawPtr = extern

  /** Helix GC fused fast-path allocation + barrier-aware copy for
   *  `Arrays.copyOf` / `copyOfRange` on reference arrays. `cls` is the RTTI of
   *  the array class (matching `alloc_array`).
   */
  // `cls` is the RTTI of an array class
  @name("scalanative_GC_helix_copy_of_refs")
  private[runtime] def copyOfRefs(
      cls: RawPtr,
      srcObj: RawPtr,
      srcPos: RawSize,
      copyLen: RawSize,
      newLen: RawSize
  ): RawPtr = extern

  @name("scalanative_GC_helix_copy_of_prim")
  private[runtime] def copyOfPrim(
      cls: RawPtr,
      srcObj: RawPtr,
      srcPos: RawSize,
      copyLen: RawSize,
      newLen: RawSize,
      stride: RawSize
  ): RawPtr = extern

  /** Helix GC post-clone barrier for shallow object copies. */
  @noinline
  @name("scalanative_GC_helix_clone_barrier")
  private[runtime] def cloneBarrier(
      dst: RawPtr,
      src: RawPtr,
      size: RawSize
  ): Unit = extern

  /** Helix GC SATB keep-alive barrier for WeakReference/SoftReference.get(). */
  @noinline
  @name("scalanative_GC_helix_satb_keep_alive")
  private[runtime] def satbKeepAlive(ref: RawPtr): Unit = extern

  /** Concurrent WeakReference barriers under Helix GC (Paper Section 4.4). */
  @extern object Helix {
    @name("scalanative_GC_helix_weak_ref_get")
    private[runtime] def weakRefGet(field: RawPtr): RawPtr = extern

    @name("scalanative_GC_helix_weak_ref_refers_to")
    private[runtime] def weakRefRefersTo(field: RawPtr, obj: Object): Boolean =
      extern

    @name("scalanative_GC_helix_identity_hash_code")
    private[runtime] def identityHashCode(obj: RawPtr): CInt = extern

    @name("scalanative_GC_helix_interior_identity_hash_code")
    private[runtime] def interiorIdentityHashCode(ptr: RawPtr): CInt = extern
  }

  /** Weak and phantom referents under Boehm, see java.lang.ref.Reference */
  @extern object Boehm {
    @name("scalanative_GC_weak_ref_init")
    private[runtime] def weakRefInit(field: RawPtr): Unit = extern

    @name("scalanative_GC_weak_ref_get")
    private[runtime] def weakRefGet(field: RawPtr): RawPtr = extern

    @name("scalanative_GC_weak_ref_refers_to")
    private[runtime] def weakRefRefersTo(field: RawPtr, obj: Object): Boolean =
      extern

    @name("scalanative_GC_weak_ref_clear")
    private[runtime] def weakRefClear(field: RawPtr): Unit = extern
  }

  /** Pointer arrays outside the heap whose objects Immix and Commix do not keep
   *  alive: a slot is set to null once its object is collected.
   */
  @extern object WeakSlots {
    @name("scalanative_GC_weak_slots_register")
    private[runtime] def register(slots: RawPtr, count: RawSize): Boolean =
      extern

    @name("scalanative_GC_weak_slots_unregister")
    private[runtime] def unregister(slots: RawPtr): Unit = extern
  }
}
