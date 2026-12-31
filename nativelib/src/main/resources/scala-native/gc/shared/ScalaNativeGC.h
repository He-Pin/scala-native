#ifndef SCALA_NATIVE_GC_H
#define SCALA_NATIVE_GC_H
#include <stdlib.h>
#include <stdbool.h>
#include <stdint.h>
#include "shared/GCTypes.h"
#include "objectHeader.h"

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
// Boehm on Windows needs User32.lib linked
#pragma comment(lib, "user32.lib")
#pragma comment(lib, "kernel32.lib")
#include <windows.h>
typedef DWORD ThreadRoutineReturnType;
#else
#include <pthread.h>
// define as nothing on non Windows
#define WINAPI
typedef void *ThreadRoutineReturnType;
#endif
// Requires WINAPI which is defined as __stdcall on Windows
typedef ThreadRoutineReturnType(WINAPI *ThreadStartRoutine)(void *);
typedef void *RoutineArgs;

void scalanative_GC_init();
void scalanative_GC_shutdown(void);
void *scalanative_GC_alloc(Rtti *info, size_t size);
void *scalanative_GC_alloc_small(Rtti *info, size_t size);
void *scalanative_GC_alloc_large(Rtti *info, size_t size);
/* Allocate an array with capacity of `length` elements of element size equal to
 * `stride`. Total ammount of allocated memory should be at least equal to
 * `info->rtti + length * stride`. After successful allocation GC is
 * responsible to assign length and stride to Array header. */
void *scalanative_GC_alloc_array(Rtti *info, size_t length, size_t stride);
void scalanative_GC_collect();
void scalanative_GC_frame_hint(uint64_t budgetUs);

typedef void (*WeakReferencesCollectedCallback)();
void scalanative_GC_set_weak_references_collected_callback(
    WeakReferencesCollectedCallback);
// Optional native async wakeup for ReferenceRegistry's daemon handler thread.
// Collectors without native async wait return 0 so ReferenceRegistry falls
// back to LockSupport.park().
uint64_t scalanative_GC_wait_weak_refs_collected(uint64_t lastEpoch);
void scalanative_GC_notify_weak_refs_collected(void);
// Zero-allocation structured GC pause telemetry ring (up to 10 uint64_t fields:
// [0]=seq(1-based), [1]=startNs, [2]=ttspNs, [3]=workNs, [4]=totalNs,
// [5]=phase, [6]=flags(bit0=young,bit1=old), [7]=freeBytes,
// [8]=committedBytes, [9]=pinnedRegions). Collectors without pause ring
// support return 0 / false.
size_t scalanative_GC_get_pause_info_count(void);
bool scalanative_GC_get_pause_info(size_t recentIndex, uint64_t *outFields,
                                   size_t fieldCount);

// Zero-hot-path heap-wide explicit pinned-region query (excludes transient
// per-cycle conservative/raw-pointer stack roots). When supported and
// initialized, writes the count of active heap regions carrying
// `permanentPinCount > 0` (`GC.pin`) and `transientPinCount > 0`
// (`GC.pinScoped`) into any non-NULL output pointer and returns `true`; returns
// `false` (zeroing non-NULL outputs) on collectors that do not expose
// region-level pin accounting.
bool scalanative_GC_get_explicit_pinned_regions(uint64_t *outPermanentRegions,
                                                uint64_t *outTransientRegions);

// Zero-allocation cumulative mutator allocation-stall telemetry snapshot (up to
// 8 uint64_t fields: [0]=stallCount, [1]=totalWallNs, [2]=maxWallNs,
// [3]=totalCpuNs, [4]=youngWaitNs, [5]=oldWaitNs, [6]=assistNs,
// [7]=timeoutCount). Copies `min(fieldCount, 8)` slots (zero-filling
// `[8 .. fieldCount)`) and returns `true` when supported and initialized;
// returns `false` (zeroing non-NULL slots) on collectors without
// allocation-stall accounting.
#define GC_ALLOC_STALL_SUMMARY_FIELD_COUNT 8U
bool scalanative_GC_get_alloc_stall_summary(uint64_t *outFields,
                                            size_t fieldCount);

// Lock-free 1-ns memory pressure gauge in permille [0..1000] for elastic
// application admission control (0..899 normal/yellow, 900..1000 Redline at
// heap ceiling; returns 0 on collectors without pressure telemetry).
uint32_t scalanative_GC_get_memory_pressure_permille(void);

// Lock-free saturating off-heap / direct-buffer native memory pressure
// accounting for direct buffer pools, native slabs, and cleaner-backed off-heap
// handles. Positive `deltaBytes` reports newly allocated off-heap memory;
// negative `deltaBytes` reports released off-heap memory. Under Helix GC, an
// anti-thrashing delta-watermark policy proactively schedules concurrent Old GC
// when unmanaged off-heap growth exceeds the heap-scaled trigger without
// thrashing steady-state live buffer pools; no-op returning 0 on other
// collectors.
void scalanative_GC_add_memory_pressure(int64_t deltaBytes);
uint64_t scalanative_GC_get_external_memory_bytes(void);

// Streaming HPROF 1.0.2 binary heap snapshot flags & entry point (supported by
// Helix GC on MMU platforms; returns false on collectors without HPROF dump
// support or NO_MMU embedded builds).
#define GC_HPROF_FLAG_OMIT_PRIMITIVES ((uint32_t)(1U << 0))
#define GC_HPROF_FLAG_REDACT_PRIMITIVES ((uint32_t)(1U << 1))
#define GC_HPROF_FLAG_LIVE_ONLY ((uint32_t)(1U << 2))
#define GC_HPROF_FLAG_PIN_ROOTS ((uint32_t)(1U << 3))
#define GC_HPROF_FLAG_ON_STALL_TIMEOUT ((uint32_t)(1U << 4))
bool scalanative_GC_dump_heap_hprof(const char *path, uint32_t flags);

// Reactive allocation-stall deadline & thread-exemption controls (supported by
// Helix GC; no-ops returning 0 / false on other collectors):
// - `scalanative_GC_set_alloc_deadline_ns(deadlineMonoNs)`: binds an absolute
//   monotonic-clock deadline (`Time_current_nanos()` / `System.nanoTime()`, `0`
//   clears) to the current mutator context. When the heap enters Redline
//   backpressure or an allocation stall at or past `deadlineMonoNs`, the
//   deadline auto-disarms (one-shot, preventing `catch`/`finally` double
//   faults) and throws a recoverable stall-timeout `OutOfMemoryError`.
// - `scalanative_GC_set_alloc_timeout_ns(timeoutNs)`: arms a relative deadline
//   `Time_current_nanos() + timeoutNs` (`0` clears) and returns the armed
//   deadline (`0` when cleared or unsupported).
// - `scalanative_GC_set_alloc_stall_exempt(exempt)`: exempts the current
//   thread (e.g. I/O reactor, heartbeat, or cleaner daemon) from both
//   process-wide `GC_HELIX_MAX_ALLOC_STALL_MS` and request deadlines.
// - `scalanative_GC_swap_alloc_deadline_context(packedCtx)`: swaps the packed
//   64-bit `(exemptBit << 63) | deadlineMonoNs` context across
//   `VirtualThread.mount/unmount` so carrier threads never leak deadlines.
// - `scalanative_GC_set_module_init_active(active)`: internal hook invoked by
//   `module_load.c` while a `<clinit>` / singleton `object` constructor runs on
//   the current thread so class initializers are never permanently poisoned
//   by transient allocation-stall timeouts.
void scalanative_GC_set_alloc_deadline_ns(uint64_t deadlineMonoNs);
uint64_t scalanative_GC_get_alloc_deadline_ns(void);
uint64_t scalanative_GC_set_alloc_timeout_ns(uint64_t timeoutNs);
void scalanative_GC_set_alloc_stall_exempt(bool exempt);
bool scalanative_GC_is_alloc_stall_exempt(void);
uint64_t scalanative_GC_swap_alloc_deadline_context(uint64_t packedCtx);
void scalanative_GC_set_module_init_active(bool active);

// Opt-in in-memory Perfetto / Chrome Trace Event JSON recorder (supported by
// Helix GC on 64-bit POSIX MMU platforms; zero heap/CPU overhead when disabled;
// returns false on collectors without Perfetto trace support or NO_MMU builds).
bool scalanative_GC_set_perfetto_trace_enabled(bool enabled);
bool scalanative_GC_is_perfetto_trace_enabled(void);
bool scalanative_GC_dump_perfetto_trace(const char *path);

// Zero-fast-path-overhead TLAB-boundary geometric allocation profiler
// (`meanBytes == 0` disables sampling; supported by Helix GC on 64-bit MMU
// platforms; returns false / 0 on other collectors or NO_MMU builds).
bool scalanative_GC_set_alloc_sample_rate(size_t meanBytes);
size_t scalanative_GC_get_alloc_sample_rate(void);
bool scalanative_GC_dump_alloc_profile(const char *path);

// On-demand retention & pin forensics explainer: writes a NUL-terminated
// human-readable report explaining why `[targetAddr, targetAddr + targetSize)`
// (or region `regionId`) remains retained or pinned into `outBuf` and returns
// the number of retaining root/pin/heap-reference hits found (0 if unretained,
// outside the heap, or unsupported).
size_t scalanative_GC_explain_retention(const void *targetAddr,
                                        size_t targetSize, char *outBuf,
                                        size_t outBufSize);
size_t scalanative_GC_explain_region_retention(uint32_t regionId, char *outBuf,
                                               size_t outBufSize);

// Zero-allocation native memory footprint summary snapshot (24 int64_t slots
// covering heap physical-page states, mapped metadata categories, internal GC
// buffer current/peak bytes, zone/libc allocator stats, OS RSS, thread stacks,
// and residual native bytes) and stack-only report formatter.
// Contract:
// - `scalanative_GC_get_native_memory_summary`: when supported and initialized,
//   writes `min(fieldCount, 24)` slots (`-1` for platform-unavailable metrics)
//   and returns `true`; returns `false` if `outFields == NULL`,
//   `fieldCount == 0`, or the collector does not expose footprint accounting.
// - `scalanative_GC_format_native_memory_summary`: when `outBuf != NULL` and
//   `outBufLen > 0`, always NUL-terminates `outBuf` and returns bytes written
//   excluding NUL; when `outBuf == NULL || outBufLen == 0`, returns the total
//   required length excluding NUL (`0` when unsupported).
bool scalanative_GC_get_native_memory_summary(int64_t *outFields,
                                              size_t fieldCount);
size_t scalanative_GC_format_native_memory_summary(char *outBuf,
                                                   size_t outBufLen);
#if defined(SCALANATIVE_GC_IMMIX) || defined(SCALANATIVE_GC_COMMIX) ||         \
    defined(SCALANATIVE_GC_HELIX)
// `count` pointers at `slots`, outside the heap: the collector does not keep
// their objects alive and sets a slot to NULL once its object is collected.
// Returns false when out of memory.
bool scalanative_GC_weak_slots_register(void **slots, size_t count);
void scalanative_GC_weak_slots_unregister(void **slots);
#endif
#if defined(SCALANATIVE_GC_BOEHM)
void scalanative_GC_weak_ref_init(void **field);
void *scalanative_GC_weak_ref_get(void **field);
bool scalanative_GC_weak_ref_refers_to(void **field, void *object);
void scalanative_GC_weak_ref_clear(void **field);
#endif

size_t scalanative_GC_get_init_heapsize();
size_t scalanative_GC_get_max_heapsize();
// Effective maximum off-heap direct buffer memory limit in bytes
// (`GC_MAX_DIRECT_MEMORY_SIZE` env var -> build-time
// `SCALANATIVE_GC_CONFIG_MAX_DIRECT_MEMORY_SIZE` -> `max_heapsize` default).
size_t scalanative_GC_get_max_direct_memory_size(void);
size_t scalanative_GC_get_used_heapsize();
// The memory currently held by the heap for objects, allocated or not
size_t scalanative_GC_get_total_heapsize();
// The part of the total heap size not taken by objects, at most the total
size_t scalanative_GC_get_free_heapsize();
// Both of the above, read at once
void scalanative_GC_get_heap_usage(size_t *total, size_t *free);
// The size the heap does not grow beyond, at least the total heap size and
// SIZE_MAX if there is no limit. Unlike the max heap size it never stands in
// for an unlimited heap with the physical memory or the current heap size.
size_t scalanative_GC_get_heap_limit();

// The total (accumulated) number of GC runs
size_t scalanative_GC_stats_collection_total();
// The total (accumulated) elapsed time in nanos of GC runs
size_t scalanative_GC_stats_collection_duration_total();

// Allocated bytes include header and alignment, collected or not.
// Calling thread's handle, valid until it ends
void *scalanative_GC_get_current_thread_handle();
uint64_t scalanative_GC_get_current_thread_allocated_bytes();
// -1 if the thread ended; approximate while it runs. May block on a collection.
int64_t scalanative_GC_get_thread_allocated_bytes(void *threadHandle);
// Including ended threads. May block on a collection.
uint64_t scalanative_GC_get_total_allocated_bytes();

// Logs once if the metrics were disabled in the build
void scalanative_GC_warn_metrics_disabled(void);

// Memory pools of the heap, see shared/MemoryPools.h. None without metrics.
typedef enum scalanative_GC_MemoryPoolUsage {
    GC_MemoryPoolUsage_Current = 0,
    GC_MemoryPoolUsage_Peak = 1,
    GC_MemoryPoolUsage_AfterCollection = 2
} GC_MemoryPoolUsage;
int scalanative_GC_memory_pool_count();
const char *scalanative_GC_memory_pool_name(int pool);
// Writes init, used, committed and max bytes; false if unknown
bool scalanative_GC_memory_pool_usage(int pool, int kind, int64_t *usage);
// Resets the peak usage to the current usage
void scalanative_GC_memory_pool_reset_peak(int pool);

// Functions used to create a new thread supporting multithreading support in
// the garbage collector. Would execute a proxy startup routine to register
// newly created thread upon startup and unregister it from the GC upon
// termination.
#ifdef _WIN32
HANDLE scalanative_GC_CreateThread(LPSECURITY_ATTRIBUTES threadAttributes,
                                   SIZE_T stackSize, ThreadStartRoutine routine,
                                   RoutineArgs args, DWORD creationFlags,
                                   DWORD *threadId);
#else
int scalanative_GC_pthread_create(pthread_t *thread, pthread_attr_t *attr,
                                  ThreadStartRoutine routine, RoutineArgs args);
#endif

// Current type of execution by given threadin foreign scope be included in the
// stop-the-world mechanism, as they're assumed to not modify the state of the
// GC. Upon conversion from Managed to Unmanged state calling thread shall dump
// the contents of the register to the stack and save the top address of the
// stack.
typedef enum scalanative_GC_MutatorThreadState {
    /*  Thread executes Scala Native code using GC following cooperative mode -
     *  it periodically polls for synchronization events.
     */
    GC_MutatorThreadState_Managed = 0,
    /*  Thread executes foreign code (syscalls, C functions) and is not able to
     *  modify the state of the GC. Upon synchronization event garbage collector
     *  would ignore this thread. Upon returning from foreign execution thread
     *  would stop until synchronization event would finish.
     */
    GC_MutatorThreadState_Unmanaged = 1
} GC_MutatorThreadState;

// Receiver for notifications on entering/exiting potentially blocking extern
// functions. Changes the internal state of current (calling) thread
void scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState);

// Check for StopTheWorld event and wait for its end if needed
void scalanative_GC_yield();
#ifdef SCALANATIVE_GC_USE_YIELDPOINT_TRAPS
// The trap page polled by every mutator at yield points. Readable while idle,
// protected by the GC to stop the world. Set once in Synchronizer_init.
extern void **scalanative_GC_yieldpoint_trap;
#endif

void scalanative_GC_add_roots(void *addr_low, void *addr_high);
void scalanative_GC_add_zone_roots(void *addr_low, void *addr_high);
void scalanative_GC_remove_roots(void *addr_low, void *addr_high);

// Scoped transient pinning for short-lived FFI buffers: prevents moving GCs
// from relocating the object until the paired unpin call without permanently
// pinning its region. Returns the pinned object address (possibly relocated to
// To-Space if called during an active evacuation cycle). No-op pass-through on
// non-moving collectors.
void *scalanative_GC_pin_scoped(void *obj);
void scalanative_GC_unpin_scoped(void *pinnedObj);

// Movable off-heap indirect GC root handles for C callbacks (`void *userdata`):
// keeps the referenced object strongly alive while allowing moving collectors
// to relocate and compact the object with zero region pinning.
void *scalanative_GC_stable_ref_create(void *obj);
void *scalanative_GC_stable_ref_get(void *handle);
void scalanative_GC_stable_ref_dispose(void *handle);

#endif // SCALA_NATIVE_GC_H
