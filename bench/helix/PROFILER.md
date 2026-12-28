# Helix GC Profiling, Tracing & Memory Inspection Guide

This guide documents all production-safe observability, timeline tracing, virtual-memory attribution, STW/TTSP forensics, and heap-inspection tools built into **Scala Native Helix GC**.

Every production probe (`os_signpost`, Linux `ftrace`, `GC_STATS_FILE`, `GC_HELIX_DIAG_STW_US`, HPROF, RTTI histogram) is designed for **zero default hot-path overhead** on desktop/server workloads and strict **STW-coordinator safety** (zero `malloc`/`calloc`/`realloc`, zero safepoint yields, and zero calls inside signal handlers, enforced by Static Gate 7 [`scripts/check-helix-calls.py`](../../scripts/check-helix-calls.py)).

---

## 1. Quick Symptom-to-Tool Matrix

| Symptom / Question | Primary Tool | Secondary / Deep-Dive Tool |
|---|---|---|
| STW spike caused by slow TTSP (which thread delayed safepoint?) | Apple `GC_HELIX_SIGNPOST=1` (`HelixSTW_Straggler`) + Instruments *System Trace* / Linux `GC_HELIX_FTRACE=1` | `GC_HELIX_DIAG_STW_US=500` + [`scripts/check-helix-ttsp-gate.py`](../../scripts/check-helix-ttsp-gate.py) |
| STW `work_ns` spike (which GC phase slowed down?) | `GC_STATS_FILE=<csv>` + `HelixSTW_Work` (`phase`, `work_us`, `free_reg`, `pinned_reg`) | `GC_HELIX_DIAG_STW_US=500` + `SCALANATIVE_GC_LOG_LEVEL=debug` |
| Unexpected `Full STW GC` or allocation stall | `HelixSTW_Work` (`free_reg`/`comm_reg`) + `HelixConc_*` timeline | `GC_STATS_FILE=<csv>` + `SCALANATIVE_GC_LOG_LEVEL=debug` |
| High RSS / footprint not shrinking after idle | Apple `vmmap --summary <pid>` (tags `247` / `248` / `249`) / Linux `/proc/<pid>/smaps` (`[anon:helix-*]`) | `SCALANATIVE_GC_LOG_LEVEL=debug` (decay & tail-shrink logs) |
| Object retention / memory leak / excessive region pinning | `GC_HELIX_DUMP_ON_OOM=<path>` + [`scripts/inspect-helix-hprof.py`](../../scripts/inspect-helix-hprof.py) (`--dominators --pins`) | `GC_HELIX_HISTOGRAM=1` / `GC_HELIX_HISTOGRAM_TOP=30` |
| Suspected barrier / relocation / concurrency bug | `GC_HELIX_VERIFY=1 GC_HELIX_CHECKMARK=1 GC_HELIX_STRESS_EVAC=1` | `GC_HELIX_QUARANTINE=8 GC_HELIX_QUARANTINE_PROT=1`, `GC_HELIX_STRESS=unique_stack` |

---

## 2. Native OS Timeline Tracing (`HelixTrace`)

Implemented in [`HelixTrace.h`](../../nativelib/src/main/resources/scala-native/gc/helix/HelixTrace.h) and [`HelixTrace.c`](../../nativelib/src/main/resources/scala-native/gc/helix/HelixTrace.c).

### 2.1 Apple Platforms (`os_signpost`: macOS / iOS / tvOS / watchOS, 64-bit & 32-bit ILP32)

Helix emits native `os_signpost` intervals and point events on subsystem **`org.scala-native.helix-gc`**, category **`PointsOfInterest`** (`OS_LOG_CATEGORY_POINTS_OF_INTEREST`), supporting 64-bit (`arm64` / `x86_64`) and 32-bit Apple targets (`watchOS` `arm64_32` / `armv7k`).

#### Activation Precedence

| Priority | Configuration | Behavior |
|---|---|---|
| 1 | `GC_HELIX_SIGNPOST=0` / `false` / `FALSE` | Force **OFF** (never calls `os_log_create`). |
| 2 | `GC_HELIX_SIGNPOST=1` / `true` / `TRUE` | Force **ON**. |
| 3 | Env unset + compile macro `SCALANATIVE_GC_CONFIG_SIGNPOST` defined | Follows `SCALANATIVE_GC_CONFIG_SIGNPOST != 0`. |
| 4 | Env unset + macro unset on `TARGET_OS_IPHONE` (iOS / tvOS / watchOS) | Default **ON** (SpringBoard launches cannot inject env vars; when Instruments is not attached, `os_signpost_enabled(log)` is a single cold shared-memory byte check). |
| 5 | Env unset + macro unset on macOS desktop / CLI | Default **OFF** (zero `os_log_create` startup overhead). |

> **Fork Safety**: `HelixTrace_AfterForkChild()` unconditionally fuses signposts **OFF** in forked child processes because `libsystem_trace` is not async-signal/fork-safe after multithreaded `fork()`.

#### Emitted Signpost Intervals & Events

All constant phase strings use `%{public}s` so Release builds are never redacted to `<private>`.

| Name | Kind | Payload Fields | Meaning |
|---|---|---|---|
| `HelixSTW_TTSP` | Interval | Begin: `phase=%{public}s` | Time-To-Safepoint window: from STW coordinator arming until all mutators reach safepoints. |
| `HelixSTW_Straggler` | Point Event | `phase=%{public}s ttsp_us=%llu max_target_us=%llu straggler_tid=0x%lx active=%u/%u` | Emitted at safepoint completion whenever `ttspNs >= threshold` or `maxTargetWaitNs >= threshold`. `straggler_tid` is the POSIX `pthread_t` handle of the slowest mutator; `active` is `firstActive/mutatorCount`. |
| `HelixSTW_Work` | Interval | Begin: `phase=%{public}s`<br>End: `phase=%{public}s ttsp_us=%llu work_us=%llu free_reg=%u comm_reg=%u pinned_reg=%u` | Actual STW pause work window after mutators stop until mutators resume, ending with pause durations and region pressure (`free_reg <= comm_reg`). |
| `HelixConc_OldMark` | Interval | — | Concurrent Old marking phase. |
| `HelixConc_OldEvac` | Interval | — | Concurrent Old evacuation / reference-update phase. |
| `HelixConc_WeakRef` | Interval | — | Concurrent weak/soft/phantom reference processing. |
| `HelixConc_Assist` | Interval | — | Mutator GC pacing/evacuation assist window. |

Readable `phase` values:
- `young_stw` — Young GC Init / Finish / Reclaim STW pause
- `old_mark_stw` — Old GC Init-Mark / Final-Mark STW pause
- `old_crdt_stw` — Old GC CRDT / Remembered-Set STW pause
- `old_group_stw` — Old GC Phase-4 group evacuation / drain / reclaim STW pause
- `full_stw` — Full compacting STW GC
- `stw` — Generic / uncategorized STW pause

#### Straggler Threshold Tuning

- **`GC_HELIX_TRACE_STRAGGLER_US`**: Threshold in microseconds for emitting `HelixSTW_Straggler` (default **`500`** us).
  - Lower to `150`–`250` when hunting sub-millisecond tail spikes.
  - Set to `0` to disable straggler point events while keeping interval traces (invalid/negative values fall back to `500` us).

#### Recording & Exporting on macOS (`xctrace` / Instruments)

Always write traces under `target/Debug/` (never `/tmp` or `/var/folders`). Note that `xctrace` requires a full Xcode installation (`xcode-select` pointing to `Xcode.app`, not Command Line Tools only); the `System Trace` template already includes *Points of Interest*.

```bash
# 1. Capture System Trace (includes Points of Interest) with 200us straggler spotlight
mkdir -p target/Debug/traces
GC_HELIX_SIGNPOST=1 GC_HELIX_TRACE_STRAGGLER_US=200 \
  xctrace record \
    --template 'System Trace' \
    --time-limit 60s \
    --output target/Debug/traces/helix_run.trace \
    --launch -- ./target/Release/your-binary <args>

# 2. Attach to an already running process (PID)
xctrace record \
  --template 'System Trace' \
  --time-limit 30s \
  --output target/Debug/traces/helix_attach.trace \
  --attach <PID>

# 3. Inspect recorded tables headlessly from CLI
xctrace export --input target/Debug/traces/helix_run.trace --toc
xctrace export --input target/Debug/traces/helix_run.trace \
  --xpath '/trace-toc/run[@number="1"]/data/table[@schema="os-signpost"]' \
  --output target/Debug/traces/signposts.xml

# 4. Open interactively in Xcode Instruments GUI
open target/Debug/traces/helix_run.trace
```

**Reading `HelixSTW_Straggler` in Instruments *System Trace***:
1. Locate a `HelixSTW_Straggler` marker in the **Points of Interest** track and zoom into the `[t - ttsp_us, t]` window.
2. Match `straggler_tid` (or inspect which mutator thread stayed active inside that microsecond window) on the **Thread States** track:
   - **Runnable / Preempted (waiting for CPU)**: OS scheduler contention or core oversubscription, not a missing safepoint.
   - **Blocked in kernel syscall while GC state is Managed**: Native C FFI call missing `@blocking` (or slow unannotated blocking syscall).
   - **Running continuously in user space**: Tight loop missing a safepoint poll or long unchunked leaf loop; switch to **Time Profiler** on that exact microsecond slice to see the hot symbol.

---

### 2.2 Linux (`ftrace` / Perfetto / Systrace, 64-bit & 32-bit MMU)

Linux MMU builds (both 64-bit and 32-bit) emit Perfetto/Systrace-compatible single-line records directly via `write(2)` from a bounded stack buffer — **zero `malloc`, zero `snprintf`, zero stdio locks**, cached PID (`g_helixFtracePid`), and a lock-free writer-drain protocol (`HelixTrace_Shutdown()` never closes an FD while a concurrent writer holds it).

Internal Helix GC threads are named via `prctl(PR_SET_NAME)` (`helix-gc-bg`, `helix-gc-old`, `helix-gc-w0`..`helix-gc-wN`), so `perf`, `ftrace`, `top -H`, `/proc/<pid>/task/<tid>/comm`, and Perfetto tracks distinguish GC threads from mutator threads automatically.

#### Environment Variables

| Variable | Effect |
|---|---|
| `GC_HELIX_FTRACE=1` (or `true`/`TRUE`) | Opens `/sys/kernel/tracing/trace_marker` (falling back to `/sys/kernel/debug/tracing/trace_marker`). Requires write permission on `trace_marker`. |
| `GC_HELIX_FTRACE_PATH=<file>` | Writes identical `B|`/`E|`/`I|`/`C|` records to a regular file (works unprivileged, ideal for CI and containers). Takes precedence over `GC_HELIX_FTRACE`. |
| `GC_HELIX_PERFETTO=1` / `GC_HELIX_PERFETTO_PATH=<file>` | Enables the lock-free 64-bit in-memory Perfetto JSON trace ring (emitting real `/proc/self/comm` `process_name`, per-TID `/proc/self/task/<tid>/comm` `thread_name`, `stragglerKernelTid`, STW/concurrent spans, heap/native-memory counters, and allocation samples). |
| `GC_HELIX_ALLOC_PROFILE_PATH=<file>` / `GC_HELIX_ALLOC_SAMPLE_BYTES=<n>` | Zero-fast-path TLAB-boundary allocation profiler emitting Linux PIE `# Image:` load-base headers (`dl_iterate_phdr`) and `dladdr`-symbolized (`sym+0xoff` / `module+0xrel`) collapsed stacks for `flamegraph.pl` / `speedscope.app` / `llvm-symbolizer`. |
| `GC_HELIX_TRACE_STRAGGLER_US=<us>` | Same straggler threshold as Apple (default `500` us; `0` disables). |

#### Wire Format

```text
B|<pid>|HelixSTW_TTSP:<phase>
I|<pid>|HelixSTW_Straggler:<phase> ttsp_us=<u64> max_target_us=<u64> tid=0x<hex> active=<u32>/<u32> ktid=<dec>
E|<pid>
B|<pid>|HelixSTW_Work:<phase>
I|<pid>|HelixSTW_End:<phase> ttsp_us=<u64> work_us=<u64> free_reg=<u32> comm_reg=<u32> pinned_reg=<u32>
E|<pid>
C|<pid>|HelixHeap_UsedKiB|<u64>
C|<pid>|HelixHeap_FreeKiB|<u64>
C|<pid>|HelixHeap_CommittedKiB|<u64>
C|<pid>|HelixHeap_PinnedRegions|<u64>
C|<pid>|HelixMem_MetaKiB|<u64>
C|<pid>|HelixMem_RuntimeBufKiB|<u64>
C|<pid>|HelixMem_DiagBufKiB|<u64>
C|<pid>|HelixMem_FreeMuzzyKiB|<u64>
C|<pid>|HelixMem_FreeCleanKiB|<u64>
B|<pid>|HelixConc_OldMark
E|<pid>
```

On Linux, `HelixSTW_Straggler` emits the mutator's Linux kernel TID (`SYS_gettid`) as both `tid=0x<hex>` and decimal `ktid=<dec>` (and `"stragglerKernelTid"` in Perfetto JSON), correlating directly with kernel `ftrace` sched tracks, Perfetto threads, `perf`, and `/proc/<pid>/task/<ktid>/comm`.

#### Capturing on Linux

```bash
# Unprivileged single-file Perfetto JSON + symbolized allocation profile
GC_HELIX_PERFETTO_PATH=target/Debug/helix_perfetto.json \
GC_HELIX_ALLOC_PROFILE_PATH=target/Debug/helix_alloc.prof \
GC_HELIX_TRACE_STRAGGLER_US=200 \
  ./target/Release/your-binary <args>

# Export Perfetto JSON directly to standard JFR v2.0 (no separate CSV required)
python3 scripts/export-helix-jfr.py \
  --perfetto target/Debug/helix_perfetto.json \
  --region-size-bytes 262144 \
  --out target/Debug/helix_perfetto.jfr

# Unprivileged ftrace file capture (easy grep/awk analysis)
GC_HELIX_FTRACE_PATH=target/Debug/helix_ftrace.log \
GC_HELIX_TRACE_STRAGGLER_US=200 \
  ./target/Release/your-binary <args>

grep "HelixSTW_Straggler" target/Debug/helix_ftrace.log

# Kernel ftrace capture for Perfetto UI (https://ui.perfetto.dev)
sudo sh -c 'echo 1 > /sys/kernel/tracing/tracing_on'
GC_HELIX_FTRACE=1 GC_HELIX_TRACE_STRAGGLER_US=200 \
  ./target/Release/your-binary <args>
sudo cat /sys/kernel/tracing/trace > target/Debug/kernel_ftrace.txt
```

### 2.3 Embedded / `NO_MMU` / Windows

When `SCALANATIVE_GC_HELIX_NO_MMU` is defined (or on Windows), every `HelixTrace_*` entry point compiles down to a `static inline` no-op with **zero** `os_log`, `os_signpost`, `pthread`, or OS-VM symbol imports (verified by Static Gate 4/5).

---

## 3. Virtual Memory Attribution & Footprint Inspection

### 3.1 Apple Mach VM 3-Tier Tags (`247` / `248` / `249`)

Defined in [`HelixBackingStore.h`](../../nativelib/src/main/resources/scala-native/gc/helix/HelixBackingStore.h) and applied via `VM_MAKE_TAG(...)` in [`HelixBackingStore.c`](../../nativelib/src/main/resources/scala-native/gc/helix/HelixBackingStore.c) and [`HelixDecay.c`](../../nativelib/src/main/resources/scala-native/gc/helix/HelixDecay.c):

| Mach VM Tag | `HelixBackingKind` | Mapped Regions | Lifecycle |
|---|---|---|---|
| **`247`** (`HELIX_VM_TAG_HEAP`) | `HELIX_BACKING_HEAP` | `helix-heap` (managed object heap regions, including Stage-2 `CLEAN` `MAP_FIXED` demand-zero replacements) | Reserved at init; physical pages released via Stage-1 `MADV_FREE_REUSABLE` (`MUZZY`) and Stage-2 `MAP_FIXED` (`CLEAN`, preserving tag `247`). |
| **`248`** (`HELIX_VM_TAG_METADATA`) | `HELIX_BACKING_CORE_META` | `helix-regions`, `helix-cset`, `helix-card-table`, `helix-alloc-bitmap`, `helix-pin-bitmap`, `helix-card-snapshot` | Resident core & young-generation metadata. |
| **`249`** (`HELIX_VM_TAG_CONC_METADATA`) | `HELIX_BACKING_CONC_META` | `helix-live-bitmap`, `helix-scanned-bitmap`, `helix-span-queue`, `helix-old-delta-cards`, `helix-old-delta-snap`, `helix-old-drain-cards`, `helix-old-card-snapshot`, `helix-old-p4-young-limit`, `helix-crdt`, `helix-old-span-ring`, `helix-group-rset` | Lazily mapped on first Old GC (`HelixHeap_EnsureOldMetadata` / `HelixHeap_EnsureGroupRSet`). |

> **Card-Table Rotation-Pool Invariant**: During STW, Helix O(1)-rotates the 4-buffer card-table rotation pool (`cardTable`, `cardSnapshot`, `oldGroupCardSnapshot`, `oldGroupDrainCards`). While individual pointers permute across Old Phase 4, the rotation pool's byte accounting remains strictly invariant (**2 rotation-pool buffers in tag `248` + 2 rotation-pool buffers in tag `249`**, alongside the two separate Old delta card buffers `helix-old-delta-cards` / `helix-old-delta-snap` in tag `249`).

#### Inspecting on macOS

```bash
# Summary by Mach VM region type / application tag (look for `VM_ALLOCATE` or `Application Specific 247/248/249`)
vmmap --summary <PID>

# Detailed per-mapping virtual/resident/dirty/swapped breakdown for Helix tags
vmmap --wide <PID> | grep -E "REGION TYPE|247|248|249|tag="

# Physical footprint (matches Activity Monitor / iOS jetsam limit)
footprint --pid <PID>
```

In Xcode Instruments, choose the **Allocations** or **VM Tracker** template and filter by **User Tag 247 / 248 / 249** to separate managed heap growth from core metadata and lazy Old concurrent metadata.

### 3.2 Linux Named Anonymous VMAs (`PR_SET_VMA_ANON_NAME`)

On Linux kernels supporting `PR_SET_VMA_ANON_NAME` (5.17+), every Helix mapping is labeled with its exact table name (`helix-heap`, `helix-regions`, `helix-card-table`, `helix-live-bitmap`, `helix-crdt`, `helix-group-rset`, etc.):

```bash
# Aggregate RSS / PSS / Private_Dirty per Helix VMA label
printf "%-32s %10s %12s\n" "VMA" "RSS_KiB" "Dirty_KiB"
awk '
  /\[anon:helix-/ { name=$NF; next }
  /^Rss:/ && name { rss[name]+=$2 }
  /^Private_Dirty:/ && name { dirty[name]+=$2 }
  /^[0-9a-f]+-/ { name="" }
  END {
    for (k in rss) printf "%-32s %10d %12d\n", k, rss[k], dirty[k];
  }
' /proc/<PID>/smaps | sort -k2 -nr
```

---

## 4. STW/TTSP CSV Telemetry, Slow-STW Breakdown & Automated Gate

### 4.1 Raw Pause & Concurrent Phase CSV (`GC_STATS_FILE`)

Set `GC_STATS_FILE=target/Debug/gc.csv` to record every STW pause and concurrent phase with nanosecond precision (batched in memory, flushed off the STW critical path and on `atexit`):

```text
event_type,phase,start_ns,ttsp_ns,work_ns,time_ns
stw_pause,young_stw,123456789000,18400,62100,80500
concurrent_phase,old_crdt,123456900000,0,412000,412000
satb_fallback,old_mark_predrain,123457000000,1,0,41000
gc_summary,young_gc,123457100000,145,67371008,1
```

### 4.2 Slow-STW Micro-Breakdown (`GC_HELIX_DIAG_STW_US`)

Set `GC_HELIX_DIAG_STW_US=500` (threshold in microseconds; `0` disables) to emit a single structured `[HELIX_DIAG_STW]` stderr line whenever an STW pause exceeds the threshold:
- **TTSP sub-phases**: `lock` (mutex wait), `mach` (Apple Mach exception-port reset), `arm` (yieldpoint trap arming), `heavy` (asymmetric membarrier/fence), `poll` (mutator safepoint poll loop), `firstAct` (`firstActive/mutatorCount`), `yields`, `maxStrag` (single worst straggler wait in ms).
- **Work & Resume sub-phases**: `preRel` (actual GC STW work), `disarm`, `wake` (mutator wakeup), `post`, `woke` (woken sleeper count), `wBuckets` (distinct per-CPU/per-thread wakeup buckets woken — `woke >= 2` with `wBuckets == 1` flags same-core mutator stacking), `stwW` (STW parallel worker count), `join` (STW join wait), plus heap pressure (`concW`, `drains`, `steals`, `stalled`, `chase`, `free=free/committed`).
- **Concurrent Young Hygiene (`[HELIX_DIAG_YC]`) & Alloc Stalls (`[HELIX_DIAG_STALL]`)**: Emitted outside STW whenever `GC_HELIX_DIAG_STW_US > 0` observes partial Young CSets (`partial=1`), card-scan storms (`fullScan`), permanent-pin Old bloat (`permPinOld`), To-Space reserve pinch, slow concurrent Young sweeps (`>= 8 ms`), or explicit opt-in `GC_HELIX_DIAG_YC_ALL=1` (all Young cycles; default `0` keeps fast cycles silent on stderr while cumulative `yc_count` and `total_promoted_bytes` are persisted in `GC_STATS_FILE` `gc_summary,young_gc` rows and `yc=`/`totalPromoKB=` fields), plus slow mutator allocation stalls (`GC_HELIX_DIAG_STALL_US`).

For in-process telemetry without file I/O, Scala code can also read the lock-free seqlock pause ring directly via `scala.scalanative.runtime.GC.getPauseInfoCount()` and `GC.getPauseInfo(recentIndex, outFields, fieldCount)`.

### 4.3 Forensic Analyzer & Regression Gate (`scripts/check-helix-ttsp-gate.py`)

[`scripts/check-helix-ttsp-gate.py`](../../scripts/check-helix-ttsp-gate.py) parses `*.gc.csv` / `*.csv` + `*.stderr.log`, classifies every slow STW, concurrent hygiene anomaly, and scheduler wakeup anomaly into concrete root causes (`TTSP_POLL_STRAGGLER`, `TTSP_ARM_OR_BARRIER`, `WORK_INIT_YOUNG_PREP`, `WORK_ROOT_SCAN`, `ANOMALY_ZERO_CSET_STORM`, `SCHED_SAME_CPU_MUTATOR_STACKING`, `CONC_PARTIAL_YOUNG_CSET`, `CONC_YOUNG_CARD_STORM`, `REGION_PERMANENT_PIN_OLD_BLOAT`, `CONC_YOUNG_RESERVE_PINCH`, `MUTATOR_ALLOC_STALL`), and enforces the mandatory **>= 60-second** pre-push performance gate:

```bash
# Offline analysis of an existing log/CSV directory
python3 scripts/check-helix-ttsp-gate.py --analyze-dir target/Debug/my_run

# Live 60-second sustained gRPC gate against a baseline JSON
python3 scripts/check-helix-ttsp-gate.py \
  --run-gate \
  --binary target/Release/p2_closeout/grpchelix_head \
  --heap 128M --nprocs 2 --rounds 3 --warmup 5 --duration 60 \
  --scenes echo,nested,server_stream --concurrencies 8,32 \
  --diag-us 1000 \
  --baseline-json target/Release/helix_bench_results/p2_closeout_grpc_634f24b.json
```

---

## 5. Heap & Pin Forensics (HPROF 1.0.2 & RTTI Histogram)

### 5.1 Per-Class Live Heap Histogram (`GC_HELIX_HISTOGRAM`)

Lightweight zero-extra-heap class summary printed at Final-Mark and Full STW:

```bash
# Top 20 classes (default when GC_HELIX_HISTOGRAM=1)
GC_HELIX_HISTOGRAM=1 ./target/Release/your-binary

# Custom top-N (1..128; setting `GC_HELIX_HISTOGRAM_TOP` enables histogram automatically)
GC_HELIX_HISTOGRAM_TOP=40 ./target/Release/your-binary
```

### 5.2 Streaming HPROF 1.0.2 Snapshots, Offline Inspector & YourKit / YourKit MCP

Trigger automatic OOM heap dumps via environment variables:

```bash
GC_HELIX_DUMP_ON_OOM=target/Debug/oom.hprof \
GC_HELIX_DUMP_FLAGS=redact,pin \
  ./target/Release/your-binary
```

Supported `GC_HELIX_DUMP_FLAGS` values (comma/pipe/whitespace-separated tokens, or a decimal/`0x` hex bitmask; default is `pin` = `8`):
- `omit` (`1`, `GC.HprofFlags.OmitPrimitives`): emit primitive arrays with `numElements = 0` for tiny topology-only dumps.
- `redact` (`2`, `GC.HprofFlags.RedactPrimitives`): keep exact primitive array sizes while zeroing payload bytes (zero PII).
- `live` (`4`, `GC.HprofFlags.LiveOnly`): run a Full STW GC prior to the snapshot so unreachable objects are excluded.
- `pin` (`8`, `GC.HprofFlags.PinRoots`): emit Helix pin forensics synthetic roots (`helix/gc/HelixPermanentPinRoot`, `helix/gc/HelixCyclePinRoot`).

On-demand programmatic snapshots from Scala (zero GC-heap allocation):

```scala
import scala.scalanative.runtime.GC
import scala.scalanative.unsafe._

Zone {
  val flags = GC.HprofFlags.LiveOnly | GC.HprofFlags.PinRoots
  GC.dumpHeapHprof(c"target/Debug/heap.hprof", flags)
}
```

Inspect snapshots offline with [`scripts/inspect-helix-hprof.py`](../../scripts/inspect-helix-hprof.py):

```bash
# Strict wire & referential-integrity validation + top 25 classes + exact dominator retained sizes + pin forensics
python3 scripts/inspect-helix-hprof.py target/Debug/oom.hprof \
  --validate --top 25 --dominators --pins

# Shortest GC root path to a leaking object ID
python3 scripts/inspect-helix-hprof.py target/Debug/oom.hprof \
  --path-to-root 0x104000100
```

#### Third-Party HPROF & JFR Tools (YourKit / YourKit MCP Server / JMC / Eclipse MAT)

- **`.hprof` heap snapshots (Directly Supported)**: Helix emits strict standard `JAVA PROFILE 1.0.2` binary snapshots (using only standard record/sub-record tags, plus standard synthetic classes for thread/pin anchors). They open directly in **YourKit GUI**, **YourKit MCP Server**, and **Eclipse MAT** for class histograms, dominator trees / retained sizes, and shortest paths to GC roots.
- **`.jfr` Flight Recorder timelines (Offline Exporter)**: Convert any combination of `GC_STATS_FILE` CSV, `[HELIX_DIAG_STW]` stderr logs, Linux `GC_HELIX_FTRACE_PATH` captures (including `C|` native-memory counters), `GC_HELIX_PERFETTO_PATH` JSON traces (standalone or combined), and macOS `xctrace export` `os-signpost` XML into a standard **JFR v2.0 (`.jfr`)** file with [`scripts/export-helix-jfr.py`](../../scripts/export-helix-jfr.py) (zero C runtime overhead):

  ```bash
  # Convert Helix telemetry to standard JFR v2.0 for YourKit / YourKit MCP / JMC / IDEA
  python3 scripts/export-helix-jfr.py \
    --stats-csv target/Debug/gc.csv \
    --diag-log target/Debug/stderr.log \
    --ftrace target/Debug/helix_ftrace.log \
    --perfetto target/Debug/helix_perfetto.json \
    --region-size-bytes 262144 \
    --out target/Debug/helix_run.jfr

  # Or export a standalone Linux Perfetto JSON capture directly to JFR
  python3 scripts/export-helix-jfr.py \
    --perfetto target/Debug/helix_perfetto.json \
    --region-size-bytes 262144 \
    --out target/Debug/helix_perfetto.jfr

  # Verify binary integrity with standard `jfr` CLI
  jfr summary target/Debug/helix_run.jfr
  jfr print --events helix.SlowStwBreakdown,helix.StwStraggler,helix.NativeMemorySummary target/Debug/helix_run.jfr

  # Run built-in round-trip self-test
  TMPDIR="$PWD/target/Debug" python3 scripts/export-helix-jfr.py --self-test
  ```

  Emitted standard & Helix JFR events: `jdk.GarbageCollection`, `jdk.GCPhasePause`, `jdk.GCPhaseConcurrent`, `jdk.SafepointBegin` (TTSP), `jdk.GCHeapSummary`, `helix.SlowStwBreakdown`, `helix.StwStraggler`, `helix.StwSummary`, and `helix.NativeMemorySummary`.
- **Native OS timelines & VM tags (`os_signpost`, Mach VM tags `247`/`248`/`249`, Linux `ftrace`)**: For OS kernel scheduling correlation (CPU preemption vs unannotated blocking syscalls), use **Xcode Instruments / `xctrace` / `vmmap`** on Apple and **Perfetto UI** on Linux.

---

## 6. Correctness & Chaos Verification Modes (Development / CI Only)

These modes trade throughput for exhaustive runtime invariant checking (never enable in production latency benchmarks):

| Variable | Purpose |
|---|---|
| `GC_HELIX_VERIFY=1` | Full-phase STW heap, region-conservation, forwarding, card-table, and reference-graph verifier. |
| `GC_HELIX_CHECKMARK=1` | Zero-extra-RAM Final-Mark shadow checkmark verifier (detects missed live objects / lost SATB updates). |
| `GC_HELIX_STRESS_EVAC=1` | Forces aggressive concurrent Young/Old evacuation to expose barrier & relocation races. |
| `GC_HELIX_QUARANTINE=8` | Keeps last `N` (`0..16`) freed regions in a poisoned (`0xDD`) FIFO quarantine ring; add `GC_HELIX_QUARANTINE_PROT=1` to arm `mprotect(PROT_NONE)` use-after-free traps. |
| `GC_HELIX_STRESS=aggressive` | Chaos bundle: auto-arms `VERIFY` + `CHECKMARK` + `STRESS_EVAC` + quarantine. |
| `GC_HELIX_STRESS=unique_stack` | Deduplicating safepoint stress mode: triggers GC once per unique mutator call-stack hash to maximize safepoint-site coverage. |

---

## 7. End-to-End Troubleshooting Playbooks

### Playbook A: Diagnosing a TTSP Spike (> 1 ms)

1. Run with `GC_STATS_FILE=target/Debug/run.csv GC_HELIX_DIAG_STW_US=500`.
2. Analyze with `python3 scripts/check-helix-ttsp-gate.py --analyze-dir target/Debug/` to confirm `ttsp_ns` dominates `time_ns` (not `work_ns`).
3. Re-capture under `GC_HELIX_SIGNPOST=1 GC_HELIX_TRACE_STRAGGLER_US=200 xctrace record --template 'System Trace' ...` (macOS) or `GC_HELIX_FTRACE_PATH=...` (Linux).
4. Inspect `HelixSTW_Straggler` events:
   - Check `active=X/Y` and `max_target_us` vs `ttsp_us`.
   - If `max_target_us ≈ ttsp_us`, inspect `straggler_tid` in *System Trace* (OS preemption vs unannotated blocking FFI vs safepoint-free tight loop).
   - If `max_target_us << ttsp_us`, check `GC_HELIX_DIAG_STW_US` fields `lock`, `mach`, `arm`, `heavy` for coordinator lock contention or trap-arming overhead.

### Playbook B: Diagnosing a `Full STW GC` Collapse or Allocation Stall

1. Run with `GC_STATS_FILE=target/Debug/run.csv SCALANATIVE_GC_LOG_LEVEL=debug GC_HELIX_SIGNPOST=1`.
2. Look at the `HelixSTW_Work` end metrics immediately preceding `full_stw`:
   - `free_reg` dropping to `0` while `HelixConc_OldMark` / `HelixConc_OldEvac` is still active → concurrent Old GC started too late or allocation rate exceeded Old evacuation throughput (inspect `GC_HELIX_SOFT_MAX_HEAP_SIZE`, heap headroom, or Medium/Humongous promotion rate).
   - `pinned_reg` climbing rapidly → conservative stack/register pinning or unclosed `ScopedPin` / raw interior pointers blocking region evacuation; take an HPROF snapshot and run `inspect-helix-hprof.py --pins`.

### Playbook C: Diagnosing RSS Growth or Incomplete Page Return

1. Capture `vmmap --summary <PID>` (macOS) or the `/proc/<PID>/smaps` `awk` summary (Linux) at peak load and again after idle / `System.gc()`.
2. Separate the three buckets:
   - **Tag `247` (`helix-heap`) stays dirty**: regions are still occupied by live/pinned objects, or still in Stage-1 `MUZZY` (`MADV_FREE_REUSABLE`) awaiting Stage-2 `CLEAN` decay. Check `SCALANATIVE_GC_LOG_LEVEL=debug` for decay / tail-shrink activity and `inspect-helix-hprof.py --dominators --pins`.
   - **Tag `248` (`CORE_META`) or `249` (`CONC_META`) dominates**: expected proportionally to `GC_MAXIMUM_HEAP_SIZE`; check if `GC_MAXIMUM_HEAP_SIZE` is massively over-provisioned relative to actual working set.
   - **Neither `247`/`248`/`249`**: native C/libc/malloc/mmap leak outside Helix GC (use Instruments *Leaks* / *Allocations* or `MALLOC_CONF`).

### Playbook D: Diagnosing Worker Load Skew (`YoungEvac` / `OldEvacGroup` Warnings)

1. Run with `SCALANATIVE_GC_LOG_LEVEL=warn` (or `debug`) and note the reported `bytesIF` / `workIF` imbalance factor and worker count.
2. Check whether the workload concentrates live references in a single giant array/object graph or large Medium/Humongous buffers (`GC_HELIX_HISTOGRAM=1`).
3. Cross-check `HelixSTW_Work` `work_us` vs concurrent `HelixConc_*` intervals to see whether the skew impacts STW latency or only concurrent background pacing.

---

## 8. Safety & Verification Scope of the Tooling

The observability subsystem is strictly side-effect-only telemetry and cannot mutate the managed object graph, so it is verified at the real-C / binary level rather than via redundant high-level heap-safety proofs:
- **Static Gate 1 (`-Wthread-safety -Werror`)**: enforces lock discipline on all `synchronizerLock`-guarded trace state.
- **Static Gate 4 & 5 (`NO_MMU` / Playdate / `watchOS` 32-bit `armv7k` & `arm64_32`)**: enforces 0 OS-VM / 0 `os_log` / 0 `os_signpost` symbols in embedded builds and clean 32-bit Apple compilation.
- **Static Gate 6 (Clang Static Analyzer)**: enforces 0 warnings across `HelixTrace.c`, `HelixBackingStore.c`, and `HelixDecay.c`.
- **Static Gate 7 (`scripts/check-helix-calls.py`)**: proves transitively on LLVM IR that `STW_COORDINATOR_ROOTS` (`HelixSynchronizer_Acquire`/`Release`) never reach `malloc`/`calloc`/`realloc`/`scalanative_GC_yield` and signal handlers never invoke `HelixTrace_*`.
- **CBMC (`cbmc_backing_store_32bit_harness.c`)**: bit-precise verification of `HelixBackingKind` and 32-bit backing-store arithmetic.
- **C Matrix + TSan (`[Test 59E]`, `[Test 88]`, `[Test 91]`)**: verifies 3-tier Mach VM tags (`247`/`248`/`249` including Stage-2 `CLEAN` and 4-buffer card-pool conservation), Linux `ftrace` close-vs-write lock-free drain, concurrent Apple `Init`/`Shutdown`/signpost emission under TSan, and POSIX `fork()` child auto-disable.
