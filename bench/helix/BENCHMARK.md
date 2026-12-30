# Helix GC Repeatable Benchmark, Stress & Fuzz Suite

A self-contained, repeatable benchmark and stress harness for **Scala Native Helix GC** (with head-to-head **Commix** comparison) covering real-world CLI throughput, `16M -> 12G` 2× heap-doubling ladders, concurrent HTTP/2 gRPC streams, multi-threaded AST formatting, and memory-safe randomized GC parameter fuzzing.

---

## Directory Layout

```text
bench/helix/
├── BENCHMARK.md                 # This guide
├── PROFILER.md                  # Production profiling (Apple os_signpost, Mach VM tags, Linux ftrace, JFR, HPROF)
├── run.py                       # Unified single-command entrypoint & regression gate
├── lib/
│   ├── common.py                # Raw Helix + Commix CSV parser, os.wait4 RSS, cgroup RAM, ports
│   └── escalator.py             # Uncapped 1x..Nx -> +10% fine backoff -> <=99% recovery state machine
└── suites/
    ├── sjsonnet.py              # 12-case flagship suite + 16M..12G doubling ladder
    ├── http4s_doubling.py       # http4s 16M..12G doubling ladder + Top-5 STW/TTSP forensics
    ├── stress.py                # HTTP/2 gRPC (echo/nested/server_stream/bidi) + scalafmt --test
    ├── actor_vt.py              # Pillar #5: Pekko-style 1M..12M actors + delimcc_oneshot VTs
    ├── medium_buf.py            # Pillar #6: Bimodal `(0.5R, 2.0R]` medium-buffer pool (4x Super-Region)
    ├── game_loop.py             # Pillar #7: Playdate 50 FPS + 60/120 FPS real-time game loop
    ├── destructive_ceiling.py   # Uncapped 1x..Nx + 10% destructive ceiling seeker (http4s/grpc/actor_vt)
    └── fuzz.py                  # Deterministic randomized GC parameter fuzzer (RAM-capped)
└── workloads/
    ├── actor_vt/                # Zero-dependency Scala 3 sources for ActorPingPong & VtPingPong
    ├── grpc/                    # Proto3 schema (`bench.proto`) for `ghz` gRPC ceiling runs
    ├── medium_buf/              # Zero-dependency Scala 3 sources for MediumBufBench
    └── game_loop/               # Zero-dependency Scala 3 sources for GameLoopBench
```

---

## Quick Start

Always run benchmarks on a **quiet host** (stop background `sbt` servers first via `sbt shutdown`, and run zero competing builds/tests). All temporary files and reports stay inside `target/Debug/` and `target/Release/helix_bench_results/` (never `/tmp` or `/var/folders`).

```bash
# 1. Fast smoke / iteration check (sjsonnet + http4s subset + scalafmt, Helix-only stress)
./bench/helix/run.py --preset quick --tag iter_1

# 2. Full Wave-gate comparison against a previous saved baseline directory
#    (`--compact` keeps console output concise by printing only 1-line progress + summary.md;
#     `--strict-freshness` fails fast if any Helix binary is older than gc/helix sources)
./bench/helix/run.py --preset standard --compact --strict-freshness --tag wave2b3 \
  --compare target/Release/helix_bench_results/wave2b2_final

# 3. Full suite + deterministic randomized GC parameter fuzzing
./bench/helix/run.py --preset full --tag wave2a_full --fuzz-seed 42 --fuzz-trials 12

# 4. Run individual suites directly or via --suites
./bench/helix/run.py --suites sjsonnet,http4s --tag my_run
./bench/helix/suites/sjsonnet.py --tiers 32M,64M,128M,512M,4G --reps 7
./bench/helix/suites/http4s_doubling.py --gc both --abba --require-quiet-host --tiers 16M,32M,64M,128M,1G,4G,8G,12G
./bench/helix/suites/http4s_doubling.py --gc helix --require-quiet-host --load-tool auto --concurrencies 32,64,128,256 --tiers 1G --duration 60
# 4b. Low-promotion 60m http4s-wrk soak Old-GC reclamation verification mode
#     (keeps production 0.65 default intact; lowers --old-trigger-ratio so
#      ~18 KB/s promotion on 128M exercises concurrent Old GC & RSS sawtooth;
#      use --periodic-gc-sec for services with idle gaps between bursts)
./bench/helix/suites/http4s_doubling.py --gc both --load-tool wrk --tiers 128M --duration 3600 --old-trigger-ratio 0.35
./bench/helix/suites/stress.py --require-quiet-host --scenes echo,nested,server_stream,bidi_stream,scalafmt --rounds 3 --duration 60 --max-stw-ms 1.0
./bench/helix/suites/actor_vt.py --gc both --build --actor-tiers 64M,256M,256M_tight,1G,4G,8G,12G --vt-tiers 64M,256M,1G,4G
./bench/helix/suites/medium_buf.py --gc both --tiers 64M,256M,1G,4G
./bench/helix/suites/game_loop.py --profiles helix,helix_eco,commix
./bench/helix/suites/destructive_ceiling.py --workloads http4s,grpc,actor_vt --tiers 16M,64M,256M,1G,4G,12G --stage-sec 60
./bench/helix/suites/fuzz.py --seed 20261223 --trials 12 --max-stw-ms 1.0
./bench/helix/suites/fuzz.py --seed 20261223 --trials 12 --checkmark --verify --quarantine 4
```

---

## Presets & Suites

| Suite / Flag | Script | What It Measures |
|---|---|---|
| `sjsonnet` | `suites/sjsonnet.py` | 12-case default-heap suite (`startup/-e1`, `rw/*`, `perf/*`, `go/*`, `Fib(32)`) with SHA-256 verification + `16M -> 12G` 11-tier ladder on `rw/kube-prometheus` & `rw/graalvm` |
| `http4s` | `suites/http4s_doubling.py` | `16M -> 12G` 11-tier 2× doubling ladder & high-concurrency keep-alive sweep (`--concurrencies`, `--load-tool auto\|http_load_bench\|wrk`, auto `RLIMIT_NOFILE` elevation, optional `--abba`, continuous RSS steady-state drift + `GC_HELIX_MEMORY_SUMMARY_ON_EXIT=1`), raw Helix/Commix STW breakdown (`STWp99`, `STWmax`, `WrkMax`, `TTSPmx`), Top-5 pauses & parallel/card-scan skew warning count |
| `grpc` | `suites/stress.py` | HTTP/2 + Protobuf Unary (`echo`, `nested`), Server Streaming (`server_stream`), Bidi Streaming (`bidi_stream`) at c=8/16/32 across `64M,256M,1G` (warmup 5s + 60s × 3 rounds median, ambient `GC_HELIX_*` scrubbing, `--require-quiet-host`) |
| `scalafmt` | `suites/stress.py` | Multi-threaded `scalafmt --test` over 120 repository `.scala` files at `128M` & `512M`, verifying rc & normalized SHA-256 match |
| `actor_vt` | `suites/actor_vt.py` | Two strictly separate sub-benchmark processes: (1) Pekko-style MPSC `ActorPingPong` scaling `1M actors / GiB` (`64M -> 64k`, `256M_tight -> 1M`, `1G -> 1M` .. `12G -> 12M`), and (2) real `delimcc_oneshot` parked `VtPingPong` with periodic SATB unpark storms & stack-exclusive anchor checks (RAM/page-size capped) |
| `medium_buf` | `suites/medium_buf.py` | Bimodal `(0.55R, 0.72R, 1.18R, 1.56R)` Pekko Streams / Kafka / Columnar `Array[Byte]` (`OLD_LEAF`) + `Array[AnyRef]` batch-index buffer pool across `64M, 256M, 1G, 4G` (Helix 4× Logical Medium Super-Regions vs Commix: throughput MB/s, peak RSS, STW/TTSP, zero corruptions) |
| `game_loop` | `suites/game_loop.py` | Real-time 50/60/120 FPS game-engine frame loop across Playdate-class (`16M`, `GC_NPROCS=1`, 50 FPS `20 ms`), mobile (`32M`, 60 FPS), handheld (`64M`, 120 FPS), console (`256M`, 120 FPS), and desktop (`1G`, 120 FPS) comparing `Helix Performance`, `Helix Eco`, and `Commix` on Frame P50/P99/P99.9/Max, 1%/0.1% Low FPS, Dropped Frames, post-menu Wakeup Frame, and STW/TTSP |
| `ceiling` | `suites/destructive_ceiling.py` | Uncapped `1x -> 2x -> 3x -> 4x -> ...` coarse escalation switching to `+10%` (`+0.1x`) fine-step backoff upon first failure, followed by a `<= 99%` recovery stage verifying `< 1 ms` max STW snap-back across `http4s`, `grpc` (`ghz` / `h2_grpc_loadgen`), and `actor_vt` (`vtPingPongHelix`) on `16M..12G` (`>= 60s/stage` enforced by default) |
| `fuzz` | `suites/fuzz.py` | Randomly samples valid Waves 0–2B.4 parameters (`GC_INITIAL_HEAP_SIZE`, `GC_MAXIMUM_HEAP_SIZE`, `GC_HELIX_REGION_SIZE`, `GC_NPROCS`, young ratios, old trigger, tenuring age, groups up to 32, periodic GC, THP, `POWER_MODE`, `SOFT_MAX_HEAP_SIZE`, `MAX_YOUNG_SIZE`, `INTENSITY`, `PRETOUCH`) across all 5 workloads (`grpc`, `scalafmt`, `medium_buf`, `game_loop`, `sjsonnet`) under strict RAM caps (`min(ram_fraction * effective_ram, max_heap_cap_gb)`), supporting `--checkmark`, `--verify`, `--quarantine`, `--race-jitter`, `--stress-evac`, and `--max-stw-ms` |

Presets in `./bench/helix/run.py`:
- `--preset quick`: `sjsonnet` (5 reps, 5 tiers), `http4s` (`16M,32M,64M,128M,4G,12G`), `scalafmt` (1 round, Helix only), `game_loop` (3 tiers, 240 frames).
- `--preset standard` *(default — mandatory per-Wave gate)*: all 7 core suites — `sjsonnet` (full 11-tier) + `http4s` (full 11-tier) + `grpc` (all 4 HTTP/2 gRPC scenes) + `scalafmt` + `actor_vt` + `medium_buf` + `game_loop`.
- `--preset full`: `standard` + `fuzz`.

---

## Binary & Fixture Discovery (Env Vars & CLI Overrides)

Every runner auto-discovers binaries under `target/Release/` and can be overridden via CLI flags or environment variables (relative paths are resolved automatically):

| Target | CLI Flag (`run.py` / suite) | Environment Variable | Default Auto-Discovery |
|---|---|---|---|
| sjsonnet Helix | `--sjsonnet-helix-bin` / `--helix-bin` | `HELIX_SJSONNET_BIN` | `target/Release/bench_head_vs_commix/sjsonnetHelix/...` |
| sjsonnet Commix | `--sjsonnet-commix-bin` / `--commix-bin` | `COMMIX_SJSONNET_BIN` | `target/Release/bench_head_vs_commix/sjsonnetCommix/...` |
| sjsonnet realworld fixtures | `--realworld-dir` | `HELIX_SJSONNET_REALWORLD_DIR` | `target/Release/sjsonnet_realworld_bench` (optional; falls back cleanly to built-in cases if absent) |
| sjsonnet bench/resources | `--bench-dir` | `HELIX_SJSONNET_BENCH_DIR` | `target/Release/sjsonnet_bench_resources`, `~/sjsonnet/bench/resources` |
| jrsonnet reference *(optional)* | `--jrsonnet-bin` | `HELIX_JRSONNET_BIN` | `~/jrsonnet/target/release/jrsonnet` |
| http4s Helix server | `--http4s-helix-bin` / `--helix-bin` | `HELIX_SRV` | `target/Release/bench_head_vs_commix/httpHelix/...` |
| http4s Commix server | `--http4s-commix-bin` / `--commix-bin` | `COMMIX_SRV` | `target/Release/bench_head_vs_commix/httpCommix/...` |
| http4s load generator | `--load-bin` | `HTTP_LOAD_BIN` | `target/Release/http_load_bench` |
| gRPC / scalafmt binaries | auto-discovered | — | `target/Release/helix_stress_suite/{grpcHelix,grpcCommix,scalafmtHelix,scalafmtCommix}` & `h2_grpc_loadgen` |

---

## Outputs & Red-Line Verdict Gate

Each invocation of `./bench/helix/run.py --tag <TAG>` writes to `target/Release/helix_bench_results/<TAG>/`:

- `sjsonnet.json` + `sjsonnet.log`
- `http4s.json` + `http4s.log`
- `stress.json` + `stress.log`
- `fuzz.json` + `fuzz.log`
- `summary.json` — machine-readable aggregate consumed by `--compare <PREV_DIR>`
- `summary.md` — single-screen ~25-line scoreboard table across all suites + deltas (`--compact` prints this directly while keeping full raw logs in `*.log`)

### Pass / Fail Red Lines (Default `--max-stw-ms 1.0`)

1. **STW Red Line**: Every non-OOM Helix tier across all suites must satisfy `STWmax <= 1.0 ms` (measuring both `STW Work` and `TTSP` from raw `GC_STATS_FILE` CSV — never approximated).
2. **Zero Non-OOM Full-STW Collapses**: `full_stw_count == 0` on every tier where the heap fits the live set.
3. **Zero Errors & Exact Output**: `0` crashes, `0` timeouts, `0` HTTP/gRPC errors or payload mismatches, and identical `SHA-256` output between Helix and Commix.
4. **Physical RAM Safety**: On hosts or containers with smaller effective RAM (macOS `sysctl hw.memsize`, Linux `/proc/meminfo` clamped by cgroup v1/v2 limits), doubling tiers above `85%` of effective RAM are marked `SKIP_RAM` (override with `--allow-oversubscribe`), and `fuzz.py` strictly caps every trial to `min(ram_fraction * RAM, max_heap_cap_gb)`.
5. **Baseline Gate (`--compare`)**: When `--compare <prev_dir>` is provided, `run.py` prints side-by-side deltas and exits non-zero if any red line fails or `sjsonnet` geomean regresses by `> 0.01x` vs the previous baseline.

---

## Interpreting Raw GC CSV Diagnostics

- **High `WrkMax` + Low `TTSPmx`**: Work inside STW (root scan, SATB final-mark drain, inline reclaim, or `evacAbort` rescue). Check `top_pauses` in `http4s.json` / `stress.json` to identify the exact phase (`young_stw`, `old_mark_stw`, `old_group_stw`, `full_stw`).
- **Low `WrkMax` + High `TTSPmx`**: A mutator took too long to reach a safepoint (e.g., CPU starvation by chasing concurrent GC workers, long un-polled loop/assist, or OS VM lock contention).
- **Cumulative Young & SATB Telemetry (`gc_summary` & `satb_fallback`)**: `GC_STATS_FILE` emits `satb_fallback,old_mark_predrain,<start_ns>,<unacked>,<unmgd_pending>,<wait_ns>` on ragged SATB handshake bailouts and `gc_summary,young_gc,<now_ns>,<yc_count>,<total_promoted_bytes>,<satb_fallbacks>` on batch/exit flushes so fast `< 8 ms` Young cycles omitted from `[HELIX_DIAG_YC]` are still 100% accounted for without stderr I/O overhead.
- **Low-Promotion Long-Soak Old-GC Verification**: On `128M` (`512` regions), a low-promotion workload (~`18 KB/s` in `http4s-wrk`) promotes ~`64 MB` (`~51%`) over 60 minutes, remaining below the production `GC_HELIX_OLD_TRIGGER_RATIO=0.65` (`332` regions) threshold. Pass `--old-trigger-ratio 0.35` to `http4s_doubling.py`, `stress.py`, or `run.py` under continuous load (or `--periodic-gc-sec <sec>` when idle gaps occur between traffic bursts, since `GC_HELIX_PERIODIC_GC_SEC` measures idle elapsed time since `lastAnyGcEndNs`) to exercise Old-GC reclamation without altering production defaults.
- **Commix CSV**: Flushed async-signal-safely across `SIGINT`, `SIGTERM`, and normal `return`, and parsed accurately per STW cycle (`gc_thread == -1`: `stop_mutators + wait_sweep + mark + nullify`), excluding concurrent background `concmark`/`concsweep` batches.

### Forensic STW/TTSP Classifier & Low-Core Regression Gate (`scripts/check-helix-ttsp-gate.py`)

When investigating STW/TTSP outliers or gating low-core (`2 vCPU`, `128M`) streaming/unary workloads, enable `GC_HELIX_DIAG_STW_US=<threshold_us>` (zero overhead when unset) and use `scripts/check-helix-ttsp-gate.py`:

```bash
# 1. Fast deterministic unit self-test (wired into check-helix-static-gates.sh)
./scripts/check-helix-ttsp-gate.py --self-test

# 2. Offline root-cause attribution over any *.gc.csv + *.stderr.log directory
./scripts/check-helix-ttsp-gate.py --analyze-dir target/Release/helix_stress_suite/results/run_xxx

# 3. Live 2-CPU 128M 3-round 60s regression gate (quiet-host exit 3, ambient env scrub, freshness check, protects echo_c32 QPS + enforces STW/TTSP/zero-storm red lines)
./scripts/check-helix-ttsp-gate.py --run-gate --require-quiet-host --strict-freshness \
  --heap 128M --nprocs 2 --rounds 3 --duration 60 \
  --scenes echo,nested,server_stream --concurrencies 8,32 \
  --max-stw-p99-ms 1.5 --max-ttsp-ms 1.5 --max-work-ms 1.5
```

