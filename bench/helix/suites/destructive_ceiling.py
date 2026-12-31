#!/usr/bin/env python3
# Licensed to the Apache Software Foundation (ASF) under one or more
# contributor license agreements. See the NOTICE file distributed with
# this work for additional information regarding copyright ownership.
# The ASF licenses this file to You under the Apache License, Version 2.0
# (the "License"); you may not use this file except in compliance with
# the License. You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Repeatable Destructive Auto-Step Ceiling Suite for Helix GC (16M -> 12G).

Drives unbounded coarse escalation (`1x -> 2x -> 3x -> 4x -> ...`, never capped
at 200%) with automatic `+10%` (`+0.1x`) backoff localization upon first SLO or
stability failure, followed by a `<= 99%` recovery stage verifying sub-1 ms max
STW snap-back across three pluggable production workloads:

  1. `http4s`   : HTTP/1.1 keep-alive service (`http_pace_loadgen` / `http_load_bench` / `wrk`)
  2. `grpc`     : HTTP/2 + Protobuf gRPC service (`ghz --format json` / `h2_grpc_loadgen`)
  3. `actor_vt` : Real `delimcc_oneshot` parked Virtual Threads (`vtPingPongHelix`)

Enforces `>= 60s` per stage by default (unless `--allow-short-stage` is passed
for smoke checks), bounds the `16M..12G` heap ladder to 85% of effective
host/container RAM (unless `--allow-oversubscribe`), scrubs ambient `GC_HELIX_*`
variables, and emits structured JSON + Markdown reports under
`target/Release/helix_bench_results/`.
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

BENCH_ROOT = Path(__file__).resolve().parent.parent
if str(BENCH_ROOT) not in sys.path:
    sys.path.insert(0, str(BENCH_ROOT))

from lib.common import (
    BENCH_EXIT_INCONCLUSIVE,
    check_quiet_host,
    detect_effective_ram_bytes,
    ensure_fd_limit,
    find_stale_helix_binaries,
    parse_gc_stats_csv,
    parse_helix_memory_summary,
    parse_helix_skew_warnings,
    parse_size_bytes,
    parse_wrk_output,
    pick_free_port,
    probe_host_cpu_budget,
    run_with_peak_rss,
    sample_rss_mb,
    sanitize_helix_bench_env,
    tcp_port_open,
)
from lib.escalator import (
    CeilingEscalator,
    DEFAULT_MIN_STAGE_SEC,
    FULL_HEAP_LADDER,
    HEAP_LADDER_BY_LABEL,
    ProcStatSampler,
    SloThresholds,
    StepObservation,
    filter_heap_ladder_for_ram,
    parse_gc_csv_delta,
    parse_ghz_json_output,
    validate_stage_duration,
)

REPO_ROOT = BENCH_ROOT.parent.parent


def _gc_clock_ns() -> int:
    """Return timestamp matching Time_current_nanos() (`gc/shared/Time.c`)."""
    for clk_name in (
        "CLOCK_MONOTONIC_RAW",
        "CLOCK_MONOTONIC_PRECISE",
        "CLOCK_MONOTONIC",
    ):
        clk = getattr(time, clk_name, None)
        if clk is not None:
            try:
                return time.clock_gettime_ns(clk)
            except OSError:
                continue
    return 0
BENCH_DIR = REPO_ROOT / "target" / "Release" / "bench_head_vs_commix"
STRESS_DIR = REPO_ROOT / "target" / "Release" / "helix_stress_suite"
ACTOR_DIR = REPO_ROOT / "target" / "Release" / "helix_actor_vt_bench"
WORK_DIR = REPO_ROOT / "target" / "Debug" / "ceiling_runs"
DEFAULT_OUT = (
    REPO_ROOT / "target" / "Release" / "helix_bench_results" / "destructive_ceiling.json"
)
VALID_WORKLOADS = ("http4s", "grpc", "actor_vt")


def _first_executable(candidates: Sequence[Optional[Path]]) -> Optional[Path]:
    for cand in candidates:
        if cand is None:
            continue
        p = cand.expanduser()
        if p.exists() and p.is_file() and os.access(p, os.X_OK):
            return p.resolve()
    return None


def _first_existing_file(candidates: Sequence[Optional[Path]]) -> Optional[Path]:
    for cand in candidates:
        if cand is None:
            continue
        p = cand.expanduser()
        if p.exists() and p.is_file():
            return p.resolve()
    return None


def _discover_binaries(args: argparse.Namespace) -> Dict[str, Optional[Path]]:
    http_srv = _first_executable(
        [
            Path(args.http4s_bin) if args.http4s_bin else None,
            Path(os.environ["HELIX_SRV"]) if os.environ.get("HELIX_SRV") else None,
            BENCH_DIR / "httpHelix" / "target" / "scala-3.3.9" / "httphelix",
            BENCH_DIR / "httpHelix_bin",
        ]
    )
    grpc_srv = _first_executable(
        [
            Path(args.grpc_bin) if args.grpc_bin else None,
            Path(os.environ["HELIX_GRPC_BIN"]) if os.environ.get("HELIX_GRPC_BIN") else None,
            STRESS_DIR / "grpcHelix" / "target" / "scala-3.3.9" / "grpchelix",
        ]
    )
    vt_bin = _first_executable(
        [
            Path(args.vt_bin) if args.vt_bin else None,
            Path(os.environ["HELIX_VT_BIN"]) if os.environ.get("HELIX_VT_BIN") else None,
            ACTOR_DIR / "vtPingPongHelix",
        ]
    )
    http_pace = _first_executable(
        [
            Path(args.http_pace_bin) if args.http_pace_bin else None,
            STRESS_DIR / "http_pace_loadgen",
        ]
    )
    http_load = _first_executable(
        [
            Path(args.http_load_bin) if args.http_load_bin else None,
            Path(os.environ["HTTP_LOAD_BIN"]) if os.environ.get("HTTP_LOAD_BIN") else None,
            REPO_ROOT / "target" / "Release" / "http_load_bench",
        ]
    )
    wrk_bin = Path(shutil.which("wrk")).resolve() if shutil.which("wrk") else None

    ghz_candidates: List[Optional[Path]] = [
        Path(args.ghz_bin) if args.ghz_bin else None,
        Path(shutil.which("ghz")) if shutil.which("ghz") else None,
        Path.home() / ".local" / "bin" / "ghz",
        Path.home() / "go" / "bin" / "ghz",
    ]
    ghz_bin = _first_executable(ghz_candidates)
    h2_loadgen = _first_executable(
        [STRESS_DIR / "h2_grpc_loadgen" / "target" / "release" / "h2_grpc_loadgen"]
    )
    proto_file = _first_existing_file(
        [
            Path(args.proto) if args.proto else None,
            BENCH_ROOT / "workloads" / "grpc" / "bench.proto",
            STRESS_DIR / "bench.proto",
        ]
    )
    return {
        "http4s_srv": http_srv,
        "grpc_srv": grpc_srv,
        "vt_bin": vt_bin,
        "http_pace_loadgen": http_pace,
        "http_load_bench": http_load,
        "wrk": wrk_bin,
        "ghz": ghz_bin,
        "h2_grpc_loadgen": h2_loadgen,
        "proto": proto_file,
    }


def _select_http_tool(
    requested: str, bins: Dict[str, Optional[Path]]
) -> Tuple[str, Optional[Path]]:
    if requested == "http_pace_loadgen":
        return "http_pace_loadgen", bins["http_pace_loadgen"]
    if requested == "http_load_bench":
        return "http_load_bench", bins["http_load_bench"]
    if requested == "wrk":
        return "wrk", bins["wrk"]
    for name in ("http_pace_loadgen", "http_load_bench", "wrk"):
        if bins[name] is not None:
            return name, bins[name]
    return "http_pace_loadgen", None


def _select_grpc_tool(
    requested: str, bins: Dict[str, Optional[Path]]
) -> Tuple[str, Optional[Path]]:
    if requested == "ghz":
        return "ghz", bins["ghz"] if bins["proto"] is not None else None
    if requested == "h2_grpc_loadgen":
        return "h2_grpc_loadgen", bins["h2_grpc_loadgen"]
    if bins["ghz"] is not None and bins["proto"] is not None:
        return "ghz", bins["ghz"]
    if bins["h2_grpc_loadgen"] is not None:
        return "h2_grpc_loadgen", bins["h2_grpc_loadgen"]
    return "ghz", None


def _tier_params(tier_label: str) -> Tuple[int, str]:
    """Return `(sessions, default_old_trigger_ratio)` for any heap tier label."""
    if tier_label in HEAP_LADDER_BY_LABEL:
        _, _, sessions, trig = HEAP_LADDER_BY_LABEL[tier_label]
        return sessions, trig
    sz = parse_size_bytes(tier_label)
    if sz >= 8 * (1024 ** 3):
        return 2_097_152, "0.28"
    if sz >= 1 * (1024 ** 3):
        return 262_144, "0.35"
    if sz >= 128 * (1024 ** 2):
        return 16_384, "0.38"
    return 4_096, "0.40"


def _vt_params_for_tier(tier_label: str, effective_ram_bytes: int) -> Tuple[int, int]:
    """Choose `(num_vts, base_active_pairs)` scaled to heap tier and physical RAM."""
    sz_mb = max(16.0, parse_size_bytes(tier_label) / (1024.0 * 1024.0))
    if sz_mb <= 32.0:
        num_vts, base_pairs = 512, 16
    elif sz_mb <= 64.0:
        num_vts, base_pairs = 1_000, 32
    elif sz_mb <= 256.0:
        num_vts, base_pairs = 4_000, 64
    elif sz_mb <= 1024.0:
        num_vts, base_pairs = 12_000, 64
    elif sz_mb <= 4096.0:
        num_vts, base_pairs = 32_000, 96
    else:
        num_vts, base_pairs = 64_000, 128
    # Cap VT count so heap + per-VT native stack pages stay within 85% of RAM.
    try:
        page_sz = int(os.sysconf("SC_PAGESIZE"))
    except Exception:
        page_sz = 16384 if sys.platform == "darwin" else 4096
    stack_per_vt = max(65536, page_sz * 4)
    if effective_ram_bytes > 0:
        tier_bytes = parse_size_bytes(tier_label)
        heap_headroom = max(0, int(effective_ram_bytes * 0.85) - int(tier_bytes * 1.06))
        vt_budget = min(int(effective_ram_bytes * 0.30), heap_headroom)
        max_vts_ram = max(256, int(vt_budget // stack_per_vt))
        num_vts = min(num_vts, max_vts_ram)
    base_pairs = max(4, min(base_pairs, num_vts // 8))
    return num_vts, base_pairs


def _terminate_proc(proc: Optional[subprocess.Popen]) -> None:
    if proc is None or proc.poll() is not None:
        return
    for sig, wait_s in ((signal.SIGINT, 3.0), (signal.SIGTERM, 3.0)):
        if proc.poll() is not None:
            return
        try:
            proc.send_signal(sig)
            proc.wait(timeout=wait_s)
            return
        except (OSError, subprocess.TimeoutExpired):
            continue
    if proc.poll() is None:
        try:
            proc.kill()
            proc.wait(timeout=5.0)
        except Exception:
            pass


def _wait_server_ready(
    proc: subprocess.Popen,
    port: int,
    stdout_path: Path,
    banner: bytes,
    timeout_s: float = 30.0,
) -> bool:
    deadline = time.monotonic() + timeout_s
    while time.monotonic() < deadline:
        if proc.poll() is not None:
            return False
        if stdout_path.exists():
            try:
                if banner in stdout_path.read_bytes():
                    return True
            except OSError:
                pass
        if tcp_port_open("127.0.0.1", port, timeout_s=0.15):
            return True
        time.sleep(0.05)
    return False


def _format_step_line(label: str, rec: Dict[str, Any]) -> str:
    verdict = "PASS" if rec["passed"] else f"FAIL({','.join(rec['reasons'])})"
    flags = f" WARN[{','.join(rec['diag_flags'])}]" if rec.get("diag_flags") else ""
    rss_span = (
        f"{rec['rss_min_mb']:.0f}..{rec['rss_max_mb']:.0f}M"
        if rec.get("rss_min_mb", 0.0) > 0.0 and rec.get("rss_max_mb", 0.0) > 0.0
        else f"{rec.get('rss_mb', 0.0):.1f}M"
    )
    return (
        f"[{label}] {rec['phase']:8s} {rec['multiplier']:6.2f}x "
        f"tgt={rec['target_rps']:7.0f} c={rec['concurrency']:3d} -> "
        f"qps={rec['achieved_rps']:8.1f} RT(p50={rec['p50_ms']:5.2f} p99={rec['p99_ms']:6.2f} max={rec['max_rt_ms']:6.2f}ms) | "
        f"STW n={rec['stw_events']:4d}(Y={rec['young_cnt']}/O={rec['old_cnt']}/F={rec['full_stw_count']}) "
        f"p99={rec['stw_p99_ms']:5.3f} max={rec['stw_max_ms']:5.3f}ms ttsp={rec['ttsp_max_ms']*1000.0:6.1f}us "
        f"stall={rec['alloc_stalls']}({rec['alloc_stall_ms']:.0f}ms) "
        f"rss={rss_span} fltPk={rec['minflt_peak_s']}/s | {verdict}{flags}"
    )


def _run_network_tier(
    workload: str,
    tier_label: str,
    srv_bin: Path,
    tool_name: str,
    tool_bin: Path,
    proto_file: Optional[Path],
    args: argparse.Namespace,
    base_env: Dict[str, str],
    slo: SloThresholds,
    stage_sec: int,
) -> Dict[str, Any]:
    """Run one heap tier for `http4s` or `grpc` with automatic crash-restart."""
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    sessions, default_trig = _tier_params(tier_label)
    old_trig = str(args.old_trigger_ratio) if args.old_trigger_ratio > 0.0 else default_trig
    tag = f"ceil_{workload}_{tier_label}"
    label = f"{workload}:{tier_label}"

    state: Dict[str, Any] = {
        "proc": None,
        "sampler": None,
        "port": 0,
        "csv_path": None,
        "stdout_path": None,
        "stderr_path": None,
        "out_fp": None,
        "err_fp": None,
        "csv_cursor": 0,
        "restarts": 0,
        "stderr_accum": [],
    }

    def _stop_server() -> None:
        if state["sampler"] is not None:
            state["sampler"].stop()
            state["sampler"] = None
        _terminate_proc(state["proc"])
        state["proc"] = None
        for fp_key in ("out_fp", "err_fp"):
            if state[fp_key] is not None:
                try:
                    state[fp_key].close()
                except Exception:
                    pass
                state[fp_key] = None
        if state["stderr_path"] is not None and state["stderr_path"].exists():
            try:
                state["stderr_accum"].append(
                    state["stderr_path"].read_text(errors="replace")
                )
            except OSError:
                pass

    def _start_server(instance_idx: int) -> bool:
        _stop_server()
        port = pick_free_port()
        csv_path = WORK_DIR / f"{tag}_i{instance_idx}.gc.csv"
        stdout_path = WORK_DIR / f"{tag}_i{instance_idx}.stdout.log"
        stderr_path = WORK_DIR / f"{tag}_i{instance_idx}.stderr.log"
        for p in (csv_path, stdout_path, stderr_path):
            if p.exists():
                p.unlink()

        env = dict(base_env)
        env["TMPDIR"] = str(WORK_DIR)
        env["GC_INITIAL_HEAP_SIZE"] = tier_label
        env["GC_MAXIMUM_HEAP_SIZE"] = tier_label
        env["GC_HELIX_OLD_TRIGGER_RATIO"] = old_trig
        env["GC_HELIX_MEMORY_SUMMARY_ON_EXIT"] = "1"
        env["GC_STATS_FILE"] = str(csv_path)
        env["SCALANATIVE_GC_LOG_LEVEL"] = "WARNING"

        if workload == "grpc":
            srv_cmd = [str(srv_bin), str(port), str(min(sessions, 65536)), str(args.grpc_blob_size)]
            banner = b"GRPC_READY"
        else:
            srv_cmd = [str(srv_bin), str(port), str(sessions)]
            banner = b"READY"
        if args.server_cpus and shutil.which("taskset"):
            srv_cmd = ["taskset", "-c", args.server_cpus] + srv_cmd

        out_fp = stdout_path.open("wb")
        err_fp = stderr_path.open("wb")
        proc = subprocess.Popen(srv_cmd, env=env, stdout=out_fp, stderr=err_fp)
        state.update(
            {
                "proc": proc,
                "port": port,
                "csv_path": csv_path,
                "stdout_path": stdout_path,
                "stderr_path": stderr_path,
                "out_fp": out_fp,
                "err_fp": err_fp,
                "csv_cursor": 0,
            }
        )
        startup_timeout = 120.0 if parse_size_bytes(tier_label) >= (4 * (1024 ** 3)) else 30.0
        if not _wait_server_ready(proc, port, stdout_path, banner, timeout_s=startup_timeout):
            _stop_server()
            return False
        sampler = ProcStatSampler(proc.pid)
        sampler.start()
        state["sampler"] = sampler
        return True

    def _run_client(mult: float, dur_s: int) -> Dict[str, Any]:
        port = state["port"]
        # Floor concurrency at 1 (not base_conns) so sub-1x FINE10 and <=99%
        # recovery steps scale down accurately for unpaced drivers too.
        raw_conns = max(1, int(round(args.base_conns * max(0.05, mult))))
        conns = min(args.max_conns, raw_conns)
        target_rps = float(max(1, int(round(args.base_rps * max(0.05, mult)))))
        unpaced = False
        if workload == "grpc" and tool_name == "ghz":
            h2_conns = max(1, min(conns, 64))
            if args.grpc_method == "Echo":
                call = "helix.bench.StressService.EchoUnary"
                data = json.dumps(
                    {
                        "seq": 1,
                        "payload": "HelixGC-gRPC-Ceiling-Stress-Payload-0123456789abcdef",
                        "tag": "ceil",
                    }
                )
            elif args.grpc_method == "ServerStream":
                call = "helix.bench.StressService.ServerStream"
                data = json.dumps({"stream_id": 7, "count": 16, "payload_bytes": 128})
            else:
                call = "helix.bench.StressService.NestedDtoUnary"
                data = json.dumps(
                    {
                        "req_id": 42,
                        "tenant": "helix-ceiling",
                        "customer": {
                            "id": "cust-42",
                            "name": "Helix Bench",
                            "address": {
                                "city": "Zurich",
                                "street": "Main 1",
                                "postal": "8001",
                            },
                            "roles": ["admin", "ops"],
                        },
                        "items": [
                            {
                                "sku": "sku-1",
                                "title": "Widget",
                                "qty": 2,
                                "price_cents": 1999,
                                "attrs": [{"key": "tier", "value": "gold"}],
                            },
                            {
                                "sku": "sku-2",
                                "title": "Gadget",
                                "qty": 1,
                                "price_cents": 4999,
                                "attrs": [{"key": "region", "value": "eu"}],
                            },
                        ],
                        "tags": ["ceiling", "grpc"],
                    }
                )
            cmd = [
                str(tool_bin),
                "--insecure",
                "--proto",
                str(proto_file),
                "--call",
                call,
                "-d",
                data,
                "--rps",
                str(int(target_rps)),
                "-z",
                f"{dur_s}s",
                # PITFALL: ghz defaults to --duration-stop=close, which closes active
                # sockets at timer expiry and produces false client-side Unavailable errors.
                "--duration-stop",
                "wait",
                "-c",
                str(conns),
                "--connections",
                str(h2_conns),
                "--timeout",
                "5s",
                "--format",
                "json",
                f"127.0.0.1:{port}",
            ]
        elif workload == "grpc" and tool_name == "h2_grpc_loadgen":
            h2_conns = max(1, min(conns, 32))
            mode_map = {"Echo": "echo", "Nested": "nested", "ServerStream": "server_stream"}
            target_rps = 0.0  # Unpaced concurrency driver
            unpaced = True
            cmd = [
                str(tool_bin),
                "--addr",
                f"127.0.0.1:{port}",
                "--mode",
                mode_map.get(args.grpc_method, "nested"),
                "--concurrency",
                str(conns),
                "--conns",
                str(h2_conns),
                "--warmup",
                "1",
                "--duration",
                str(dur_s),
            ]
        elif tool_name == "http_pace_loadgen":
            cmd = [
                str(tool_bin),
                "--host",
                "127.0.0.1",
                "--port",
                str(port),
                "--path",
                args.http_path,
                "--conns",
                str(conns),
                "--rps",
                str(int(target_rps)),
                "--warmup",
                "1",
                "--duration",
                str(dur_s),
            ]
        elif tool_name == "wrk":
            threads = max(1, min(4, conns))
            target_rps = 0.0  # Unpaced concurrency driver
            unpaced = True
            cmd = [
                str(tool_bin),
                "-t",
                str(threads),
                "-c",
                str(conns),
                "-d",
                f"{dur_s}s",
                "--latency",
                f"http://127.0.0.1:{port}{args.http_path}",
            ]
        else:
            target_rps = 0.0  # http_load_bench is concurrency-driven
            unpaced = True
            cmd = [
                str(tool_bin),
                "127.0.0.1",
                str(port),
                args.http_path,
                str(conns),
                str(dur_s),
                "1",
            ]

        if args.client_cpus and shutil.which("taskset"):
            cmd = ["taskset", "-c", args.client_cpus] + cmd

        driver_saturated = unpaced and (conns >= args.max_conns)
        cproc = subprocess.Popen(
            cmd,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        deadline = time.monotonic() + dur_s + 45.0
        aborted_reason = ""
        while cproc.poll() is None:
            if state["proc"] is not None and state["proc"].poll() is not None:
                aborted_reason = f"server_exited(rc={state['proc'].returncode})"
                _terminate_proc(cproc)
                break
            if time.monotonic() > deadline:
                aborted_reason = f"client_timeout({dur_s + 45}s)"
                _terminate_proc(cproc)
                break
            time.sleep(0.1)
        try:
            raw_out, raw_err_txt = cproc.communicate(timeout=5.0)
        except subprocess.TimeoutExpired:
            _terminate_proc(cproc)
            raw_out, raw_err_txt = "", aborted_reason or "client_comm_timeout"

        if aborted_reason:
            return {
                "target_rps": target_rps,
                "concurrency": conns,
                "achieved_rps": 0.0,
                "p50_ms": 9999.0,
                "p95_ms": 9999.0,
                "p99_ms": 9999.0,
                "p999_ms": 9999.0,
                "max_rt_ms": 9999.0,
                "errors": 1,
                "driver_saturated": driver_saturated,
                "raw_err": aborted_reason,
            }
        cli_rc = cproc.returncode or 0
        if workload == "grpc" and tool_name == "ghz":
            gp = parse_ghz_json_output(raw_out)
            if not gp["parsed"] or cli_rc != 0:
                return {
                    "target_rps": target_rps,
                    "concurrency": conns,
                    "achieved_rps": 0.0,
                    "p50_ms": 9999.0,
                    "p95_ms": 9999.0,
                    "p99_ms": 9999.0,
                    "p999_ms": 9999.0,
                    "max_rt_ms": 9999.0,
                    "errors": max(1, gp.get("errors", 0)),
                    "driver_saturated": driver_saturated,
                    "raw_err": (raw_err_txt or raw_out).strip()[:200],
                }
            return {
                "target_rps": target_rps,
                "concurrency": conns,
                "achieved_rps": gp["rps"],
                "p50_ms": gp["p50_ms"],
                "p95_ms": gp["p95_ms"],
                "p99_ms": gp["p99_ms"],
                "p999_ms": gp["p999_ms"],
                "max_rt_ms": gp["max_ms"],
                "errors": gp["errors"],
                "driver_saturated": driver_saturated,
                "raw_err": str(gp["error_distribution"])[:160] if gp["errors"] > 0 else "",
            }

        if workload == "grpc" and tool_name == "h2_grpc_loadgen":
            line = raw_out.strip().splitlines()[-1] if raw_out.strip() else ""
            try:
                j = json.loads(line)
                errs = int(j.get("errors", 0)) + int(j.get("mismatches", 0))
                if cli_rc != 0 and errs == 0:
                    errs = 1
                return {
                    "target_rps": target_rps,
                    "concurrency": conns,
                    "achieved_rps": round(float(j.get("qps", 0.0)), 2),
                    "p50_ms": round(float(j.get("p50_ms", 0.0)), 3),
                    "p95_ms": round(float(j.get("p95_ms", 0.0)), 3),
                    "p99_ms": round(float(j.get("p99_ms", 0.0)), 3),
                    "p999_ms": round(float(j.get("p999_ms", j.get("p99_ms", 0.0))), 3),
                    "max_rt_ms": round(float(j.get("max_ms", 0.0)), 3),
                    "errors": errs,
                    "driver_saturated": driver_saturated,
                    "raw_err": "" if cli_rc == 0 else f"rc={cli_rc}",
                }
            except ValueError:
                return {
                    "target_rps": target_rps,
                    "concurrency": conns,
                    "achieved_rps": 0.0,
                    "p50_ms": 9999.0,
                    "p95_ms": 9999.0,
                    "p99_ms": 9999.0,
                    "p999_ms": 9999.0,
                    "max_rt_ms": 9999.0,
                    "errors": 1,
                    "driver_saturated": driver_saturated,
                    "raw_err": (raw_err_txt or raw_out).strip()[:200],
                }

        if tool_name == "http_pace_loadgen":
            line = raw_out.strip().splitlines()[-1] if raw_out.strip() else ""
            try:
                j = json.loads(line)
                errs = int(j.get("errors", 0))
                if cli_rc != 0 and errs == 0:
                    errs = 1
                return {
                    "target_rps": target_rps,
                    "concurrency": conns,
                    "achieved_rps": round(float(j.get("qps", 0.0)), 2),
                    "p50_ms": round(float(j.get("p50_ms", 0.0)), 3),
                    "p95_ms": round(float(j.get("p95_ms", j.get("p99_ms", 0.0))), 3),
                    "p99_ms": round(float(j.get("p99_ms", 0.0)), 3),
                    "p999_ms": round(float(j.get("p999_ms", j.get("p99_ms", 0.0))), 3),
                    "max_rt_ms": round(float(j.get("max_ms", 0.0)), 3),
                    "errors": errs,
                    "driver_saturated": driver_saturated,
                    "raw_err": "" if cli_rc == 0 else f"rc={cli_rc}",
                }
            except ValueError:
                return {
                    "target_rps": target_rps,
                    "concurrency": conns,
                    "achieved_rps": 0.0,
                    "p50_ms": 9999.0,
                    "p95_ms": 9999.0,
                    "p99_ms": 9999.0,
                    "p999_ms": 9999.0,
                    "max_rt_ms": 9999.0,
                    "errors": 1,
                    "driver_saturated": driver_saturated,
                    "raw_err": (raw_err_txt or raw_out).strip()[:200],
                }

        if tool_name == "wrk":
            wp = parse_wrk_output(raw_out)
            errs = wp["errors"] if (wp["parsed"] and cli_rc == 0) else max(1, wp["errors"])
            return {
                "target_rps": target_rps,
                "concurrency": conns,
                "achieved_rps": float(wp["rps_exact"]),
                "p50_ms": wp["avg_ms"],
                "p95_ms": wp["p99_ms"],
                "p99_ms": wp["p99_ms"],
                "p999_ms": wp["p99_ms"],
                "max_rt_ms": wp["max_ms"],
                "errors": errs,
                "driver_saturated": driver_saturated,
                "raw_err": "" if (wp["parsed"] and cli_rc == 0) else (raw_err_txt or raw_out).strip()[:200],
            }

        m_rps = re.search(r"RPS=(\d+(?:\.\d+)?)", raw_out)
        m_err = re.search(r"err=(\d+)", raw_out)
        m_p50 = re.search(r"p50=([0-9.]+)", raw_out)
        m_p95 = re.search(r"p95=([0-9.]+)", raw_out)
        m_p99 = re.search(r"p99=([0-9.]+)", raw_out)
        m_p999 = re.search(r"p99\.9=([0-9.]+)", raw_out)
        m_max = re.search(r"max=([0-9.]+)", raw_out)
        rps_val = float(m_rps.group(1)) if m_rps else 0.0
        errs = int(m_err.group(1)) if m_err else (0 if m_rps else 1)
        if cli_rc != 0 and errs == 0:
            errs = 1
        p99_val = float(m_p99.group(1)) if m_p99 else 0.0
        p50_val = float(m_p50.group(1)) if m_p50 else 0.0
        p95_val = float(m_p95.group(1)) if m_p95 else p99_val
        p999_val = float(m_p999.group(1)) if m_p999 else p99_val
        max_val = float(m_max.group(1)) if m_max else p999_val
        return {
            "target_rps": target_rps,
            "concurrency": conns,
            "achieved_rps": rps_val,
            "p50_ms": p50_val,
            "p95_ms": p95_val,
            "p99_ms": p99_val,
            "p999_ms": p999_val,
            "max_rt_ms": max_val,
            "errors": errs,
            "driver_saturated": driver_saturated,
            "raw_err": "" if (m_rps and cli_rc == 0) else (raw_err_txt or raw_out).strip()[:200],
        }

    prev_sigterm = signal.getsignal(signal.SIGTERM)
    def _on_sigterm(_signum: int, _frame: Any) -> None:
        _stop_server()
        raise SystemExit(143)
    signal.signal(signal.SIGTERM, _on_sigterm)

    try:
        if not _start_server(0):
            return {
                "workload": workload,
                "tier": tier_label,
                "tool": tool_name,
                "status": "SERVER_NOT_READY",
                "fine_ceiling_multiplier": 0.0,
                "recovery": {"executed": False, "passed": False, "reasons": ["server_not_ready"]},
                "steps": [],
            }

        # Short warmup pulse (0.5x for 2s) before starting Stage 1.
        _run_client(0.5, 2)
        time.sleep(0.35)
        state["csv_cursor"], _ = parse_gc_csv_delta(state["csv_path"], 0)
        state["sampler"].reset_window()

        def _restart_cb() -> bool:
            state["restarts"] += 1
            ok = _start_server(state["restarts"])
            if ok:
                _run_client(0.5, 2)
                time.sleep(0.35)
                state["csv_cursor"], _ = parse_gc_csv_delta(state["csv_path"], 0)
                state["sampler"].reset_window()
            return ok

        def _probe_cb(phase: str, mult: float) -> StepObservation:
            if phase in ("FINE10", "RECOVERY"):
                # Drain pause + stale stats flush boundary so prior cliff events
                # never contaminate FINE10 or RECOVERY telemetry.
                time.sleep(1.0)
                state["csv_cursor"], _ = parse_gc_csv_delta(
                    state["csv_path"], state["csv_cursor"]
                )
            stage_start_ns = _gc_clock_ns()
            state["sampler"].reset_window()
            cli = _run_client(mult, stage_sec)
            # Wait past HelixSynchronizer_FlushStatsIfStale interval (250ms) so
            # trailing <32 STW records flush before delta parsing.
            time.sleep(0.40)
            pstat = state["sampler"].snapshot_window()
            state["csv_cursor"], gc = parse_gc_csv_delta(
                state["csv_path"], state["csv_cursor"], min_start_ns=stage_start_ns
            )
            alive = state["proc"] is not None and state["proc"].poll() is None
            rss = sample_rss_mb(state["proc"].pid) if alive else 0.0
            return StepObservation(
                phase=phase,
                multiplier=mult,
                target_rps=cli["target_rps"],
                achieved_rps=cli["achieved_rps"],
                concurrency=cli["concurrency"],
                errors=cli["errors"],
                p50_ms=cli["p50_ms"],
                p95_ms=cli["p95_ms"],
                p99_ms=cli["p99_ms"],
                p999_ms=cli["p999_ms"],
                max_rt_ms=cli["max_rt_ms"],
                stw_events=gc["stw_events"],
                stw_p99_ms=gc["stw_p99_ms"],
                stw_max_ms=gc["stw_max_ms"],
                work_max_ms=gc["work_max_ms"],
                ttsp_max_ms=gc["ttsp_max_ms"],
                young_cnt=gc["young_cnt"],
                old_cnt=gc["old_cnt"],
                full_stw_count=gc["full_stw_count"],
                alloc_stalls=gc["alloc_stalls"],
                alloc_stall_ms=gc["alloc_stall_ms"],
                alloc_stall_wait_ms=gc["alloc_stall_wait_ms"],
                alloc_stall_assist_ms=gc["alloc_stall_assist_ms"],
                rss_mb=round(rss, 1),
                rss_min_mb=pstat["rss_min_mb"],
                rss_max_mb=pstat["rss_max_mb"],
                minflt_peak_s=pstat["minflt_peak_s"],
                cpu_u_avg_pct=pstat["cpu_u_avg_pct"],
                cpu_s_avg_pct=pstat["cpu_s_avg_pct"],
                server_alive=alive,
                driver_saturated=bool(cli.get("driver_saturated", False)),
                raw_err=cli["raw_err"],
            )

        esc = CeilingEscalator(
            slo=slo,
            safety_max_coarse_mult=args.max_coarse_mult,
            run_recovery=not args.skip_recovery,
        )
        res = esc.run(
            probe_fn=_probe_cb,
            restart_fn=_restart_cb,
            on_step=lambda rec: print(_format_step_line(label, rec), flush=True),
            on_phase_transition=lambda _ph, msg: print(f"  --> [{label}] {msg}", flush=True),
        )
    finally:
        _stop_server()
        signal.signal(signal.SIGTERM, prev_sigterm)

    stderr_txt = "\n".join(state["stderr_accum"])
    skew = parse_helix_skew_warnings(stderr_txt)
    mem_summary = parse_helix_memory_summary(stderr_txt)
    res.update(
        {
            "workload": workload,
            "tier": tier_label,
            "tool": tool_name,
            "stage_sec": stage_sec,
            "restarts": state["restarts"],
            "skew_warnings": skew["total"],
            "mem_summary": mem_summary,
            "status": "OK" if res["fine_ceiling_multiplier"] > 0.0 else "BELOW_1X",
        }
    )
    return res


def _run_vt_tier(
    tier_label: str,
    vt_bin: Path,
    args: argparse.Namespace,
    base_env: Dict[str, str],
    slo: SloThresholds,
    stage_sec: int,
    effective_ram_bytes: int,
) -> Dict[str, Any]:
    """Run one heap tier for `actor_vt` (`vtPingPongHelix`) escalation & recovery."""
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    _, default_trig = _tier_params(tier_label)
    old_trig = str(args.old_trigger_ratio) if args.old_trigger_ratio > 0.0 else default_trig
    num_vts, base_pairs = _vt_params_for_tier(tier_label, effective_ram_bytes)
    label = f"actor_vt:{tier_label}"
    step_counter = [0]
    stderr_accum: List[str] = []
    tier_bytes = parse_size_bytes(tier_label)
    init_heap_label = "1G" if tier_bytes >= (4 * (1024 ** 3)) else tier_label

    def _probe_vt(phase: str, mult: float) -> StepObservation:
        step_counter[0] += 1
        csv_path = WORK_DIR / f"ceil_vt_{tier_label}_s{step_counter[0]}.gc.csv"
        if csv_path.exists():
            csv_path.unlink()
        max_pairs = max(1, num_vts // 4)
        active_pairs = max(1, min(max_pairs, int(round(base_pairs * max(0.05, mult)))))
        unpark_burst_pct = max(1, min(50, int(round(max(1.0, mult)))))
        driver_saturated = (active_pairs >= max_pairs) and (unpark_burst_pct >= 50)

        env = dict(base_env)
        env["TMPDIR"] = str(WORK_DIR)
        env["GC_INITIAL_HEAP_SIZE"] = init_heap_label
        env["GC_MAXIMUM_HEAP_SIZE"] = tier_label
        env["GC_HELIX_OLD_TRIGGER_RATIO"] = old_trig
        env["GC_HELIX_MEMORY_SUMMARY_ON_EXIT"] = "1"
        env["GC_STATS_FILE"] = str(csv_path)
        env["SCALANATIVE_GC_LOG_LEVEL"] = "WARNING"

        cmd = [str(vt_bin), str(num_vts), str(stage_sec), str(active_pairs), str(unpark_burst_pct)]
        if args.server_cpus and shutil.which("taskset"):
            cmd = ["taskset", "-c", args.server_cpus] + cmd

        rc, peak_rss_mb, stdout_b, stderr_txt, timed_out = run_with_peak_rss(
            cmd, cwd=str(REPO_ROOT), env=env, timeout_s=stage_sec + 90.0
        )
        if stderr_txt:
            stderr_accum.append(stderr_txt)
        stdout_txt = stdout_b.decode("utf-8", "replace")
        parsed: Optional[Dict[str, Any]] = None
        for ln in reversed(stdout_txt.splitlines()):
            s = ln.strip()
            if s.startswith("RESULT_JSON "):
                try:
                    parsed = json.loads(s[len("RESULT_JSON ") :])
                except ValueError:
                    parsed = None
                break
        _, gc = parse_gc_csv_delta(csv_path, 0)
        alive = (not timed_out) and rc == 0 and parsed is not None
        corruptions = int(parsed.get("corruptions", 0)) if parsed is not None else 1
        msgs_per_sec = float(parsed.get("msgs_per_sec", 0.0)) if parsed is not None else 0.0
        return StepObservation(
            phase=phase,
            multiplier=mult,
            target_rps=0.0,
            achieved_rps=round(msgs_per_sec, 1),
            concurrency=active_pairs * 2,
            errors=0 if alive else 1,
            stw_events=gc["stw_events"],
            stw_p99_ms=gc["stw_p99_ms"],
            stw_max_ms=gc["stw_max_ms"],
            work_max_ms=gc["work_max_ms"],
            ttsp_max_ms=gc["ttsp_max_ms"],
            young_cnt=gc["young_cnt"],
            old_cnt=gc["old_cnt"],
            full_stw_count=gc["full_stw_count"],
            alloc_stalls=gc["alloc_stalls"],
            alloc_stall_ms=gc["alloc_stall_ms"],
            alloc_stall_wait_ms=gc["alloc_stall_wait_ms"],
            alloc_stall_assist_ms=gc["alloc_stall_assist_ms"],
            rss_mb=round(peak_rss_mb, 1),
            rss_max_mb=round(peak_rss_mb, 1),
            server_alive=alive,
            corruptions=corruptions,
            driver_saturated=driver_saturated,
            raw_err="" if alive else (stderr_txt.strip().splitlines()[-1] if stderr_txt.strip() else f"rc={rc}"),
            extra={"num_vts": num_vts, "active_pairs": active_pairs, "unpark_burst_pct": unpark_burst_pct},
        )

    esc = CeilingEscalator(
        slo=slo,
        safety_max_coarse_mult=args.max_coarse_mult,
        run_recovery=not args.skip_recovery,
    )
    res = esc.run(
        probe_fn=_probe_vt,
        restart_fn=lambda: True,
        on_step=lambda rec: print(_format_step_line(label, rec), flush=True),
        on_phase_transition=lambda _ph, msg: print(f"  --> [{label}] {msg}", flush=True),
    )
    all_stderr = "\n".join(stderr_accum)
    skew = parse_helix_skew_warnings(all_stderr)
    mem_summary = parse_helix_memory_summary(all_stderr)
    res.update(
        {
            "workload": "actor_vt",
            "tier": tier_label,
            "tool": "vtPingPongHelix",
            "stage_sec": stage_sec,
            "num_vts": num_vts,
            "base_active_pairs": base_pairs,
            "skew_warnings": skew["total"],
            "mem_summary": mem_summary,
            "status": "OK" if res["fine_ceiling_multiplier"] > 0.0 else "BELOW_1X",
        }
    )
    return res


def write_markdown_report(report: Dict[str, Any], md_path: Path) -> str:
    """Render a compact Markdown scoreboard for the destructive ceiling suite."""
    lines = [
        "# Helix GC Destructive Auto-Step Ceiling Report",
        "",
        f"- **Stage duration**: `{report['stage_sec']}s` (coarse `1x..Nx` -> `+10%` fine -> `<= {int(round(report['slo']['recovery_ratio'] * 100))}%` recovery)",
        f"- **Recovery STW Gate**: `<= {report['slo']['recovery_stw_max_ms']:g} ms`, `0` Full STW, `0` errors",
        f"- **Effective RAM**: `{report['effective_ram_gib']:.2f} GiB` (skipped tiers: `{[s['tier'] for s in report.get('skipped_tiers', [])]}`)",
        "",
        "| Workload | Heap | Tool | Coarse Pass | First Fail | Fine 10% Ceiling | Recovery Mult | Recovery STWmax | Recovery Gate |",
        "|---|---|---|---:|---:|---:|---:|---:|---|",
    ]
    for row in report.get("results", []):
        rec = row.get("recovery") or {}
        rec_gate = "PASS" if rec.get("passed") else ("SKIP" if not rec.get("executed") else "FAIL")
        first_fail = row.get("first_fine_failure") or row.get("first_coarse_failure")
        ff_str = f"{first_fail:.1f}x" if first_fail is not None else "cap"
        lines.append(
            f"| {row['workload']} | {row['tier']} | {row.get('tool', '-')} | "
            f"{row.get('coarse_pass_multiplier', 0.0):.1f}x | {ff_str} | "
            f"{row.get('fine_ceiling_multiplier', 0.0):.1f}x | "
            f"{rec.get('multiplier', 0.0):.2f}x | {rec.get('stw_max_ms', 0.0):.3f}ms | {rec_gate} |"
        )
    md = "\n".join(lines) + "\n"
    md_path.parent.mkdir(parents=True, exist_ok=True)
    md_path.write_text(md)
    return md


def run_suite_self_test() -> int:
    """End-to-end deterministic self-test across http4s, grpc, and actor_vt."""
    # 1. Verify >= 60s guard rejects short duration unless explicitly waived.
    try:
        validate_stage_duration(30, allow_short_stage=False)
        raise AssertionError("expected >=60s guard failure")
    except ValueError:
        pass

    # 2. Simulate full 3-workload escalation + recovery pipeline & verify JSON + Markdown output.
    slo = SloThresholds(recovery_ratio=0.95, recovery_stw_max_ms=1.0)
    cliffs = {"http4s": 3.35, "grpc": 4.25, "actor_vt": 2.65}
    sim_results: List[Dict[str, Any]] = []
    for wl, cliff in cliffs.items():
        for tier in ("16M", "1G"):
            esc = CeilingEscalator(slo=slo, safety_max_coarse_mult=20)
            res = esc.run(
                lambda ph, m, c=cliff: StepObservation(
                    phase=ph,
                    multiplier=m,
                    target_rps=2000.0 * m if wl != "actor_vt" else 0.0,
                    achieved_rps=(1950.0 if (ph == "RECOVERY" or m <= c) else 900.0) * m,
                    concurrency=max(8, int(round(8 * m))),
                    p99_ms=6.0 if (ph == "RECOVERY" or m <= c) else 60.0,
                    stw_p99_ms=0.45 if (ph == "RECOVERY" or m <= c) else 1.80,
                    stw_max_ms=0.78 if (ph == "RECOVERY" or m <= c) else 2.50,
                    full_stw_count=0 if (ph == "RECOVERY" or m <= c) else 1,
                )
            )
            res.update({"workload": wl, "tier": tier, "tool": f"sim_{wl}", "stage_sec": 60, "status": "OK"})
            sim_results.append(res)

    by_wl = {r["workload"]: r for r in sim_results if r["tier"] == "1G"}
    assert by_wl["http4s"]["coarse_pass_multiplier"] == 3.0
    assert by_wl["http4s"]["fine_ceiling_multiplier"] == 3.3
    assert by_wl["http4s"]["recovery"]["passed"] is True
    assert by_wl["grpc"]["coarse_pass_multiplier"] == 4.0
    assert by_wl["grpc"]["fine_ceiling_multiplier"] == 4.2
    assert by_wl["grpc"]["recovery"]["passed"] is True
    assert by_wl["actor_vt"]["coarse_pass_multiplier"] == 2.0
    assert by_wl["actor_vt"]["fine_ceiling_multiplier"] == 2.6
    assert by_wl["actor_vt"]["recovery"]["passed"] is True

    # 3. Verify RAM filtering on simulated 8 GiB host skips 8G & 12G from 16M..12G ladder.
    all_tiers = [r[0] for r in FULL_HEAP_LADDER]
    runnable, skipped = filter_heap_ladder_for_ram(all_tiers, 8 * (1024 ** 3))
    assert runnable[0] == "16M" and runnable[-1] == "4G"
    assert [s["tier"] for s in skipped] == ["8G", "12G"]

    with tempfile.TemporaryDirectory() as td:
        report = {
            "stage_sec": 60,
            "effective_ram_gib": 8.0,
            "slo": {
                "recovery_ratio": slo.recovery_ratio,
                "recovery_stw_max_ms": slo.recovery_stw_max_ms,
            },
            "skipped_tiers": skipped,
            "results": sim_results,
        }
        md_p = Path(td) / "ceiling.md"
        md = write_markdown_report(report, md_p)
        assert "| http4s | 1G | sim_http4s | 3.0x | 3.4x | 3.3x |" in md, md
        assert "| grpc | 1G | sim_grpc | 4.0x | 4.3x | 4.2x |" in md, md
        assert "| actor_vt | 1G | sim_actor_vt | 2.0x | 2.7x | 2.6x |" in md, md

    print(
        "[PASS] bench/helix/suites/destructive_ceiling.py self-test verified "
        "(http4s 3.3x, grpc 4.2x, actor_vt 2.6x, <=99% recovery <1ms STW, 16M..12G RAM guard, Markdown report)."
    )
    return 0


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Repeatable Destructive Auto-Step Ceiling Suite for Helix GC (16M..12G)"
    )
    ap.add_argument(
        "--workloads",
        default="http4s,grpc,actor_vt",
        help="Comma-separated workloads from: http4s,grpc,actor_vt",
    )
    ap.add_argument(
        "--tiers",
        default=",".join(row[0] for row in FULL_HEAP_LADDER),
        help="Comma-separated heap ladder tiers (default: full 16M..12G)",
    )
    ap.add_argument(
        "--stage-sec",
        type=int,
        default=DEFAULT_MIN_STAGE_SEC,
        help=f"Duration in seconds per stage (minimum {DEFAULT_MIN_STAGE_SEC}s unless --allow-short-stage)",
    )
    ap.add_argument(
        "--allow-short-stage",
        action="store_true",
        help="Allow --stage-sec < 60s for local smoke testing",
    )
    ap.add_argument(
        "--allow-oversubscribe",
        action="store_true",
        help="Run heap tiers exceeding 85%% of effective host/container RAM",
    )
    ap.add_argument("--base-rps", type=int, default=5000, help="1.0x baseline RPS target for paced drivers")
    ap.add_argument("--base-conns", type=int, default=16, help="1.0x baseline concurrency")
    ap.add_argument("--max-conns", type=int, default=256, help="Maximum client concurrency cap")
    ap.add_argument(
        "--max-coarse-mult",
        type=int,
        default=50,
        help="Runaway guard for coarse climb (default 50x = 5000%%; 0 = unlimited)",
    )
    ap.add_argument("--min-achieve-ratio", type=float, default=0.85)
    ap.add_argument("--max-rt-p99-ms", type=float, default=25.0)
    ap.add_argument("--max-stw-p99-ms", type=float, default=1.0)
    ap.add_argument("--max-stw-ms", type=float, default=1.0, help="Recovery stage max STW red-line (ms)")
    ap.add_argument("--max-full-stw", type=int, default=0)
    ap.add_argument("--recovery-ratio", type=float, default=0.95, help="Recovery load ratio <= 0.99")
    ap.add_argument("--skip-recovery", action="store_true")
    ap.add_argument("--http-tool", choices=["auto", "http_pace_loadgen", "http_load_bench", "wrk"], default="auto")
    ap.add_argument("--grpc-tool", choices=["auto", "ghz", "h2_grpc_loadgen"], default="auto")
    ap.add_argument("--grpc-method", choices=["Echo", "Nested", "ServerStream"], default="Nested")
    ap.add_argument("--grpc-blob-size", type=int, default=256)
    ap.add_argument("--http-path", default="/service")
    ap.add_argument("--http4s-bin", default=None)
    ap.add_argument("--grpc-bin", default=None)
    ap.add_argument("--vt-bin", default=None)
    ap.add_argument("--http-pace-bin", default=None)
    ap.add_argument("--http-load-bin", default=None)
    ap.add_argument("--ghz-bin", default=None)
    ap.add_argument("--proto", default=None)
    ap.add_argument("--server-cpus", default="")
    ap.add_argument("--client-cpus", default="")
    ap.add_argument("--old-trigger-ratio", type=float, default=0.0)
    ap.add_argument("--require-quiet-host", action="store_true")
    ap.add_argument("--strict-freshness", action="store_true")
    ap.add_argument("--max-quiet-load-ratio", type=float, default=0.35)
    ap.add_argument("--preserve-helix-env", action="store_true")
    ap.add_argument("--fail-on-anomaly", action="store_true")
    ap.add_argument("--dry-run", action="store_true", help="Print resolved execution plan and exit 0")
    ap.add_argument("--self-test", action="store_true", help="Run deterministic self-test and exit")
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    return ap


def main(argv: Optional[Sequence[str]] = None) -> int:
    ap = build_arg_parser()
    args = ap.parse_args(argv)

    if args.self_test:
        return run_suite_self_test()

    try:
        stage_sec = validate_stage_duration(
            args.stage_sec, allow_short_stage=args.allow_short_stage
        )
        slo = SloThresholds(
            min_achieve_ratio=args.min_achieve_ratio,
            max_rt_p99_ms=args.max_rt_p99_ms,
            max_stw_p99_ms=args.max_stw_p99_ms,
            max_full_stw=args.max_full_stw,
            recovery_ratio=args.recovery_ratio,
            recovery_stw_max_ms=args.max_stw_ms,
        )
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    workloads = [w.strip() for w in args.workloads.split(",") if w.strip()]
    invalid_wl = [w for w in workloads if w not in VALID_WORKLOADS]
    if not workloads or invalid_wl:
        print(
            f"ERROR: invalid --workloads={args.workloads!r}; expected subset of {VALID_WORKLOADS}",
            file=sys.stderr,
        )
        return 2

    req_tiers = [t.strip() for t in args.tiers.split(",") if t.strip()]
    effective_ram_bytes = detect_effective_ram_bytes()
    try:
        runnable_tiers, skipped_tiers = filter_heap_ladder_for_ram(
            req_tiers,
            effective_ram_bytes,
            ram_fraction=0.85,
            allow_oversubscribe=args.allow_oversubscribe,
        )
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    cpu_budget = probe_host_cpu_budget()
    bins = _discover_binaries(args)
    http_tool_name, http_tool_bin = _select_http_tool(args.http_tool, bins)
    grpc_tool_name, grpc_tool_bin = _select_grpc_tool(args.grpc_tool, bins)

    plan = {
        "workloads": workloads,
        "requested_tiers": req_tiers,
        "runnable_tiers": runnable_tiers,
        "skipped_tiers": skipped_tiers,
        "stage_sec": stage_sec,
        "effective_ram_gib": round(effective_ram_bytes / (1024.0 ** 3), 2),
        "host_cpu_budget": cpu_budget,
        "tools": {
            "http4s": {"server": str(bins["http4s_srv"] or "MISSING"), "driver": http_tool_name, "driver_bin": str(http_tool_bin or "MISSING")},
            "grpc": {"server": str(bins["grpc_srv"] or "MISSING"), "driver": grpc_tool_name, "driver_bin": str(grpc_tool_bin or "MISSING"), "proto": str(bins["proto"] or "MISSING")},
            "actor_vt": {"binary": str(bins["vt_bin"] or "MISSING")},
        },
        "slo": {
            "min_achieve_ratio": slo.min_achieve_ratio,
            "max_rt_p99_ms": slo.max_rt_p99_ms,
            "max_stw_p99_ms": slo.max_stw_p99_ms,
            "max_full_stw": slo.max_full_stw,
            "recovery_ratio": slo.recovery_ratio,
            "recovery_stw_max_ms": slo.recovery_stw_max_ms,
        },
    }

    if args.dry_run:
        print(json.dumps(plan, indent=2))
        return 0

    named_bins: List[Tuple[str, Optional[Path]]] = []
    if "http4s" in workloads:
        named_bins.append(("httpHelix", bins["http4s_srv"]))
    if "grpc" in workloads:
        named_bins.append(("grpcHelix", bins["grpc_srv"]))
    if "actor_vt" in workloads:
        named_bins.append(("vtPingPongHelix", bins["vt_bin"]))
    src_name, stale_bins = find_stale_helix_binaries(REPO_ROOT, named_bins)
    if stale_bins:
        msg = f"Stale Helix benchmark binaries behind {src_name}: {', '.join(stale_bins)}"
        if args.strict_freshness:
            print(f"ERROR: {msg}", file=sys.stderr)
            return 1
        print(f"WARNING: {msg}", file=sys.stderr)

    is_quiet, quiet_reason, _ = check_quiet_host(
        max_load_ratio=args.max_quiet_load_ratio, cpu_budget=cpu_budget
    )
    if not is_quiet:
        if args.require_quiet_host:
            print(
                f"[INCONCLUSIVE] Quiet-host gate failed ({quiet_reason}); returning exit {BENCH_EXIT_INCONCLUSIVE}.",
                file=sys.stderr,
            )
            return BENCH_EXIT_INCONCLUSIVE
        print(f"WARNING: noisy host detected ({quiet_reason}).", file=sys.stderr)

    ensure_fd_limit(4096)
    if args.preserve_helix_env:
        base_env = os.environ.copy()
        scrubbed: List[str] = []
    else:
        base_env, scrubbed = sanitize_helix_bench_env(os.environ)

    results: List[Dict[str, Any]] = []
    any_anomaly = len(runnable_tiers) == 0

    for wl in workloads:
        for tier in runnable_tiers:
            if wl == "http4s":
                if bins["http4s_srv"] is None or http_tool_bin is None:
                    any_anomaly = True
                    results.append(
                        {
                            "workload": wl,
                            "tier": tier,
                            "tool": http_tool_name,
                            "status": "MISSING_BINARY",
                            "fine_ceiling_multiplier": 0.0,
                            "recovery": {"executed": False, "passed": False, "reasons": ["missing_binary"]},
                            "steps": [],
                        }
                    )
                    continue
                row = _run_network_tier(
                    "http4s",
                    tier,
                    bins["http4s_srv"],
                    http_tool_name,
                    http_tool_bin,
                    None,
                    args,
                    base_env,
                    slo,
                    stage_sec,
                )
            elif wl == "grpc":
                if bins["grpc_srv"] is None or grpc_tool_bin is None:
                    any_anomaly = True
                    results.append(
                        {
                            "workload": wl,
                            "tier": tier,
                            "tool": grpc_tool_name,
                            "status": "MISSING_BINARY",
                            "fine_ceiling_multiplier": 0.0,
                            "recovery": {"executed": False, "passed": False, "reasons": ["missing_binary"]},
                            "steps": [],
                        }
                    )
                    continue
                row = _run_network_tier(
                    "grpc",
                    tier,
                    bins["grpc_srv"],
                    grpc_tool_name,
                    grpc_tool_bin,
                    bins["proto"],
                    args,
                    base_env,
                    slo,
                    stage_sec,
                )
            else:
                if bins["vt_bin"] is None:
                    any_anomaly = True
                    results.append(
                        {
                            "workload": wl,
                            "tier": tier,
                            "tool": "vtPingPongHelix",
                            "status": "MISSING_BINARY",
                            "fine_ceiling_multiplier": 0.0,
                            "recovery": {"executed": False, "passed": False, "reasons": ["missing_binary"]},
                            "steps": [],
                        }
                    )
                    continue
                row = _run_vt_tier(
                    tier,
                    bins["vt_bin"],
                    args,
                    base_env,
                    slo,
                    stage_sec,
                    effective_ram_bytes,
                )

            results.append(row)
            rec = row.get("recovery") or {}
            if row.get("status") != "OK" or (not args.skip_recovery and not rec.get("passed")):
                any_anomaly = True

    out_path = Path(args.out).expanduser().resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    report = {
        **plan,
        "scrubbed_helix_env": scrubbed,
        "any_anomaly": any_anomaly,
        "results": results,
    }
    out_path.write_text(json.dumps(report, indent=2))
    md_path = out_path.with_suffix(".md")
    write_markdown_report(report, md_path)
    print(f"Ceiling report written to {out_path} and {md_path}")
    return 1 if (args.fail_on_anomaly and any_anomaly) else 0


if __name__ == "__main__":
    sys.exit(main())
