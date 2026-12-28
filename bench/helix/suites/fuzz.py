#!/usr/bin/env python3
"""Memory-Safe Randomized GC Parameter & Workload Fuzzing Suite for Helix GC.

Auto-detects host/container effective RAM (sysctl on macOS, /proc/meminfo +
cgroup v1/v2 limits on Linux) and CPU count, enforces strict physical memory
headroom caps (never exceeds min(ram_fraction * RAM, max_heap_cap_gb) per
trial), randomly samples valid Helix GC runtime parameter combinations across
Waves 0..2B.4 (heap sizing, region size, nprocs, young ratios, old trigger,
tenuring age, max groups up to 32, periodic GC, THP, pre-touch, power mode,
soft-max heap size, max young size, GC CPU intensity) with deterministic
`--seed` replay, runs real Scala Native workloads (`grpc`, `scalafmt`,
`medium_buf`, `game_loop`, `sjsonnet`), sanitizes inherited `GC_*` env vars,
parses raw `GC_STATS_FILE` CSVs, verifies exit code, checksum/SHA-256 parity,
`< --max-stw-ms` STW/TTSP (in standard mode), and optional `--checkmark` /
`--verify` / `--quarantine` / `--race-jitter` / `--stress-evac` soundness
assertions, emitting copy-pasteable 1-line repro commands on any anomaly.
"""

import argparse
import hashlib
import json
import math
import os
import random
import re
import shlex
import signal
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

BENCH_ROOT = Path(__file__).resolve().parent.parent
if str(BENCH_ROOT) not in sys.path:
    sys.path.insert(0, str(BENCH_ROOT))

from lib.common import (
    detect_effective_ram_bytes,
    normalize_scalafmt_stdout_sha,
    parse_gc_stats_csv,
    parse_helix_skew_warnings,
    parse_size_bytes,
    pick_free_port,
)

REPO_ROOT = BENCH_ROOT.parent.parent
STRESS_DIR = REPO_ROOT / "target" / "Release" / "helix_stress_suite"
LOADGEN_BIN = STRESS_DIR / "h2_grpc_loadgen" / "target" / "release" / "h2_grpc_loadgen"
MEDIUM_BUF_BIN = REPO_ROOT / "target" / "Release" / "helix_medium_buf_bench" / "mediumBufHelix"
GAME_LOOP_BIN = REPO_ROOT / "target" / "Release" / "helix_game_loop_bench" / "gameLoopHelix"
SJSONNET_BIN = (
    REPO_ROOT
    / "target"
    / "Release"
    / "bench_head_vs_commix"
    / "sjsonnetHelix"
    / "target"
    / "scala-3.3.9"
    / "sjsonnethelix"
)
SJSONNET_RW_DIR = Path.home() / "real-world-jsonnet-benchmarks"
FUZZ_OUT_DIR = REPO_ROOT / "target" / "Debug" / "helix_fuzz_runs"
VALID_WORKLOADS = ("grpc", "scalafmt", "medium_buf", "game_loop", "sjsonnet")
MIN_VIABLE_HEAP_MB = 16


def detect_host_cpus() -> int:
    return max(1, os.cpu_count() or 4)


def fmt_bytes(b: int) -> str:
    if b % (1024 ** 3) == 0:
        return f"{b // (1024 ** 3)}G"
    if b % (1024 ** 2) == 0:
        return f"{b // (1024 ** 2)}M"
    if b % 1024 == 0:
        return f"{b // 1024}K"
    return str(b)


def clean_child_env(extra: Dict[str, str]) -> Dict[str, str]:
    """Strip inherited `GC_*` and `SCALANATIVE_GC_*` vars to prevent leakage."""
    env = {
        k: v
        for k, v in os.environ.items()
        if not k.startswith("GC_") and not k.startswith("SCALANATIVE_GC_")
    }
    env.update(extra)
    return env


def _sanitize_json(obj: Any) -> Any:
    if isinstance(obj, float):
        return obj if math.isfinite(obj) else None
    if isinstance(obj, dict):
        return {k: _sanitize_json(v) for k, v in obj.items()}
    if isinstance(obj, list):
        return [_sanitize_json(v) for v in obj]
    return obj


def _parse_result_json(stdout_txt: str) -> Optional[Dict[str, Any]]:
    for ln in reversed(stdout_txt.splitlines()):
        s = ln.strip()
        if s.startswith("RESULT_JSON "):
            try:
                return json.loads(s[len("RESULT_JSON "):])
            except json.JSONDecodeError:
                continue
    return None


def sample_safe_helix_env(
    rng: random.Random,
    max_safe_heap_bytes: int,
    host_cpus: int,
    min_heap_floor_mb: int = 32,
) -> Dict[str, str]:
    """Sample a physically safe, schema-valid Helix GC env configuration.

    Strictly guarantees `GC_MAXIMUM_HEAP_SIZE <= max_safe_heap_bytes`.
    """
    safe_cap_mb = max_safe_heap_bytes // (1024 * 1024)
    if safe_cap_mb < MIN_VIABLE_HEAP_MB:
        raise ValueError(
            f"Safe heap cap ({safe_cap_mb} MiB) is below minimum viable heap ({MIN_VIABLE_HEAP_MB} MiB)"
        )
    effective_floor_mb = min(min_heap_floor_mb, safe_cap_mb)
    candidate_max_mb = [
        m
        for m in (
            16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768,
            1024, 1536, 2048, 3072, 4096, 6144,
        )
        if effective_floor_mb <= m <= safe_cap_mb
    ]
    if not candidate_max_mb:
        candidate_max_mb = [safe_cap_mb]

    max_mb = rng.choice(candidate_max_mb)
    max_bytes = max_mb * 1024 * 1024

    if rng.random() < 0.45:
        init_bytes = max_bytes
    else:
        init_candidates = [
            m * 1024 * 1024
            for m in (8, 16, 32, 64, 128, 256, 512, 1024, 2048)
            if (m * 1024 * 1024) <= max_bytes and m >= max(8, max_mb // 8)
        ]
        init_bytes = rng.choice(init_candidates) if init_candidates else max_bytes

    reg_candidates = [
        r
        for r in (
            128 * 1024, 256 * 1024, 512 * 1024, 1024 * 1024,
            2 * 1024 * 1024, 4 * 1024 * 1024, 8 * 1024 * 1024,
        )
        if max_bytes >= 16 * r and init_bytes >= 4 * r and (max_bytes // r) <= 65534
    ]
    if not reg_candidates:
        reg_candidates = [128 * 1024]

    env: Dict[str, str] = {
        "GC_INITIAL_HEAP_SIZE": fmt_bytes(init_bytes),
        "GC_MAXIMUM_HEAP_SIZE": fmt_bytes(max_bytes),
        "SCALANATIVE_GC_LOG_LEVEL": "WARNING",
    }

    if rng.random() < 0.70:
        env["GC_HELIX_REGION_SIZE"] = fmt_bytes(rng.choice(reg_candidates))

    if rng.random() < 0.75:
        nprocs = rng.choice(list(range(1, min(host_cpus, 10) + 1)))
        env["GC_NPROCS"] = str(nprocs)

    if rng.random() < 0.65:
        min_yr = round(rng.uniform(0.10, 0.35), 2)
        max_yr = round(rng.uniform(max(min_yr + 0.10, 0.35), 0.65), 2)
        env["GC_HELIX_MIN_YOUNG_RATIO"] = f"{min_yr:.2f}"
        env["GC_HELIX_MAX_YOUNG_RATIO"] = f"{max_yr:.2f}"

    if rng.random() < 0.65:
        env["GC_HELIX_OLD_TRIGGER_RATIO"] = f"{rng.uniform(0.45, 0.80):.2f}"

    if rng.random() < 0.65:
        env["GC_HELIX_MAX_TENURING_AGE"] = str(rng.randint(1, 8))

    if rng.random() < 0.70:
        env["GC_HELIX_MAX_GROUPS"] = str(rng.choice([1, 2, 4, 8, 12, 16, 24, 32]))

    if rng.random() < 0.45:
        env["GC_HELIX_PERIODIC_GC_SEC"] = str(rng.choice([0, 0.5, 1, 2, 5]))

    if rng.random() < 0.40:
        env["GC_HELIX_THP"] = str(rng.choice([0, 1]))

    # Wave 2B.1..2B.4 parameters: PowerMode, SoftMax, MaxYoungSize, Intensity, Pretouch
    if rng.random() < 0.55:
        env["GC_HELIX_POWER_MODE"] = rng.choice(["auto", "performance", "eco"])

    if max_mb >= 64 and rng.random() < 0.45:
        soft_mb = max(32, int(max_mb * rng.uniform(0.55, 0.88)))
        env["GC_HELIX_SOFT_MAX_HEAP_SIZE"] = f"{soft_mb}M"

    if max_mb >= 64 and rng.random() < 0.35:
        max_y_mb = max(8, min(512, int(max_mb * rng.uniform(0.15, 0.45))))
        env["GC_HELIX_MAX_YOUNG_SIZE"] = f"{max_y_mb}M"

    if rng.random() < 0.40:
        env["GC_HELIX_INTENSITY"] = str(rng.choice([2, 5, 10, 20]))

    if rng.random() < 0.35:
        env["GC_HELIX_PRETOUCH"] = str(rng.choice([0, 1]))

    return env


def parse_helix_csv(path: Path) -> Dict[str, Any]:
    raw = parse_gc_stats_csv(path, "helix")
    return {
        "exists": raw["exists"],
        "stw_count": raw["stw_events"],
        "max_stw_ms": raw["max_stw_ms"],
        "max_work_ms": raw["max_work_ms"],
        "max_ttsp_ms": raw["max_ttsp_ms"],
        "max_non_full_stw_ms": raw["max_non_full_stw_ms"],
        "max_non_full_work_ms": raw["max_non_full_work_ms"],
        "max_non_full_ttsp_ms": raw["max_non_full_ttsp_ms"],
        "total_stw_ms": raw["total_stw_ms"],
        "full_stw": raw["full_stw_count"],
        "young_stw": raw["young_cnt"],
        "old_mark_stw": raw["mark_cnt"],
        "old_group_stw": raw["grp_cnt"],
    }


def _check_gc_anomalies(
    gc_stats: Dict[str, Any],
    stderr_txt: str,
    max_stw_ms: float,
    stw_exempt: bool,
    allow_full_stw: bool = False,
) -> List[str]:
    failures: List[str] = []
    if "[ScalaNative GC|Error]" in stderr_txt:
        failures.append("GC_ERROR_LOG")
    skew_warns = parse_helix_skew_warnings(stderr_txt)["total"]
    if not stw_exempt:
        if not gc_stats.get("exists", False):
            failures.append("MISSING_GC_STATS_CSV")
        chk_stw = (
            gc_stats["max_non_full_stw_ms"]
            if allow_full_stw
            else gc_stats["max_stw_ms"]
        )
        chk_ttsp = (
            gc_stats["max_non_full_ttsp_ms"]
            if allow_full_stw
            else gc_stats["max_ttsp_ms"]
        )
        if not math.isfinite(chk_stw) or chk_stw > max_stw_ms:
            failures.append(f"MAX_STW({chk_stw}ms>{max_stw_ms}ms)")
        if not math.isfinite(chk_ttsp) or chk_ttsp > max_stw_ms:
            failures.append(f"MAX_TTSP({chk_ttsp}ms>{max_stw_ms}ms)")
    if not allow_full_stw and gc_stats["full_stw"] > 0:
        failures.append(f"UNJUSTIFIED_FULL_STW({gc_stats['full_stw']})")
    elif allow_full_stw and gc_stats["full_stw"] > 8:
        failures.append(f"EXCESSIVE_FULL_STW({gc_stats['full_stw']})")
    if skew_warns > 0:
        failures.append(f"SKEW_WARNS({skew_warns})")
    return failures


def find_bin(proj: str) -> Optional[Path]:
    d = STRESS_DIR / proj / "target"
    if not d.exists():
        return None
    lname = proj.lower()
    cands = [
        p
        for p in d.rglob("*")
        if p.is_file()
        and (p.name == lname or p.name.endswith("-out"))
        and os.access(p, os.X_OK)
        and "native" not in p.parts
    ]
    if not cands:
        return None
    cands.sort(key=lambda p: p.stat().st_mtime, reverse=True)
    return cands[0]


def run_grpc_trial(
    trial_id: int,
    rng: random.Random,
    env_cfg: Dict[str, str],
    run_dir: Path,
    warmup_s: int,
    duration_s: int,
    max_stw_ms: float,
    stw_exempt: bool = False,
) -> Dict[str, Any]:
    bin_path = find_bin("grpcHelix")
    if bin_path is None or not LOADGEN_BIN.exists():
        raise FileNotFoundError("Missing grpcHelix or h2_grpc_loadgen binary")

    mode = rng.choice(["echo", "nested", "server_stream", "bidi_stream"])
    conc = rng.choice([4, 8, 16, 32])
    conns = rng.choice([2, 4, 8])
    max_mb = parse_size_bytes(env_cfg["GC_MAXIMUM_HEAP_SIZE"]) / (1024.0 * 1024.0)
    if max_mb <= 32:
        sessions, blob = 1024, 512
    elif max_mb <= 64:
        sessions, blob = 2048, 1024
    elif max_mb <= 256:
        sessions, blob = 8192, 1024
    else:
        sessions, blob = 16384, 2048

    port = pick_free_port()
    stats_file = run_dir / f"t{trial_id:03d}_grpc_{mode}.gc.csv"
    stderr_file = run_dir / f"t{trial_id:03d}_grpc_{mode}.stderr.log"
    stdout_file = run_dir / f"t{trial_id:03d}_grpc_{mode}.stdout.log"

    full_env_cfg = dict(env_cfg)
    full_env_cfg["TMPDIR"] = str(run_dir)
    full_env_cfg["GC_STATS_FILE"] = str(stats_file)
    env = clean_child_env(full_env_cfg)

    srv_cmd = [str(bin_path), str(port), str(sessions), str(blob)]
    lg_cmd = [
        str(LOADGEN_BIN),
        "--addr", f"127.0.0.1:{port}",
        "--mode", mode,
        "--concurrency", str(conc),
        "--conns", str(conns),
        "--warmup", str(warmup_s),
        "--duration", str(duration_s),
    ]

    load_json: Dict[str, Any] = {}
    srv_rc: Optional[int] = None
    with stdout_file.open("wb") as out_f, stderr_file.open("wb") as err_f:
        srv = subprocess.Popen(srv_cmd, env=env, stdout=out_f, stderr=err_f)
        try:
            ready = False
            deadline = time.monotonic() + 15.0
            while time.monotonic() < deadline:
                if srv.poll() is not None:
                    srv_rc = srv.returncode
                    break
                if stdout_file.exists() and b"GRPC_READY" in stdout_file.read_bytes():
                    ready = True
                    break
                time.sleep(0.05)
            if ready:
                try:
                    lg = subprocess.run(
                        lg_cmd, capture_output=True, timeout=warmup_s + duration_s + 25
                    )
                    if lg.returncode == 0 and lg.stdout.strip():
                        load_json = json.loads(lg.stdout.decode().strip().splitlines()[-1])
                    else:
                        load_json = {
                            "errors": 1,
                            "loadgen_rc": lg.returncode,
                            "loadgen_err": lg.stderr.decode(errors="replace")[:200],
                        }
                except subprocess.TimeoutExpired:
                    load_json = {"errors": 1, "timeout": True}
            else:
                load_json = {"errors": 1, "not_ready": True}
        finally:
            if srv.poll() is None:
                srv.send_signal(signal.SIGINT)
                try:
                    srv.wait(timeout=4)
                except subprocess.TimeoutExpired:
                    srv.kill()
                    srv.wait()
            if srv_rc is None:
                srv_rc = srv.returncode

    gc_stats = parse_helix_csv(stats_file)
    stderr_txt = stderr_file.read_text(errors="replace") if stderr_file.exists() else ""
    crashed = srv_rc not in (0, -signal.SIGINT, 130, -signal.SIGTERM, 143)
    failures: List[str] = []
    if crashed:
        failures.append(f"CRASH(rc={srv_rc})")
    if load_json.get("errors", 0) > 0:
        failures.append(f"ERRORS({load_json.get('errors')})")
    if load_json.get("mismatches", 0) > 0:
        failures.append(f"MISMATCHES({load_json.get('mismatches')})")
    failures.extend(
        _check_gc_anomalies(
            gc_stats,
            stderr_txt,
            max_stw_ms,
            stw_exempt,
            allow_full_stw=(max_mb < 64),
        )
    )

    env_str = " ".join(f"{k}={shlex.quote(v)}" for k, v in sorted(full_env_cfg.items()))
    repro = f"{env_str} {' '.join(shlex.quote(c) for c in srv_cmd)} & sleep 1; {' '.join(shlex.quote(c) for c in lg_cmd)}"
    return {
        "trial": trial_id,
        "workload": f"grpc/{mode}/c{conc}",
        "env": env_cfg,
        "qps": load_json.get("qps", 0.0),
        "p99_ms": load_json.get("p99_ms", 0.0),
        "gc_stats": gc_stats,
        "failures": failures,
        "repro": repro if failures else None,
        "stderr_tail": stderr_txt[-600:] if failures else None,
    }


def run_scalafmt_trial(
    trial_id: int,
    env_cfg: Dict[str, str],
    run_dir: Path,
    files: List[str],
    expected_rc: Optional[int],
    expected_sha: Optional[str],
    max_stw_ms: float,
    stw_exempt: bool = False,
) -> Dict[str, Any]:
    bin_path = find_bin("scalafmtHelix")
    if bin_path is None:
        raise FileNotFoundError("Missing scalafmtHelix binary")
    stats_file = run_dir / f"t{trial_id:03d}_scalafmt.gc.csv"
    stderr_file = run_dir / f"t{trial_id:03d}_scalafmt.stderr.log"
    stdout_file = run_dir / f"t{trial_id:03d}_scalafmt.stdout.log"

    full_env_cfg = dict(env_cfg)
    full_env_cfg["TMPDIR"] = str(run_dir)
    full_env_cfg["GC_STATS_FILE"] = str(stats_file)
    env = clean_child_env(full_env_cfg)

    cmd = [
        str(bin_path),
        "--config", str(REPO_ROOT / ".scalafmt.conf"),
        "--test",
        "--non-interactive",
    ] + files
    t0 = time.perf_counter()
    timed_out = False
    rc = -124
    timeout_s = 120 if stw_exempt else 60
    with stdout_file.open("wb") as out_f, stderr_file.open("wb") as err_f:
        try:
            proc = subprocess.run(cmd, env=env, stdout=out_f, stderr=err_f, timeout=timeout_s)
            rc = proc.returncode
        except subprocess.TimeoutExpired:
            timed_out = True
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    gc_stats = parse_helix_csv(stats_file)
    stderr_txt = stderr_file.read_text(errors="replace") if stderr_file.exists() else ""
    stdout_txt = stdout_file.read_text(errors="replace") if stdout_file.exists() else ""
    out_sha = normalize_scalafmt_stdout_sha(stdout_txt)
    max_mb = parse_size_bytes(env_cfg["GC_MAXIMUM_HEAP_SIZE"]) / (1024.0 * 1024.0)
    failures: List[str] = []
    if timed_out:
        failures.append(f"TIMEOUT({timeout_s}s)")
    elif rc not in (0, 1):
        failures.append(f"CRASH(rc={rc})")
    else:
        if expected_rc is not None and rc != expected_rc:
            failures.append(f"RC_MISMATCH({rc}!={expected_rc})")
        if expected_sha is not None and out_sha != expected_sha:
            failures.append(f"SHA_MISMATCH({out_sha}!={expected_sha})")
    failures.extend(
        _check_gc_anomalies(
            gc_stats,
            stderr_txt,
            max_stw_ms,
            stw_exempt,
            allow_full_stw=(max_mb < 128),
        )
    )
    env_str = " ".join(f"{k}={shlex.quote(v)}" for k, v in sorted(full_env_cfg.items()))
    repro = f"{env_str} {shlex.quote(str(bin_path))} --config .scalafmt.conf --test --non-interactive <{len(files)} files>"
    return {
        "trial": trial_id,
        "workload": f"scalafmt/{len(files)}files",
        "env": env_cfg,
        "elapsed_ms": round(elapsed_ms, 1),
        "rc": rc,
        "out_sha256": out_sha,
        "gc_stats": gc_stats,
        "failures": failures,
        "repro": repro if failures else None,
        "stderr_tail": stderr_txt[-600:] if failures else None,
    }


def run_medium_buf_trial(
    trial_id: int,
    rng: random.Random,
    env_cfg: Dict[str, str],
    run_dir: Path,
    duration_s: int,
    max_stw_ms: float,
    stw_exempt: bool = False,
) -> Dict[str, Any]:
    if not (MEDIUM_BUF_BIN.exists() and os.access(MEDIUM_BUF_BIN, os.X_OK)):
        raise FileNotFoundError(f"Missing mediumBufHelix binary at {MEDIUM_BUF_BIN}")

    max_mb = parse_size_bytes(env_cfg["GC_MAXIMUM_HEAP_SIZE"]) / (1024.0 * 1024.0)
    reg_kb = 256
    if "GC_HELIX_REGION_SIZE" in env_cfg:
        reg_kb = max(128, parse_size_bytes(env_cfg["GC_HELIX_REGION_SIZE"]) // 1024)
    elif max_mb >= 2048:
        reg_kb = 2048
    elif max_mb >= 1024:
        reg_kb = 512
    gc_reg_mb = reg_kb / 1024.0
    # MediumBufBench allocates objects up to 1.56 * reg_kb (each 4x Super-Region
    # spans 4 * gc_reg_mb). On low-region-count heaps (e.g. 128 MiB / 4 MiB = 32
    # regions), cap the benchmark's buffer-size argument and live working set
    # using the actual `gc_reg_mb` so trials stay physically viable without
    # forcing unavoidable Full-STW / OOM on 32-region heaps.
    max_viable_reg_kb = max(128, int(max_mb * 1024 // 64))
    if reg_kb > max_viable_reg_kb:
        reg_kb = max_viable_reg_kb
    quar_regs = int(env_cfg.get("GC_HELIX_QUARANTINE", "0") or "0")
    threads = rng.choice([2, 4])
    total_gc_regions = max_mb / max(gc_reg_mb, 0.125)
    avail_mb = max_mb - (quar_regs + 10.0) * gc_reg_mb
    if total_gc_regions <= 48.0:
        threads = 2
        max_live_mb = max(12, int(min(max_mb * 0.22, max(12.0, avail_mb * 0.30))))
    else:
        max_live_mb = max(12, int(min(max_mb * 0.48, max(12.0, avail_mb * 0.40))))
    min_live_mb = min(max_live_mb, max(12, int(max_mb * 0.25)))
    live_mb = rng.randint(min_live_mb, max_live_mb)
    dur = max(2, min(duration_s, 4))

    stats_file = run_dir / f"t{trial_id:03d}_medium_buf.gc.csv"
    stderr_file = run_dir / f"t{trial_id:03d}_medium_buf.stderr.log"
    stdout_file = run_dir / f"t{trial_id:03d}_medium_buf.stdout.log"

    full_env_cfg = dict(env_cfg)
    full_env_cfg["TMPDIR"] = str(run_dir)
    full_env_cfg["GC_STATS_FILE"] = str(stats_file)
    env = clean_child_env(full_env_cfg)

    cmd = [str(MEDIUM_BUF_BIN), str(live_mb), str(reg_kb), str(dur), str(threads)]
    timed_out = False
    rc = -124
    timeout_s = 120 if stw_exempt else 60
    with stdout_file.open("wb") as out_f, stderr_file.open("wb") as err_f:
        try:
            proc = subprocess.run(cmd, env=env, stdout=out_f, stderr=err_f, timeout=timeout_s)
            rc = proc.returncode
        except subprocess.TimeoutExpired:
            timed_out = True

    gc_stats = parse_helix_csv(stats_file)
    stderr_txt = stderr_file.read_text(errors="replace") if stderr_file.exists() else ""
    stdout_txt = stdout_file.read_text(errors="replace") if stdout_file.exists() else ""
    parsed = _parse_result_json(stdout_txt)
    failures: List[str] = []
    if timed_out:
        failures.append(f"TIMEOUT({timeout_s}s)")
    elif rc != 0:
        failures.append(f"CRASH(rc={rc})")
    elif parsed is None:
        failures.append("PARSE_ERR")
    elif parsed.get("corruptions", -1) != 0:
        failures.append(f"CORRUPT({parsed.get('corruptions')})")
    failures.extend(
        _check_gc_anomalies(
            gc_stats,
            stderr_txt,
            max_stw_ms,
            stw_exempt,
            allow_full_stw=(max_mb < 64 or total_gc_regions <= 48.0),
        )
    )
    env_str = " ".join(f"{k}={shlex.quote(v)}" for k, v in sorted(full_env_cfg.items()))
    repro = f"{env_str} {' '.join(shlex.quote(c) for c in cmd)}"
    return {
        "trial": trial_id,
        "workload": f"medium_buf/{live_mb}M/{reg_kb}K",
        "env": env_cfg,
        "mb_per_sec": parsed.get("mb_per_sec", 0.0) if parsed else 0.0,
        "corruptions": parsed.get("corruptions", -1) if parsed else -1,
        "gc_stats": gc_stats,
        "failures": failures,
        "repro": repro if failures else None,
        "stderr_tail": stderr_txt[-600:] if failures else None,
    }


def run_game_loop_trial(
    trial_id: int,
    rng: random.Random,
    env_cfg: Dict[str, str],
    run_dir: Path,
    max_stw_ms: float,
    stw_exempt: bool = False,
) -> Dict[str, Any]:
    if not (GAME_LOOP_BIN.exists() and os.access(GAME_LOOP_BIN, os.X_OK)):
        raise FileNotFoundError(f"Missing gameLoopHelix binary at {GAME_LOOP_BIN}")

    max_mb = parse_size_bytes(env_cfg["GC_MAXIMUM_HEAP_SIZE"]) / (1024.0 * 1024.0)
    if max_mb <= 32:
        fps, live_mb, alloc_kb, lvl_mb, bg, frames = 50, max(6, int(max_mb * 0.35)), 64, 2, 0, 120
    elif max_mb <= 128:
        fps, live_mb, alloc_kb, lvl_mb, bg, frames = 120, int(max_mb * 0.38), 256, max(4, int(max_mb * 0.12)), 1, 180
    else:
        fps, live_mb, alloc_kb, lvl_mb, bg, frames = 120, min(420, int(max_mb * 0.38)), 768, min(96, int(max_mb * 0.12)), 2, 180
    hint_arg = rng.choice(["0", "1"])

    stats_file = run_dir / f"t{trial_id:03d}_game_loop.gc.csv"
    stderr_file = run_dir / f"t{trial_id:03d}_game_loop.stderr.log"
    stdout_file = run_dir / f"t{trial_id:03d}_game_loop.stdout.log"

    full_env_cfg = dict(env_cfg)
    full_env_cfg["TMPDIR"] = str(run_dir)
    full_env_cfg["GC_STATS_FILE"] = str(stats_file)
    env = clean_child_env(full_env_cfg)

    cmd = [
        str(GAME_LOOP_BIN),
        str(fps), str(live_mb), str(alloc_kb), str(lvl_mb), str(bg), str(frames), hint_arg,
    ]
    timed_out = False
    rc = -124
    timeout_s = 120 if stw_exempt else 60
    with stdout_file.open("wb") as out_f, stderr_file.open("wb") as err_f:
        try:
            proc = subprocess.run(cmd, env=env, stdout=out_f, stderr=err_f, timeout=timeout_s)
            rc = proc.returncode
        except subprocess.TimeoutExpired:
            timed_out = True

    gc_stats = parse_helix_csv(stats_file)
    stderr_txt = stderr_file.read_text(errors="replace") if stderr_file.exists() else ""
    stdout_txt = stdout_file.read_text(errors="replace") if stdout_file.exists() else ""
    parsed = _parse_result_json(stdout_txt)
    failures: List[str] = []
    if timed_out:
        failures.append(f"TIMEOUT({timeout_s}s)")
    elif rc != 0:
        failures.append(f"CRASH(rc={rc})")
    elif parsed is None:
        failures.append("PARSE_ERR")
    elif parsed.get("corruptions", -1) != 0:
        failures.append(f"CORRUPT({parsed.get('corruptions')})")
    failures.extend(
        _check_gc_anomalies(
            gc_stats,
            stderr_txt,
            max_stw_ms,
            stw_exempt,
            allow_full_stw=(max_mb < 32),
        )
    )
    env_str = " ".join(f"{k}={shlex.quote(v)}" for k, v in sorted(full_env_cfg.items()))
    repro = f"{env_str} {' '.join(shlex.quote(c) for c in cmd)}"
    return {
        "trial": trial_id,
        "workload": f"game_loop/{fps}fps/h{hint_arg}",
        "env": env_cfg,
        "frame_p99_ms": parsed.get("frame_p99_ms", 0.0) if parsed else 0.0,
        "dropped_frames": parsed.get("dropped_frames", 0) if parsed else 0,
        "corruptions": parsed.get("corruptions", -1) if parsed else -1,
        "gc_stats": gc_stats,
        "failures": failures,
        "repro": repro if failures else None,
        "stderr_tail": stderr_txt[-600:] if failures else None,
    }


def run_sjsonnet_trial(
    trial_id: int,
    rng: random.Random,
    env_cfg: Dict[str, str],
    run_dir: Path,
    expected_shas: Dict[str, str],
    max_stw_ms: float,
    stw_exempt: bool = False,
) -> Dict[str, Any]:
    if not (SJSONNET_BIN.exists() and os.access(SJSONNET_BIN, os.X_OK)):
        raise FileNotFoundError(f"Missing sjsonnetHelix binary at {SJSONNET_BIN}")

    cases = [
        ("rw/graalvm", [str(SJSONNET_RW_DIR / "graalvm/benchmark.jsonnet")], SJSONNET_RW_DIR),
        ("rw/loki", ["-J", str(SJSONNET_RW_DIR / "loki/vendor"), str(SJSONNET_RW_DIR / "loki/benchmark.jsonnet")], SJSONNET_RW_DIR),
        ("rw/kube-prometheus", ["-J", str(SJSONNET_RW_DIR / "kube-prometheus/vendor"), str(SJSONNET_RW_DIR / "kube-prometheus/benchmark.jsonnet")], SJSONNET_RW_DIR),
    ]
    avail_cases = [c for c in cases if Path(c[1][-1]).exists()]
    if not avail_cases:
        cname, cargs, cwd = (
            "fib30",
            ["-e", "local fib(n) = if n <= 1 then n else fib(n - 1) + fib(n - 2); fib(30)"],
            REPO_ROOT,
        )
    else:
        cname, cargs, cwd = rng.choice(avail_cases)

    stats_file = run_dir / f"t{trial_id:03d}_sjsonnet.gc.csv"
    stderr_file = run_dir / f"t{trial_id:03d}_sjsonnet.stderr.log"
    stdout_file = run_dir / f"t{trial_id:03d}_sjsonnet.stdout.log"

    full_env_cfg = dict(env_cfg)
    full_env_cfg["TMPDIR"] = str(run_dir)
    full_env_cfg["GC_STATS_FILE"] = str(stats_file)
    env = clean_child_env(full_env_cfg)

    cmd = [str(SJSONNET_BIN)] + cargs
    t0 = time.perf_counter()
    timed_out = False
    rc = -124
    timeout_s = 120 if stw_exempt else 45
    with stdout_file.open("wb") as out_f, stderr_file.open("wb") as err_f:
        try:
            proc = subprocess.run(cmd, cwd=str(cwd), env=env, stdout=out_f, stderr=err_f, timeout=timeout_s)
            rc = proc.returncode
        except subprocess.TimeoutExpired:
            timed_out = True
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    gc_stats = parse_helix_csv(stats_file)
    stderr_txt = stderr_file.read_text(errors="replace") if stderr_file.exists() else ""
    out_bytes = stdout_file.read_bytes() if stdout_file.exists() else b""
    out_sha = hashlib.sha256(out_bytes).hexdigest()[:12]
    max_mb = parse_size_bytes(env_cfg["GC_MAXIMUM_HEAP_SIZE"]) / (1024.0 * 1024.0)
    failures: List[str] = []
    if timed_out:
        failures.append(f"TIMEOUT({timeout_s}s)")
    elif rc != 0:
        failures.append(f"CRASH(rc={rc})")
    else:
        if cname in expected_shas and expected_shas[cname] != out_sha:
            failures.append(f"SHA_MISMATCH({out_sha}!={expected_shas[cname]})")
    failures.extend(
        _check_gc_anomalies(
            gc_stats,
            stderr_txt,
            max_stw_ms,
            stw_exempt,
            allow_full_stw=(max_mb < 96),
        )
    )
    if not failures and cname not in expected_shas:
        expected_shas[cname] = out_sha
    env_str = " ".join(f"{k}={shlex.quote(v)}" for k, v in sorted(full_env_cfg.items()))
    repro = f"{env_str} {' '.join(shlex.quote(c) for c in cmd)}"
    return {
        "trial": trial_id,
        "workload": f"sjsonnet/{cname}",
        "env": env_cfg,
        "elapsed_ms": round(elapsed_ms, 1),
        "rc": rc,
        "out_sha256": out_sha,
        "gc_stats": gc_stats,
        "failures": failures,
        "repro": repro if failures else None,
        "stderr_tail": stderr_txt[-600:] if failures else None,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Memory-safe Helix GC Randomized Parameter Fuzzer")
    ap.add_argument("--seed", type=int, default=20261223)
    ap.add_argument("--trials", type=int, default=12)
    ap.add_argument(
        "--workloads",
        default="grpc,scalafmt,medium_buf,game_loop,sjsonnet",
        help="Comma-separated subset of: grpc,scalafmt,medium_buf,game_loop,sjsonnet",
    )
    ap.add_argument("--warmup", type=int, default=2)
    ap.add_argument("--duration", type=int, default=6)
    ap.add_argument("--max-stw-ms", type=float, default=20.0)
    ap.add_argument(
        "--checkmark",
        action="store_true",
        help="Enable GC_HELIX_CHECKMARK=1 shadow verifier (exempts STW latency gate per roadmap)",
    )
    ap.add_argument(
        "--verify",
        action="store_true",
        help="Enable GC_HELIX_VERIFY=1 full-phase STW verifier (exempts STW latency gate per roadmap)",
    )
    ap.add_argument(
        "--quarantine",
        type=int,
        default=0,
        help="Enable GC_HELIX_QUARANTINE=N region quarantine ring (0..16; exempts STW latency gate when >0)",
    )
    ap.add_argument(
        "--race-jitter",
        action="store_true",
        help="Enable GC_HELIX_RACE_JITTER=1 micro-chaos yields (exempts STW latency gate)",
    )
    ap.add_argument(
        "--stress-evac",
        action="store_true",
        help="Enable GC_HELIX_STRESS_EVAC=1 deterministic high-frequency evacuation (exempts STW latency gate)",
    )
    ap.add_argument(
        "--ram-fraction",
        type=float,
        default=0.45,
        help="Max fraction of physical RAM (clamped to [0.05, 0.75])",
    )
    ap.add_argument("--max-heap-cap-gb", type=float, default=7.0)
    ap.add_argument("--out", default="", help="Optional path to write JSON summary report")
    args = ap.parse_args()

    if args.trials < 1 or args.warmup < 0 or args.duration < 1:
        print("ERROR: require --trials >= 1, --warmup >= 0, --duration >= 1", file=sys.stderr)
        return 2

    workloads = [w.strip() for w in args.workloads.split(",") if w.strip()]
    if not workloads or any(w not in VALID_WORKLOADS for w in workloads):
        print(
            f"ERROR: invalid --workloads={args.workloads!r}; expected non-empty subset of {VALID_WORKLOADS}",
            file=sys.stderr,
        )
        return 2

    if args.max_heap_cap_gb <= 0:
        print("ERROR: --max-heap-cap-gb must be > 0", file=sys.stderr)
        return 2

    ram_fraction = min(max(args.ram_fraction, 0.05), 0.75)
    ram_bytes = detect_effective_ram_bytes()
    cpus = detect_host_cpus()
    safe_cap = int(min(ram_bytes * ram_fraction, args.max_heap_cap_gb * (1024 ** 3)))
    if safe_cap < MIN_VIABLE_HEAP_MB * 1024 * 1024:
        print(
            f"ERROR: safe heap cap ({safe_cap // (1024 * 1024)} MiB) < minimum viable heap ({MIN_VIABLE_HEAP_MB} MiB); "
            f"host/cgroup RAM={ram_bytes / (1024**3):.2f}GiB, ram-fraction={ram_fraction}",
            file=sys.stderr,
        )
        return 2

    print(
        f"=== Helix GC Fuzz Bench (seed={args.seed}, trials={args.trials}, workloads={','.join(workloads)}, "
        f"RAM={ram_bytes / (1024**3):.1f}GiB, CPUs={cpus}, safeHeapCap={safe_cap / (1024**3):.2f}GiB) ==="
    )

    run_dir = FUZZ_OUT_DIR / f"seed_{args.seed}_{int(time.time())}"
    run_dir.mkdir(parents=True, exist_ok=True)
    rng = random.Random(args.seed)
    sfmt_files = sorted(
        str(p) for p in (REPO_ROOT / "tools" / "src" / "main" / "scala").rglob("*.scala")
    )[:80]
    expected_sfmt_rc: Optional[int] = None
    expected_sfmt_sha: Optional[str] = None
    expected_sj_shas: Dict[str, str] = {}

    results: List[Dict[str, Any]] = []
    failed_trials: List[Dict[str, Any]] = []

    enable_checkmark = args.checkmark or os.environ.get("GC_HELIX_CHECKMARK", "") in ("1", "true", "TRUE", "yes")
    enable_verify = args.verify or os.environ.get("GC_HELIX_VERIFY", "") in ("1", "true", "TRUE", "yes")
    quarantine_n = max(0, min(16, args.quarantine))
    enable_jitter = args.race_jitter
    enable_stress_evac = args.stress_evac
    stw_exempt = enable_checkmark or enable_verify or quarantine_n > 0 or enable_jitter or enable_stress_evac

    for t in range(1, args.trials + 1):
        # Round-robin first len(workloads) trials so every workload is covered,
        # then sample randomly across the full pool.
        wl = workloads[t - 1] if t <= len(workloads) else rng.choice(workloads)
        if wl in ("scalafmt", "sjsonnet"):
            min_floor = 96
        elif wl == "medium_buf":
            min_floor = 64
        else:
            min_floor = 32
        env_cfg = sample_safe_helix_env(rng, safe_cap, cpus, min_heap_floor_mb=min_floor)
        if enable_checkmark:
            env_cfg["GC_HELIX_CHECKMARK"] = "1"
        if enable_verify:
            env_cfg["GC_HELIX_VERIFY"] = "1"
        if quarantine_n > 0:
            env_cfg["GC_HELIX_QUARANTINE"] = str(quarantine_n)
        if enable_jitter:
            env_cfg["GC_HELIX_RACE_JITTER"] = "1"
        if enable_stress_evac:
            env_cfg["GC_HELIX_STRESS_EVAC"] = "1"

        if wl == "grpc":
            r = run_grpc_trial(t, rng, env_cfg, run_dir, args.warmup, args.duration, args.max_stw_ms, stw_exempt=stw_exempt)
            metric = f"QPS={r['qps']:.1f} p99={r['p99_ms']:.2f}ms"
        elif wl == "scalafmt":
            r = run_scalafmt_trial(
                t, env_cfg, run_dir, sfmt_files, expected_sfmt_rc, expected_sfmt_sha, args.max_stw_ms, stw_exempt=stw_exempt
            )
            if expected_sfmt_rc is None and r["rc"] in (0, 1):
                expected_sfmt_rc = r["rc"]
                expected_sfmt_sha = r["out_sha256"]
            metric = f"elapsed={r['elapsed_ms']:.1f}ms rc={r['rc']} sha={r['out_sha256'][:8]}"
        elif wl == "medium_buf":
            r = run_medium_buf_trial(t, rng, env_cfg, run_dir, args.duration, args.max_stw_ms, stw_exempt=stw_exempt)
            metric = f"{r['mb_per_sec']:.0f}MB/s corrupt={r['corruptions']}"
        elif wl == "game_loop":
            r = run_game_loop_trial(t, rng, env_cfg, run_dir, args.max_stw_ms, stw_exempt=stw_exempt)
            metric = f"p99={r['frame_p99_ms']:.2f}ms drop={r['dropped_frames']} corrupt={r['corruptions']}"
        else:
            r = run_sjsonnet_trial(t, rng, env_cfg, run_dir, expected_sj_shas, args.max_stw_ms, stw_exempt=stw_exempt)
            metric = f"elapsed={r['elapsed_ms']:.1f}ms sha={r['out_sha256']}"

        results.append(r)
        st = "FAIL" if r["failures"] else "PASS"
        gs = r["gc_stats"]
        param_brief = " ".join(
            f"{k.replace('GC_HELIX_', '').replace('GC_', '')}={v}"
            for k, v in sorted(env_cfg.items())
            if k != "SCALANATIVE_GC_LOG_LEVEL"
        )
        print(
            f"  [{st}] #{t:02d} {r['workload']:24s} | {metric:36s} | "
            f"STW={gs['stw_count']} max={gs['max_stw_ms']:.2f}ms wrk={gs['max_work_ms']:.2f}ms "
            f"ttsp={gs['max_ttsp_ms']:.2f}ms full={gs['full_stw']} | {param_brief}"
        )
        if r["failures"]:
            failed_trials.append(r)
            print(f"         ANOMALIES: {r['failures']}")
            print(f"         REPRO: {r['repro']}")
        sys.stdout.flush()

    summary_path = Path(args.out).expanduser().resolve() if args.out else (run_dir / "fuzz_summary.json")
    summary_path.parent.mkdir(parents=True, exist_ok=True)
    payload = _sanitize_json(
        {
            "seed": args.seed,
            "workloads": workloads,
            "stw_exempt": stw_exempt,
            "max_stw_ms": args.max_stw_ms,
            "passed": len(results) - len(failed_trials),
            "failed": len(failed_trials),
            "results": results,
        }
    )
    serialized = json.dumps(payload, indent=2, allow_nan=False)
    tmp_path = summary_path.with_name(f".{summary_path.name}.{os.getpid()}.tmp")
    try:
        tmp_path.write_text(serialized, encoding="utf-8")
        os.replace(tmp_path, summary_path)
    except BaseException:
        if tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass
        raise
    print(
        f"\nFuzz sweep complete: {len(results) - len(failed_trials)}/{len(results)} PASS, "
        f"{len(failed_trials)} FAIL. Log: {summary_path}"
    )
    return 1 if failed_trials else 0


if __name__ == "__main__":
    sys.exit(main())
