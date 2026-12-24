#!/usr/bin/env python3
"""Memory-Safe Randomized GC Parameter Fuzzing Benchmark Module for Helix GC.

Auto-detects host/container effective RAM (sysctl on macOS, /proc/meminfo +
cgroup v1/v2 limits on Linux) and CPU count, enforces strict physical memory
headroom caps (never exceeds min(ram_fraction * RAM, max_heap_cap_gb) per
trial), randomly samples valid Helix GC runtime parameter combinations with
deterministic `--seed` replay, runs real workloads (HTTP/2 gRPC stress server
and scalafmt --test), parses raw GC_STATS_FILE CSVs, verifies exit code AND
normalized stdout SHA-256 consistency, and emits copy-pasteable 1-line repro
commands on any crash, timeout, error, mismatch, skew warning, unjustified
Full STW, or STW pause exceeding `--max-stw-ms`.
"""

import argparse
import json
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
    parse_size_bytes,
    pick_free_port,
)

REPO_ROOT = BENCH_ROOT.parent.parent
STRESS_DIR = REPO_ROOT / "target" / "Release" / "helix_stress_suite"
LOADGEN_BIN = STRESS_DIR / "h2_grpc_loadgen" / "target" / "release" / "h2_grpc_loadgen"
FUZZ_OUT_DIR = REPO_ROOT / "target" / "Debug" / "helix_fuzz_runs"
VALID_WORKLOADS = ("grpc", "scalafmt")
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
        m for m in (16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 3072, 4096, 6144)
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
        r for r in (128 * 1024, 256 * 1024, 512 * 1024, 1024 * 1024, 2 * 1024 * 1024, 4 * 1024 * 1024, 8 * 1024 * 1024)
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

    if rng.random() < 0.65:
        env["GC_HELIX_MAX_GROUPS"] = str(rng.choice([1, 2, 4, 8, 12, 16]))

    if rng.random() < 0.45:
        env["GC_HELIX_PERIODIC_GC_SEC"] = str(rng.choice([0, 0.5, 1, 2, 5]))

    if rng.random() < 0.40:
        env["GC_HELIX_THP"] = str(rng.choice([0, 1]))

    return env


def parse_helix_csv(path: Path) -> Dict[str, Any]:
    raw = parse_gc_stats_csv(path, "helix")
    return {
        "stw_count": raw["stw_events"],
        "max_stw_ms": raw["max_stw_ms"],
        "max_work_ms": raw["max_work_ms"],
        "total_stw_ms": raw["total_stw_ms"],
        "full_stw": raw["full_stw_count"],
        "young_stw": raw["young_cnt"],
        "old_mark_stw": raw["mark_cnt"],
        "old_group_stw": raw["grp_cnt"],
    }


def find_bin(proj: str) -> Optional[Path]:
    d = STRESS_DIR / proj / "target"
    if not d.exists():
        return None
    lname = proj.lower()
    cands = [
        p for p in d.rglob("*")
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
    env = os.environ.copy()
    env.update(full_env_cfg)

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
                    lg = subprocess.run(lg_cmd, capture_output=True, timeout=warmup_s + duration_s + 20)
                    if lg.returncode == 0 and lg.stdout.strip():
                        load_json = json.loads(lg.stdout.decode().strip().splitlines()[-1])
                    else:
                        load_json = {"errors": 1, "loadgen_rc": lg.returncode, "loadgen_err": lg.stderr.decode(errors="replace")[:200]}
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
    skew_warns = len(re.findall(r"parallel skew detected", stderr_txt))
    crashed = srv_rc not in (0, -signal.SIGINT, 130, -signal.SIGTERM, 143)
    failures: List[str] = []
    if crashed:
        failures.append(f"CRASH(rc={srv_rc})")
    if load_json.get("errors", 0) > 0:
        failures.append(f"ERRORS({load_json.get('errors')})")
    if load_json.get("mismatches", 0) > 0:
        failures.append(f"MISMATCHES({load_json.get('mismatches')})")
    if gc_stats["max_stw_ms"] > max_stw_ms and not stw_exempt:
        failures.append(f"MAX_STW({gc_stats['max_stw_ms']}ms>{max_stw_ms}ms)")
    if max_mb >= 64 and gc_stats["full_stw"] > 0:
        failures.append(f"UNJUSTIFIED_FULL_STW({gc_stats['full_stw']})")
    if skew_warns > 0:
        failures.append(f"SKEW_WARNS({skew_warns})")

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
    env = os.environ.copy()
    env.update(full_env_cfg)

    cmd = [
        str(bin_path),
        "--config", str(REPO_ROOT / ".scalafmt.conf"),
        "--test",
        "--non-interactive",
    ] + files
    t0 = time.perf_counter()
    timed_out = False
    rc = -124
    with stdout_file.open("wb") as out_f, stderr_file.open("wb") as err_f:
        try:
            proc = subprocess.run(cmd, env=env, stdout=out_f, stderr=err_f, timeout=60)
            rc = proc.returncode
        except subprocess.TimeoutExpired:
            timed_out = True
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    gc_stats = parse_helix_csv(stats_file)
    stderr_txt = stderr_file.read_text(errors="replace") if stderr_file.exists() else ""
    stdout_txt = stdout_file.read_text(errors="replace") if stdout_file.exists() else ""
    out_sha = normalize_scalafmt_stdout_sha(stdout_txt)
    skew_warns = len(re.findall(r"parallel skew detected", stderr_txt))
    failures: List[str] = []
    if timed_out:
        failures.append("TIMEOUT(60s)")
    elif rc not in (0, 1):
        failures.append(f"CRASH(rc={rc})")
    else:
        if expected_rc is not None and rc != expected_rc:
            failures.append(f"RC_MISMATCH({rc}!={expected_rc})")
        if expected_sha is not None and out_sha != expected_sha:
            failures.append(f"SHA_MISMATCH({out_sha}!={expected_sha})")
    if gc_stats["max_stw_ms"] > max_stw_ms and not stw_exempt:
        failures.append(f"MAX_STW({gc_stats['max_stw_ms']}ms>{max_stw_ms}ms)")
    if skew_warns > 0:
        failures.append(f"SKEW_WARNS({skew_warns})")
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


def main() -> int:
    ap = argparse.ArgumentParser(description="Memory-safe Helix GC Randomized Parameter Fuzzer")
    ap.add_argument("--seed", type=int, default=20261223)
    ap.add_argument("--trials", type=int, default=12)
    ap.add_argument("--workloads", default="grpc,scalafmt", help="Comma-separated: grpc,scalafmt")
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
    ap.add_argument("--ram-fraction", type=float, default=0.45, help="Max fraction of physical RAM (clamped to [0.05, 0.75])")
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
        f"=== Helix GC Fuzz Bench (seed={args.seed}, trials={args.trials}, "
        f"RAM={ram_bytes / (1024**3):.1f}GiB, CPUs={cpus}, safeHeapCap={safe_cap / (1024**3):.2f}GiB) ==="
    )

    run_dir = FUZZ_OUT_DIR / f"seed_{args.seed}_{int(time.time())}"
    run_dir.mkdir(parents=True, exist_ok=True)
    rng = random.Random(args.seed)
    sfmt_files = sorted(str(p) for p in (REPO_ROOT / "tools" / "src" / "main" / "scala").rglob("*.scala"))[:80]
    expected_sfmt_rc: Optional[int] = None
    expected_sfmt_sha: Optional[str] = None

    results: List[Dict[str, Any]] = []
    failed_trials: List[Dict[str, Any]] = []

    enable_checkmark = args.checkmark or os.environ.get("GC_HELIX_CHECKMARK", "") in ("1", "true", "TRUE", "yes")
    enable_verify = args.verify or os.environ.get("GC_HELIX_VERIFY", "") in ("1", "true", "TRUE", "yes")
    stw_exempt = enable_checkmark or enable_verify
    for t in range(1, args.trials + 1):
        wl = rng.choice(workloads)
        min_floor = 64 if wl == "scalafmt" else 32
        env_cfg = sample_safe_helix_env(rng, safe_cap, cpus, min_heap_floor_mb=min_floor)
        if enable_checkmark:
            env_cfg["GC_HELIX_CHECKMARK"] = "1"
        if enable_verify:
            env_cfg["GC_HELIX_VERIFY"] = "1"
        if wl == "grpc":
            r = run_grpc_trial(t, rng, env_cfg, run_dir, args.warmup, args.duration, args.max_stw_ms, stw_exempt=stw_exempt)
            metric = f"QPS={r['qps']:.1f} p99={r['p99_ms']:.2f}ms"
        else:
            r = run_scalafmt_trial(
                t, env_cfg, run_dir, sfmt_files, expected_sfmt_rc, expected_sfmt_sha, args.max_stw_ms, stw_exempt=stw_exempt
            )
            if expected_sfmt_rc is None and r["rc"] in (0, 1):
                expected_sfmt_rc = r["rc"]
                expected_sfmt_sha = r["out_sha256"]
            metric = f"elapsed={r['elapsed_ms']:.1f}ms rc={r['rc']} sha={r['out_sha256'][:8]}"

        results.append(r)
        st = "FAIL" if r["failures"] else "PASS"
        gs = r["gc_stats"]
        param_brief = " ".join(f"{k.replace('GC_HELIX_', '').replace('GC_', '')}={v}" for k, v in sorted(env_cfg.items()) if k != "SCALANATIVE_GC_LOG_LEVEL")
        print(
            f"  [{st}] #{t:02d} {r['workload']:22s} | {metric:36s} | "
            f"STW={gs['stw_count']} max={gs['max_stw_ms']:.2f}ms wrk={gs['max_work_ms']:.2f}ms full={gs['full_stw']} | {param_brief}"
        )
        if r["failures"]:
            failed_trials.append(r)
            print(f"         ANOMALIES: {r['failures']}")
            print(f"         REPRO: {r['repro']}")

    summary_path = Path(args.out).expanduser().resolve() if args.out else (run_dir / "fuzz_summary.json")
    summary_path.parent.mkdir(parents=True, exist_ok=True)
    summary_path.write_text(json.dumps({"seed": args.seed, "results": results}, indent=2))
    print(f"\nFuzz sweep complete: {len(results) - len(failed_trials)}/{len(results)} PASS, {len(failed_trials)} FAIL. Log: {summary_path}")
    return 1 if failed_trials else 0


if __name__ == "__main__":
    sys.exit(main())
