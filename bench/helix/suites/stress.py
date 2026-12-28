#!/usr/bin/env python3
"""Repeatable Helix vs Commix Stress & Benchmark Suite.

Covers 4 real high-frequency workloads on the exact same Scala Native baseline
(ReleaseFast, multithreading=true, GC_STATS_FILE enabled):
  1. HTTP/2 + Protobuf short Unary (EchoUnary, c=8 & c=32)
  2. HTTP/2 + Protobuf nested object/string DTO encode/decode (NestedDtoUnary, c=8 & c=32)
  3. Long-lived multiplexed concurrent HTTP/2 streams (ServerStream & BidiStream, c=8, 16, 32)
  4. Heavy AST batch CLI (scalafmt --test over repository Scala sources)

Protocol:
  - Warmup 5s + Sampling 60s (configurable), >= 3 rounds median
  - Strict 0-error & payload/output consistency verification
  - Records QPS, msg/s, p50/p95/p99/max, peak RSS, binary & IR sizes, IR/clang timings
  - Raw GC_STATS_FILE CSV parsing split into young_stw / old_group_stw / old_mark_stw / full_stw
    (count, total_ms, p99_ms, max_ms) for Helix and STW phases for Commix
  - Automatic anomaly/crash forensics (max STW > 20ms, signal/addr/pc/gc_stopping, 1-line repro)
"""

import argparse
import json
import os
import re
import shlex
import signal
import statistics
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

BENCH_ROOT = Path(__file__).resolve().parent.parent
if str(BENCH_ROOT) not in sys.path:
    sys.path.insert(0, str(BENCH_ROOT))

from lib.common import (
    BENCH_EXIT_INCONCLUSIVE,
    check_quiet_host,
    find_stale_helix_binaries,
    normalize_scalafmt_stdout_sha,
    parse_gc_stats_csv,
    parse_helix_memory_summary,
    parse_helix_skew_warnings,
    pick_free_port,
    probe_host_cpu_budget,
    sample_rss_mb,
    sanitize_helix_bench_env,
)

REPO_ROOT = BENCH_ROOT.parent.parent
SUITE_DIR = REPO_ROOT / "target" / "Release" / "helix_stress_suite"
LOADGEN_BIN = SUITE_DIR / "h2_grpc_loadgen" / "target" / "release" / "h2_grpc_loadgen"
RESULTS_DIR = SUITE_DIR / "results"
WORK_TMP_DIR = REPO_ROOT / "target" / "Debug" / "helix_stress_tmp"


def find_native_bin(project_name: str) -> Path:
    proj_dir = SUITE_DIR / project_name / "target"
    if not proj_dir.exists():
        raise FileNotFoundError(f"Missing project target dir: {proj_dir}")
    lname = project_name.lower()
    candidates = [
        p for p in proj_dir.rglob("*")
        if p.is_file()
        and (p.name == lname or p.name.endswith("-out"))
        and os.access(p, os.X_OK)
        and "native" not in p.parts
    ]
    if not candidates:
        raise FileNotFoundError(f"No native binary {lname} under {proj_dir}")
    candidates.sort(key=lambda p: p.stat().st_mtime, reverse=True)
    return candidates[0]


def collect_build_metrics(project_name: str, build_log: Path) -> Dict[str, Any]:
    proj_dir = SUITE_DIR / project_name / "target"
    bin_path = find_native_bin(project_name)
    bin_bytes = bin_path.stat().st_size
    ir_files = list(proj_dir.rglob("*.ll")) + list(proj_dir.rglob("*.bc"))
    ir_bytes = sum(p.stat().st_size for p in ir_files if p.is_file())
    obj_files = list(proj_dir.rglob("*.o"))
    obj_bytes = sum(p.stat().st_size for p in obj_files if p.is_file())

    metrics: Dict[str, Any] = {
        "project": project_name,
        "binary": str(bin_path),
        "binary_mb": round(bin_bytes / (1024 * 1024), 3),
        "ir_file_count": len(ir_files),
        "ir_mb": round(ir_bytes / (1024 * 1024), 3),
        "obj_mb": round(obj_bytes / (1024 * 1024), 3),
        "ir_gen_ms": None,
        "clang_compile_ms": None,
        "link_ms": None,
        "total_native_ms": None,
    }

    if build_log.exists():
        lines = build_log.read_text(errors="replace").splitlines()
        # Split log into ordered nativeLink blocks starting at "Linking (multithreadingEnabled="
        blocks: List[List[str]] = []
        cur: List[str] = []
        for ln in lines:
            if "Linking (multithreadingEnabled=" in ln:
                if cur:
                    blocks.append(cur)
                cur = [ln]
            elif cur:
                cur.append(ln)
        if cur:
            blocks.append(cur)
        # Match nativeLink blocks by project/binary name (with order fallback)
        # so partial builds never misattribute timings across projects.
        block: List[str] = []
        lname = project_name.lower()
        for b in blocks:
            joined = "\n".join(b).lower()
            if lname in joined or (
                ("helix" in lname and "helix gc" in joined and ("grpc" in lname) == ("grpc" in joined))
                or ("commix" in lname and "commix gc" in joined and ("grpc" in lname) == ("grpc" in joined))
            ):
                block = b
                break
        if not block:
            order = ["grpcHelix", "grpcCommix", "scalafmtHelix", "scalafmtCommix"]
            if len(blocks) == len(order) and project_name in order:
                block = blocks[order.index(project_name)]
        for ln in block:
            m_ir = re.search(r"Generating intermediate code \((\d+)\s*ms\)", ln)
            if m_ir:
                metrics["ir_gen_ms"] = int(m_ir.group(1))
            m_cmp = re.search(r"Compiling to native code \((\d+)\s*ms\)", ln)
            if m_cmp:
                metrics["clang_compile_ms"] = int(m_cmp.group(1))
            m_lnk = re.search(r"Linking native code .*?\((\d+)\s*ms\)", ln)
            if m_lnk:
                metrics["link_ms"] = int(m_lnk.group(1))
            m_tot = re.search(r"Total \((\d+)\s*ms\)", ln)
            if m_tot:
                metrics["total_native_ms"] = int(m_tot.group(1))
    return metrics


def extract_crash_forensics(
    bin_path: Path, stderr_path: Path, rc: Optional[int], env_overrides: Dict[str, str], cmd: List[str]
) -> Dict[str, Any]:
    sig_name = None
    if rc is not None and rc < 0:
        try:
            sig_name = signal.Signals(-rc).name
        except Exception:
            sig_name = f"SIG{-rc}"
    elif rc is not None and rc > 128:
        try:
            sig_name = signal.Signals(rc - 128).name
        except Exception:
            sig_name = f"SIG{rc - 128}"

    stderr_txt = stderr_path.read_text(errors="replace") if stderr_path.exists() else ""
    diag_hits = []
    for ln in stderr_txt.splitlines():
        if re.search(r"SIGSEGV|SIGBUS|SIGABRT|Assertion|Fatal|OutOfMemory|gc_stopping|address|pc=|skew", ln, re.I):
            diag_hits.append(ln)

    # Check latest macOS DiagnosticReports crash log matching binary name (last 60s)
    crash_report = None
    diag_dir = Path.home() / "Library" / "Logs" / "DiagnosticReports"
    if diag_dir.exists():
        now = time.time()
        matches = []
        for p in diag_dir.glob(f"*{bin_path.name}*"):
            try:
                if now - p.stat().st_mtime <= 90:
                    matches.append(p)
            except OSError:
                pass
        if matches:
            matches.sort(key=lambda p: p.stat().st_mtime, reverse=True)
            crash_report = str(matches[0])

    env_str = " ".join(f"{k}={shlex.quote(v)}" for k, v in sorted(env_overrides.items()))
    cmd_str = " ".join(shlex.quote(c) for c in cmd)
    return {
        "rc": rc,
        "signal": sig_name,
        "stderr_hits": diag_hits[:20],
        "crash_report": crash_report,
        "repro_cmd": f"{env_str} {cmd_str}".strip(),
    }


def run_grpc_round(
    gc: str,
    bin_path: Path,
    mode: str,
    concurrency: int,
    conns: int,
    heap_size: str,
    sessions: int,
    blob_size: int,
    warmup_s: int,
    duration_s: int,
    round_idx: int,
    run_dir: Path,
    extra_env: Optional[Dict[str, str]] = None,
    max_stw_threshold_ms: float = 20.0,
    preserve_helix_env: bool = False,
) -> Dict[str, Any]:
    port = pick_free_port()
    tag = f"{gc}_{mode}_c{concurrency}_{heap_size}_r{round_idx}"
    stats_file = run_dir / f"{tag}.gc.csv"
    stderr_file = run_dir / f"{tag}.stderr.log"
    stdout_file = run_dir / f"{tag}.stdout.log"
    for p in (stats_file, stderr_file, stdout_file):
        if p.exists():
            p.unlink()

    WORK_TMP_DIR.mkdir(parents=True, exist_ok=True)
    env_overrides = {
        "TMPDIR": str(WORK_TMP_DIR),
        "GC_INITIAL_HEAP_SIZE": heap_size,
        "GC_MAXIMUM_HEAP_SIZE": heap_size,
        "GC_STATS_FILE": str(stats_file),
        "SCALANATIVE_GC_LOG_LEVEL": "WARNING",
    }
    if gc == "helix":
        env_overrides["GC_HELIX_MEMORY_SUMMARY_ON_EXIT"] = "1"
    if extra_env:
        env_overrides.update(extra_env)
    if preserve_helix_env:
        env = os.environ.copy()
    else:
        env, _ = sanitize_helix_bench_env(os.environ)
    env.update(env_overrides)

    srv_cmd = [str(bin_path), str(port), str(sessions), str(blob_size)]
    peak_rss_mb = 0.0
    load_json: Dict[str, Any] = {}
    srv_rc: Optional[int] = None
    extra_anomalies: List[str] = []

    with stdout_file.open("wb") as out_f, stderr_file.open("wb") as err_f:
        srv = subprocess.Popen(srv_cmd, env=env, stdout=out_f, stderr=err_f)
        lg: Optional[subprocess.Popen] = None
        try:
            # Wait for GRPC_READY
            ready = False
            deadline = time.monotonic() + 20.0
            while time.monotonic() < deadline:
                if srv.poll() is not None:
                    srv_rc = srv.returncode
                    break
                if stdout_file.exists() and b"GRPC_READY" in stdout_file.read_bytes():
                    ready = True
                    break
                time.sleep(0.05)

            if not ready:
                extra_anomalies.append(f"NOT_READY(rc={srv_rc})")
            else:
                # Launch Rust h2_grpc_loadgen with file-backed stdout/stderr
                # (eliminates >64 KiB pipe backpressure deadlocks under error bursts).
                lg_stdout_file = run_dir / f"{tag}.loadgen.stdout.log"
                lg_stderr_file = run_dir / f"{tag}.loadgen.stderr.log"
                lg_cmd = [
                    str(LOADGEN_BIN),
                    "--addr", f"127.0.0.1:{port}",
                    "--mode", mode,
                    "--concurrency", str(concurrency),
                    "--conns", str(conns),
                    "--warmup", str(warmup_s),
                    "--duration", str(duration_s),
                ]
                lg_timed_out = False
                with lg_stdout_file.open("wb") as lg_out_f, lg_stderr_file.open("wb") as lg_err_f:
                    lg = subprocess.Popen(lg_cmd, stdout=lg_out_f, stderr=lg_err_f)
                    lg_deadline = time.monotonic() + warmup_s + duration_s + 30.0
                    while lg.poll() is None:
                        rss = sample_rss_mb(srv.pid)
                        if rss > peak_rss_mb:
                            peak_rss_mb = rss
                        if srv.poll() is not None:
                            srv_rc = srv.returncode
                            lg.terminate()
                            break
                        if time.monotonic() >= lg_deadline:
                            lg_timed_out = True
                            extra_anomalies.append(f"LOADGEN_TIMEOUT({warmup_s + duration_s + 30}s)")
                            if sys.platform == "darwin" and os.path.exists("/usr/bin/sample") and srv.poll() is None:
                                try:
                                    subprocess.run(
                                        ["/usr/bin/sample", str(srv.pid), "1", "-f", str(run_dir / f"{tag}.hang.sample.log")],
                                        capture_output=True,
                                        timeout=5,
                                    )
                                except Exception:
                                    pass
                            lg.kill()
                            break
                        time.sleep(0.15)
                    try:
                        lg.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        lg.kill()
                        lg.wait(timeout=5)
                        if not lg_timed_out:
                            extra_anomalies.append("LOADGEN_WAIT_TIMEOUT")
                lg_out = lg_stdout_file.read_text(errors="replace") if lg_stdout_file.exists() else ""
                lg_err = lg_stderr_file.read_text(errors="replace") if lg_stderr_file.exists() else ""
                if not lg_timed_out and lg.returncode != 0 and srv_rc is None:
                    extra_anomalies.append(
                        f"LOADGEN_FAIL(rc={lg.returncode}:{lg_err[:120]})"
                    )
                if lg_out.strip():
                    try:
                        load_json = json.loads(lg_out.strip().splitlines()[-1])
                    except ValueError:
                        extra_anomalies.append("LOADGEN_BAD_JSON")
        finally:
            if lg is not None and lg.poll() is None:
                try:
                    lg.kill()
                    lg.wait(timeout=5)
                except Exception:
                    pass
            if srv.poll() is None:
                srv.send_signal(signal.SIGINT)
                try:
                    srv.wait(timeout=4)
                except subprocess.TimeoutExpired:
                    srv.kill()
                    srv.wait()
            if srv_rc is None:
                # Normal SIGINT exit is -2 or 130
                srv_rc = srv.returncode

    gc_stats = parse_gc_stats_csv(stats_file, gc)
    crashed = srv_rc not in (0, -signal.SIGINT, 130, -signal.SIGTERM, 143)
    stderr_txt = stderr_file.read_text(errors="replace") if stderr_file.exists() else ""
    skew_info = parse_helix_skew_warnings(stderr_txt)
    skew_warns = skew_info["total"]
    mem_summary = parse_helix_memory_summary(stderr_txt) if gc == "helix" else None
    anomalies: List[str] = list(extra_anomalies)
    if crashed:
        anomalies.append(f"CRASH(rc={srv_rc})")
    if load_json.get("errors", 0) > 0:
        anomalies.append(f"LOAD_ERRORS({load_json.get('errors')})")
    if load_json.get("mismatches", 0) > 0:
        anomalies.append(f"MISMATCHES({load_json.get('mismatches')})")
    if gc_stats["max_stw_ms"] > max_stw_threshold_ms:
        anomalies.append(f"MAX_STW_GT_{max_stw_threshold_ms}ms({gc_stats['max_stw_ms']:.3f}ms)")
    if gc == "helix" and gc_stats["full_stw_count"] > 0:
        anomalies.append(f"FULL_STW({gc_stats['full_stw_count']})")
    if skew_warns > 0:
        anomalies.append(f"SKEW_WARNS({skew_warns})")

    forensics = None
    if anomalies:
        forensics = extract_crash_forensics(bin_path, stderr_file, srv_rc, env_overrides, srv_cmd)

    return {
        "gc": gc,
        "mode": mode,
        "c": concurrency,
        "heap": heap_size,
        "round": round_idx,
        "peak_rss_mb": round(peak_rss_mb, 2),
        "load": load_json,
        "gc_stats": gc_stats,
        "skew_warns": skew_warns,
        "skew_detail": skew_info,
        "mem_summary": mem_summary,
        "anomalies": anomalies,
        "forensics": forensics,
    }


def collect_scalafmt_targets(max_files: int = 120) -> List[str]:
    files = sorted(
        str(p)
        for p in (REPO_ROOT / "tools" / "src" / "main" / "scala").rglob("*.scala")
    )
    if len(files) < max_files:
        files += sorted(
            str(p)
            for p in (REPO_ROOT / "nir" / "src" / "main" / "scala").rglob("*.scala")
        )
    return files[:max_files]


def run_scalafmt_round(
    gc: str,
    bin_path: Path,
    heap_size: str,
    files: List[str],
    round_idx: int,
    run_dir: Path,
    extra_env: Optional[Dict[str, str]] = None,
    max_stw_threshold_ms: float = 20.0,
    preserve_helix_env: bool = False,
) -> Dict[str, Any]:
    tag = f"{gc}_scalafmt_{heap_size}_r{round_idx}"
    stats_file = run_dir / f"{tag}.gc.csv"
    stderr_file = run_dir / f"{tag}.stderr.log"
    stdout_file = run_dir / f"{tag}.stdout.log"
    for p in (stats_file, stderr_file, stdout_file):
        if p.exists():
            p.unlink()

    WORK_TMP_DIR.mkdir(parents=True, exist_ok=True)
    env_overrides = {
        "TMPDIR": str(WORK_TMP_DIR),
        "GC_INITIAL_HEAP_SIZE": heap_size,
        "GC_MAXIMUM_HEAP_SIZE": heap_size,
        "GC_STATS_FILE": str(stats_file),
        "SCALANATIVE_GC_LOG_LEVEL": "WARNING",
    }
    if gc == "helix":
        env_overrides["GC_HELIX_MEMORY_SUMMARY_ON_EXIT"] = "1"
    if extra_env:
        env_overrides.update(extra_env)
    if preserve_helix_env:
        env = os.environ.copy()
    else:
        env, _ = sanitize_helix_bench_env(os.environ)
    env.update(env_overrides)

    cmd = [
        str(bin_path),
        "--config", str(REPO_ROOT / ".scalafmt.conf"),
        "--test",
        "--non-interactive",
    ] + files

    t0 = time.perf_counter()
    peak_rss_mb = 0.0
    timed_out = False
    timeout_s = 45.0
    with stdout_file.open("wb") as out_f, stderr_file.open("wb") as err_f:
        proc = subprocess.Popen(cmd, env=env, stdout=out_f, stderr=err_f)
        try:
            while proc.poll() is None:
                rss = sample_rss_mb(proc.pid)
                if rss > peak_rss_mb:
                    peak_rss_mb = rss
                if time.perf_counter() - t0 > timeout_s:
                    timed_out = True
                    proc.kill()
                    try:
                        proc.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        pass
                    break
                time.sleep(0.05)
        finally:
            if proc.poll() is None:
                try:
                    proc.kill()
                    proc.wait(timeout=5)
                except Exception:
                    pass
        rc = proc.returncode if not timed_out else -124
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    gc_stats = parse_gc_stats_csv(stats_file, gc)
    stderr_txt = stderr_file.read_text(errors="replace")
    stdout_txt = stdout_file.read_text(errors="replace") if stdout_file.exists() else ""
    out_sha256 = normalize_scalafmt_stdout_sha(stdout_txt)
    skew_info = parse_helix_skew_warnings(stderr_txt)
    skew_warns = skew_info["total"]
    mem_summary = parse_helix_memory_summary(stderr_txt) if gc == "helix" else None
    # scalafmt --test returns 0 if all formatted (or 1 if unformatted files exist — consistent across both GCs!)
    crashed = timed_out or rc not in (0, 1)
    anomalies: List[str] = []
    if timed_out:
        anomalies.append(f"TIMEOUT({int(timeout_s)}s)")
    elif crashed:
        anomalies.append(f"CRASH(rc={rc})")
    if gc_stats["max_stw_ms"] > max_stw_threshold_ms:
        anomalies.append(f"MAX_STW_GT_{max_stw_threshold_ms}ms({gc_stats['max_stw_ms']:.3f}ms)")
    if skew_warns > 0:
        anomalies.append(f"SKEW_WARNS({skew_warns})")
    forensics = (
        extract_crash_forensics(bin_path, stderr_file, rc, env_overrides, cmd[:6] + [f"<{len(files)} files>"])
        if anomalies
        else None
    )
    return {
        "gc": gc,
        "mode": "scalafmt_test",
        "files": len(files),
        "heap": heap_size,
        "round": round_idx,
        "rc": rc,
        "out_sha256": out_sha256,
        "elapsed_ms": round(elapsed_ms, 2),
        "files_per_sec": round(len(files) / (elapsed_ms / 1000.0), 2),
        "peak_rss_mb": round(peak_rss_mb, 2),
        "gc_stats": gc_stats,
        "skew_warns": skew_warns,
        "skew_detail": skew_info,
        "mem_summary": mem_summary,
        "anomalies": anomalies,
        "forensics": forensics,
    }


def summarize_grpc_rounds(rounds: List[Dict[str, Any]]) -> Dict[str, Any]:
    qps = [r["load"].get("qps", 0.0) for r in rounds]
    mps = [r["load"].get("msg_per_sec", 0.0) for r in rounds]
    p50 = [r["load"].get("p50_ms", 0.0) for r in rounds]
    p95 = [r["load"].get("p95_ms", 0.0) for r in rounds]
    p99 = [r["load"].get("p99_ms", 0.0) for r in rounds]
    lmax = [r["load"].get("max_ms", 0.0) for r in rounds]
    rss = [r["peak_rss_mb"] for r in rounds]
    max_stw = [r["gc_stats"]["max_stw_ms"] for r in rounds]
    max_wrk = [r["gc_stats"]["max_work_ms"] for r in rounds]
    tot_stw = [r["gc_stats"]["total_stw_ms"] for r in rounds]
    errs = sum(r["load"].get("errors", 0) for r in rounds)
    mism = sum(r["load"].get("mismatches", 0) for r in rounds)
    fulls = sum(r["gc_stats"].get("full_stw_count", 0) for r in rounds)
    satb_fb = sum(r["gc_stats"].get("satb_fallbacks", 0) for r in rounds)
    yc_cnts = [r["gc_stats"].get("yc_count", 0) for r in rounds]
    promo_mbs = [r["gc_stats"].get("total_promoted_mb", 0.0) for r in rounds]

    # Aggregate median phase breakdown across rounds
    phase_names = sorted({p for r in rounds for p in r["gc_stats"]["phases"].keys()})
    phases_med = {}
    for pn in phase_names:
        cnts = [r["gc_stats"]["phases"].get(pn, {}).get("count", 0) for r in rounds]
        tots = [r["gc_stats"]["phases"].get(pn, {}).get("total_ms", 0.0) for r in rounds]
        p99s = [r["gc_stats"]["phases"].get(pn, {}).get("p99_ms", 0.0) for r in rounds]
        maxs = [r["gc_stats"]["phases"].get(pn, {}).get("max_ms", 0.0) for r in rounds]
        phases_med[pn] = {
            "count_med": int(statistics.median(cnts)),
            "total_ms_med": round(statistics.median(tots), 3),
            "p99_ms_med": round(statistics.median(p99s), 3),
            "max_ms_worst": round(max(maxs), 3),
        }

    return {
        "qps_med": round(statistics.median(qps), 1),
        "msg_s_med": round(statistics.median(mps), 1),
        "p50_ms_med": round(statistics.median(p50), 3),
        "p95_ms_med": round(statistics.median(p95), 3),
        "p99_ms_med": round(statistics.median(p99), 3),
        "lat_max_ms_worst": round(max(lmax), 3),
        "rss_mb_med": round(statistics.median(rss), 1),
        "stw_tot_ms_med": round(statistics.median(tot_stw), 2),
        "stw_max_ms_worst": round(max(max_stw), 3),
        "wrk_max_ms_worst": round(max(max_wrk), 3),
        "errors_total": errs,
        "mismatches_total": mism,
        "full_stw_total": fulls,
        "satb_fallbacks_total": satb_fb,
        "yc_count_med": int(statistics.median(yc_cnts)),
        "promoted_mb_med": round(statistics.median(promo_mbs), 3),
        "phases": phases_med,
        "anomalies": [a for r in rounds for a in r["anomalies"]],
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Helix vs Commix HTTP/2 gRPC + scalafmt Stress Suite")
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--warmup", type=int, default=5)
    ap.add_argument("--duration", type=int, default=60)
    ap.add_argument("--heaps", default="64M,256M,1G", help="Comma-separated heap sizes for gRPC scenes")
    ap.add_argument("--scalafmt-heaps", default="128M,512M", help="Comma-separated heap sizes for scalafmt")
    ap.add_argument("--scenes", default="echo,nested,server_stream,bidi_stream,scalafmt")
    ap.add_argument("--gcs", default="helix,commix")
    ap.add_argument("--max-stw-ms", type=float, default=20.0)
    ap.add_argument(
        "--old-trigger-ratio",
        type=float,
        default=0.0,
        help="Optional override for GC_HELIX_OLD_TRIGGER_RATIO in [0.05, 1.0) on Helix runs",
    )
    ap.add_argument(
        "--periodic-gc-sec",
        type=float,
        default=0.0,
        help="Optional GC_HELIX_PERIODIC_GC_SEC idle collection interval in seconds on Helix runs",
    )
    ap.add_argument(
        "--require-quiet-host",
        action="store_true",
        help=f"Abort with exit {BENCH_EXIT_INCONCLUSIVE} (INCONCLUSIVE) on noisy host",
    )
    ap.add_argument("--max-quiet-load-ratio", type=float, default=0.35)
    ap.add_argument("--preserve-helix-env", action="store_true", help="Keep ambient GC_HELIX_* env vars")
    ap.add_argument("--strict-freshness", action="store_true", help="Fail fast (rc=2) if any Helix binary is older than gc/helix sources")
    ap.add_argument("--out", default=str(RESULTS_DIR / "stress_report.json"))
    args = ap.parse_args()

    if args.rounds < 1 or args.warmup < 0 or args.duration < 1:
        print("ERROR: require --rounds >= 1, --warmup >= 0, --duration >= 1", file=sys.stderr)
        return 2
    if args.old_trigger_ratio != 0.0 and not (0.05 <= args.old_trigger_ratio < 1.0):
        print("ERROR: --old-trigger-ratio must be 0 (default) or within [0.05, 1.0)", file=sys.stderr)
        return 2
    if args.periodic_gc_sec < 0.0:
        print("ERROR: --periodic-gc-sec must be >= 0", file=sys.stderr)
        return 2

    valid_gcs = {"helix", "commix"}
    valid_scenes = {"echo", "nested", "server_stream", "bidi_stream", "scalafmt"}
    gcs = [g.strip() for g in args.gcs.split(",") if g.strip()]
    scenes = [s.strip() for s in args.scenes.split(",") if s.strip()]
    if not gcs or any(g not in valid_gcs for g in gcs):
        print(f"ERROR: invalid --gcs={args.gcs!r}; expected subset of {sorted(valid_gcs)}", file=sys.stderr)
        return 2
    if not scenes or any(s not in valid_scenes for s in scenes):
        print(f"ERROR: invalid --scenes={args.scenes!r}; expected subset of {sorted(valid_scenes)}", file=sys.stderr)
        return 2
    heaps = [h.strip() for h in args.heaps.split(",") if h.strip()]
    sfmt_heaps = [h.strip() for h in args.scalafmt_heaps.split(",") if h.strip()]

    cpu_budget = probe_host_cpu_budget()
    is_quiet, quiet_reason, quiet_details = check_quiet_host(
        max_load_ratio=args.max_quiet_load_ratio, cpu_budget=cpu_budget
    )
    if not is_quiet:
        if args.require_quiet_host:
            print(
                f"[INCONCLUSIVE] Quiet-host gate failed ({quiet_reason}); "
                f"returning exit {BENCH_EXIT_INCONCLUSIVE} without claiming PASS or regression FAIL.",
                file=sys.stderr,
            )
            return BENCH_EXIT_INCONCLUSIVE
        print(
            f"WARNING: noisy host detected ({quiet_reason}); pass --require-quiet-host to enforce exit {BENCH_EXIT_INCONCLUSIVE}.",
            file=sys.stderr,
        )

    if args.preserve_helix_env:
        scrubbed_env: List[str] = []
    else:
        _, scrubbed_env = sanitize_helix_bench_env(os.environ)
        if scrubbed_env:
            print(
                f"[env-hygiene] scrubbing ambient GC_HELIX_* vars ({', '.join(scrubbed_env)}) "
                "from stress subprocesses; pass --preserve-helix-env to retain."
            )

    build_log = SUITE_DIR / "build_metrics.log"
    build_metrics = {}
    bins: Dict[str, Path] = {}
    for proj in ("grpcHelix", "grpcCommix", "scalafmtHelix", "scalafmtCommix"):
        try:
            bm = collect_build_metrics(proj, build_log)
            build_metrics[proj] = bm
            bins[proj] = Path(bm["binary"])
        except FileNotFoundError:
            pass

    # Fail loudly if any requested scene's required binary or loadgen is missing.
    want_grpc = any(s in scenes for s in ("echo", "nested", "server_stream", "bidi_stream"))
    want_sfmt = "scalafmt" in scenes
    if not want_grpc and not want_sfmt:
        print(f"ERROR: no valid scenes requested in --scenes={args.scenes!r}", file=sys.stderr)
        return 2
    missing: List[str] = []
    if want_grpc:
        if not (LOADGEN_BIN.exists() and os.access(LOADGEN_BIN, os.X_OK)):
            missing.append(str(LOADGEN_BIN))
        for gc in gcs:
            proj = "grpcHelix" if gc == "helix" else "grpcCommix"
            if proj not in bins:
                missing.append(proj)
    if want_sfmt:
        for gc in gcs:
            proj = "scalafmtHelix" if gc == "helix" else "scalafmtCommix"
            if proj not in bins:
                missing.append(proj)
    if missing:
        print(f"ERROR: missing required stress-suite binaries: {', '.join(missing)}", file=sys.stderr)
        return 2

    if "helix" in gcs:
        fresh_checks = []
        if want_grpc and "grpcHelix" in bins:
            fresh_checks.append(("grpcHelix", bins["grpcHelix"]))
        if want_sfmt and "scalafmtHelix" in bins:
            fresh_checks.append(("scalafmtHelix", bins["scalafmtHelix"]))
        if fresh_checks:
            _, stale_bins = find_stale_helix_binaries(REPO_ROOT, fresh_checks)
            if stale_bins:
                if args.strict_freshness:
                    print(
                        f"ERROR: stale Helix binaries detected ({', '.join(stale_bins)}); relink before benchmarking.",
                        file=sys.stderr,
                    )
                    return 2
                print(
                    f"WARNING: stale Helix binaries detected ({', '.join(stale_bins)}).",
                    file=sys.stderr,
                )

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    run_dir = RESULTS_DIR / f"run_{int(time.time())}"
    run_dir.mkdir(parents=True, exist_ok=True)

    print("=== BUILD & ARTIFACT METRICS ===")
    for k, bm in build_metrics.items():
        print(
            f"  {k:16s} bin={bm['binary_mb']:6.2f}MB  ir={bm['ir_mb']:6.2f}MB ({bm['ir_file_count']} files) "
            f"obj={bm['obj_mb']:6.2f}MB  irGen={bm['ir_gen_ms']}ms  clang={bm['clang_compile_ms']}ms  link={bm['link_ms']}ms"
        )

    # Scene matrix: (mode, concurrency_list, conns, sessions_for_heap_fn)
    grpc_specs = []
    if "echo" in scenes:
        grpc_specs.append(("echo", [8, 32], 4))
    if "nested" in scenes:
        grpc_specs.append(("nested", [8, 32], 4))
    if "server_stream" in scenes:
        grpc_specs.append(("server_stream", [8, 32], 4))
    if "bidi_stream" in scenes:
        grpc_specs.append(("bidi_stream", [8, 16, 32], 4))

    def sessions_for_heap(h: str) -> Tuple[int, int]:
        u = h.upper()
        if u.endswith("G"):
            mb = int(u[:-1]) * 1024
        elif u.endswith("M"):
            mb = int(u[:-1])
        else:
            mb = 64
        # Keep ~15-25% live Old-gen occupancy across tiers
        if mb <= 64:
            return (4096, 1024)   # ~8-10 MB Old
        if mb <= 256:
            return (16384, 2048)  # ~40-50 MB Old
        return (65536, 2048)      # ~160-200 MB Old

    report: Dict[str, Any] = {
        "config": vars(args),
        "host_cpu_budget": cpu_budget,
        "quiet_host": {"is_quiet": is_quiet, **quiet_details},
        "scrubbed_helix_env": scrubbed_env,
        "build_metrics": build_metrics,
        "grpc": [],
        "scalafmt": [],
        "any_anomaly": False,
    }

    for heap_sz in heaps:
        sess, blob = sessions_for_heap(heap_sz)
        for mode, concs, conns in grpc_specs:
            for c in concs:
                pair_entry: Dict[str, Any] = {
                    "heap": heap_sz,
                    "mode": mode,
                    "c": c,
                    "sessions": sess,
                    "blob": blob,
                    "results": {},
                }
                print(f"\n--- GRPC scene={mode} c={c} heap={heap_sz} (sessions={sess}x{blob}B, {args.warmup}s+{args.duration}s x {args.rounds}) ---")
                for gc in gcs:
                    proj = "grpcHelix" if gc == "helix" else "grpcCommix"
                    if proj not in bins:
                        continue
                    helix_extra_env: Dict[str, str] = {}
                    if gc == "helix":
                        if args.old_trigger_ratio > 0.0:
                            helix_extra_env["GC_HELIX_OLD_TRIGGER_RATIO"] = (
                                f"{args.old_trigger_ratio:.2f}".rstrip("0").rstrip(".")
                            )
                        if args.periodic_gc_sec > 0.0:
                            helix_extra_env["GC_HELIX_PERIODIC_GC_SEC"] = str(
                                args.periodic_gc_sec
                            )
                    rounds = []
                    for r_idx in range(1, args.rounds + 1):
                        res = run_grpc_round(
                            gc,
                            bins[proj],
                            mode,
                            c,
                            conns,
                            heap_sz,
                            sess,
                            blob,
                            args.warmup,
                            args.duration,
                            r_idx,
                            run_dir,
                            extra_env=helix_extra_env or None,
                            max_stw_threshold_ms=args.max_stw_ms,
                            preserve_helix_env=args.preserve_helix_env,
                        )
                        rounds.append(res)
                        if res["anomalies"]:
                            if gc == "helix" or "helix" not in gcs:
                                report["any_anomaly"] = True
                            print(f"    [ANOMALY] {gc} r{r_idx}: {res['anomalies']} repro={res['forensics']['repro_cmd'] if res['forensics'] else ''}")
                    summ = summarize_grpc_rounds(rounds)
                    pair_entry["results"][gc] = {"summary": summ, "rounds": rounds}
                    ph_str = " ".join(
                        f"{k}:{v['count_med']}/{v['total_ms_med']:.1f}ms(p99={v['p99_ms_med']:.2f},max={v['max_ms_worst']:.2f})"
                        for k, v in summ["phases"].items()
                    )
                    print(
                        f"  {gc:6s} | QPS={summ['qps_med']:9.1f} msg/s={summ['msg_s_med']:9.1f} "
                        f"p50={summ['p50_ms_med']:6.2f} p95={summ['p95_ms_med']:6.2f} p99={summ['p99_ms_med']:6.2f} max={summ['lat_max_ms_worst']:6.2f}ms "
                        f"RSS={summ['rss_mb_med']:6.1f}MB STWmax={summ['stw_max_ms_worst']:6.2f}ms WrkMax={summ['wrk_max_ms_worst']:5.2f}ms "
                        f"err={summ['errors_total']} mism={summ['mismatches_total']} | {ph_str}"
                    )
                if "helix" in pair_entry["results"] and "commix" in pair_entry["results"]:
                    hq = pair_entry["results"]["helix"]["summary"]["qps_med"]
                    cq = pair_entry["results"]["commix"]["summary"]["qps_med"]
                    ratio = (hq / cq) if cq > 0 else 0.0
                    print(f"  => Helix/Commix QPS ratio: {ratio:.3f}x")
                report["grpc"].append(pair_entry)

    if "scalafmt" in scenes:
        sfmt_files = collect_scalafmt_targets(120)
        for heap_sz in sfmt_heaps:
            entry: Dict[str, Any] = {"heap": heap_sz, "files": len(sfmt_files), "results": {}}
            print(f"\n--- SCALAFMT --test ({len(sfmt_files)} Scala files, heap={heap_sz}, x {args.rounds}) ---")
            for gc in gcs:
                proj = "scalafmtHelix" if gc == "helix" else "scalafmtCommix"
                if proj not in bins:
                    continue
                # 1 untimed warmup run
                _ = run_scalafmt_round(gc, bins[proj], heap_sz, sfmt_files, 0, run_dir, max_stw_threshold_ms=args.max_stw_ms, preserve_helix_env=args.preserve_helix_env)
                rounds = []
                for r_idx in range(1, args.rounds + 1):
                    res = run_scalafmt_round(gc, bins[proj], heap_sz, sfmt_files, r_idx, run_dir, max_stw_threshold_ms=args.max_stw_ms, preserve_helix_env=args.preserve_helix_env)
                    rounds.append(res)
                    if res["anomalies"]:
                        if gc == "helix" or "helix" not in gcs:
                            report["any_anomaly"] = True
                        print(f"    [ANOMALY] {gc} r{r_idx}: {res['anomalies']}")
                med_ms = round(statistics.median([r["elapsed_ms"] for r in rounds]), 2)
                med_fps = round(statistics.median([r["files_per_sec"] for r in rounds]), 2)
                med_rss = round(statistics.median([r["peak_rss_mb"] for r in rounds]), 1)
                max_stw = round(max(r["gc_stats"]["max_stw_ms"] for r in rounds), 3)
                tot_stw = round(statistics.median([r["gc_stats"]["total_stw_ms"] for r in rounds]), 2)
                rcs = sorted({r["rc"] for r in rounds})
                hashes = sorted({r["out_sha256"] for r in rounds})
                entry["results"][gc] = {
                    "elapsed_ms_med": med_ms,
                    "files_per_sec_med": med_fps,
                    "rss_mb_med": med_rss,
                    "stw_tot_ms_med": tot_stw,
                    "stw_max_ms_worst": max_stw,
                    "rcs": rcs,
                    "out_hashes": hashes,
                    "rounds": rounds,
                }
                print(
                    f"  {gc:6s} | elapsed={med_ms:8.1f}ms ({med_fps:6.1f} files/s) "
                    f"RSS={med_rss:6.1f}MB STWtot={tot_stw:6.1f}ms STWmax={max_stw:6.2f}ms rc={rcs} sha={hashes}"
                )
            if "helix" in entry["results"] and "commix" in entry["results"]:
                hm = entry["results"]["helix"]["elapsed_ms_med"]
                cm = entry["results"]["commix"]["elapsed_ms_med"]
                h_rcs = entry["results"]["helix"]["rcs"]
                c_rcs = entry["results"]["commix"]["rcs"]
                h_hashes = entry["results"]["helix"]["out_hashes"]
                c_hashes = entry["results"]["commix"]["out_hashes"]
                h_rounds = entry["results"]["helix"]["rounds"]
                c_rounds = entry["results"]["commix"]["rounds"]
                rc_ok = h_rcs == c_rcs
                sha_ok = h_hashes == c_hashes
                for hr, cr in zip(h_rounds, c_rounds):
                    if cr["rc"] == 0 and (hr["rc"] != 0 or hr["out_sha256"] != cr["out_sha256"]):
                        report["any_anomaly"] = True
                print(f"  => Helix/Commix speedup: {(cm / hm) if hm > 0 else 0.0:.3f}x  rc_match={rc_ok} sha_match={sha_ok}")
            report["scalafmt"].append(entry)

    out_path = Path(args.out)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2))
    print(f"\nReport written to {out_path}")
    return 1 if report["any_anomaly"] else 0


if __name__ == "__main__":
    sys.exit(main())
