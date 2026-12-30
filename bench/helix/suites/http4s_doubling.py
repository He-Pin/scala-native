#!/usr/bin/env python3
"""
Repeatable Full Doubling-Ladder & High-Concurrency http4s Sweep (16M -> 12G).

Runs Helix and/or Commix across power-of-2 heap tiers (16M..12G, bounded to
85% of effective host/container RAM unless `--allow-oversubscribe`) with:
  - ambient `GC_HELIX_*` environment scrubbing (unless `--preserve-helix-env`)
  - quiet-host contention gating (`--require-quiet-host`, `exit 3 = INCONCLUSIVE`)
  - automatic POSIX `RLIMIT_NOFILE` elevation (prevents macOS `c=256` EMFILE)
  - pluggable keep-alive loadgen (`http_load_bench` or `wrk --latency`, `--concurrencies`)
  - optional counterbalanced `ABBA` paired interleaving (`--gc both --abba`)
  - continuous RSS drift sampling + `GC_HELIX_MEMORY_SUMMARY_ON_EXIT=1` footprint capture
  - accurate raw GC_STATS_FILE CSV parsing + parallel/card-scan skew warning capture
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import threading
import time
import urllib.request

BENCH_ROOT = Path(__file__).resolve().parent.parent
if str(BENCH_ROOT) not in sys.path:
    sys.path.insert(0, str(BENCH_ROOT))

from lib.common import (
    BENCH_EXIT_INCONCLUSIVE,
    build_abba_schedule,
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
    sample_rss_mb,
    sanitize_helix_bench_env,
    summarize_abba_pairs,
    tcp_port_open,
)

REPO_ROOT = BENCH_ROOT.parent.parent
BENCH_DIR = REPO_ROOT / "target" / "Release" / "bench_head_vs_commix"
DEFAULT_LOAD_BIN = REPO_ROOT / "target" / "Release" / "http_load_bench"
DEFAULT_WORK_DIR = REPO_ROOT / "target" / "Debug" / "http4s_doubling_runs"
DEFAULT_OUT = REPO_ROOT / "target" / "Release" / "helix_bench_results" / "http4s_doubling.json"

# Full doubling ladder: (heapSize, liveSessions [pow2], serviceDurSec, oldTriggerRatio)
TIERS = [
    ("16M",     2048, 60, "0.40"),
    ("32M",     4096, 60, "0.40"),
    ("64M",     8192, 60, "0.40"),
    ("128M",   16384, 60, "0.38"),
    ("256M",   32768, 60, "0.38"),
    ("512M",   65536, 60, "0.35"),
    ("1G",    262144, 60, "0.35"),
    ("2G",    524288, 60, "0.35"),
    ("4G",   1048576, 60, "0.35"),
    ("8G",   2097152, 60, "0.28"),
    ("12G",  2097152, 60, "0.18"),
]


def _resolve_bin(cli_val, env_key, candidates):
    if cli_val:
        return str(Path(cli_val).expanduser().resolve())
    env_val = os.environ.get(env_key)
    if env_val:
        return str(Path(env_val).expanduser().resolve())
    for c in candidates:
        p = Path(c).expanduser()
        if p.exists() and os.access(p, os.X_OK):
            return str(p.resolve())
    return str(Path(candidates[0]).expanduser())


def _resolve_load_tool(requested_tool, load_bin_arg):
    """Resolve `(tool_name, executable_path)` for `http_load_bench` or `wrk`."""
    hb = _resolve_bin(load_bin_arg, "HTTP_LOAD_BIN", [DEFAULT_LOAD_BIN])
    wrk = shutil.which("wrk") or ""
    if requested_tool == "http_load_bench":
        if os.path.exists(hb) and os.access(hb, os.X_OK):
            return ("http_load_bench", hb)
        return ("http_load_bench", "")
    if requested_tool == "wrk":
        return ("wrk", wrk)
    if os.path.exists(hb) and os.access(hb, os.X_OK):
        return ("http_load_bench", hb)
    if wrk:
        return ("wrk", wrk)
    return ("http_load_bench", "")


def _run_monitored_cmd(cmd, timeout_s, srv_proc):
    """Run loadgen `cmd` with background pipe drain, RSS sampling & early crash abort."""
    rss_samples = []
    out_chunks = []
    try:
        lg = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    except OSError as exc:
        return {
            "timed_out": False,
            "server_died": srv_proc.poll() is not None,
            "rc": -1,
            "raw_out": str(exc),
            "rss_samples": rss_samples,
        }

    def _drain_stdout():
        assert lg.stdout is not None
        try:
            data = lg.stdout.read()
            if data:
                out_chunks.append(data)
        finally:
            try:
                lg.stdout.close()
            except Exception:
                pass

    reader = threading.Thread(target=_drain_stdout, daemon=True)
    reader.start()
    deadline = time.monotonic() + timeout_s
    timed_out = False
    server_died = False
    try:
        while lg.poll() is None:
            if srv_proc.poll() is not None:
                server_died = True
                lg.terminate()
                break
            rss = sample_rss_mb(srv_proc.pid)
            if rss > 0.0:
                rss_samples.append(rss)
            if time.monotonic() >= deadline:
                timed_out = True
                lg.kill()
                break
            time.sleep(0.25)
        try:
            lg.wait(timeout=10)
        except subprocess.TimeoutExpired:
            if not server_died:
                timed_out = True
            lg.kill()
            lg.wait(timeout=5)
        if not server_died and srv_proc.poll() is not None:
            server_died = True
    finally:
        if lg.poll() is None:
            try:
                lg.kill()
                lg.wait(timeout=5)
            except Exception:
                pass
        reader.join(timeout=5.0)
    return {
        "timed_out": timed_out,
        "server_died": server_died,
        "rc": -124 if timed_out else (lg.returncode if lg.returncode is not None else -1),
        "raw_out": "".join(out_chunks),
        "rss_samples": rss_samples,
    }


def _run_load_phase(tool_name, tool_bin, port, path, conns, dur_s, warm_s, wrk_threads, srv_proc):
    """Run one HTTP/1.1 keep-alive load phase while sampling server RSS periodically."""
    rss_samples = []
    if tool_name == "wrk":
        threads = max(1, min(wrk_threads, conns))
        url = f"http://127.0.0.1:{port}{path}"
        if warm_s > 0:
            w_cmd = [tool_bin, "-t", str(threads), "-c", str(conns), "-d", f"{warm_s}s", url]
            wr = _run_monitored_cmd(w_cmd, warm_s + 20, srv_proc)
            rss_samples.extend(wr["rss_samples"])
            if wr["timed_out"] or wr["server_died"] or wr["rc"] != 0:
                return {
                    "timed_out": wr["timed_out"],
                    "server_died": wr["server_died"],
                    "rc": wr["rc"],
                    "parse_ok": False,
                    "rps": 0,
                    "p99_ms": 0.0,
                    "errors": 1,
                    "rss_samples": rss_samples,
                }
        cmd = [tool_bin, "-t", str(threads), "-c", str(conns), "-d", f"{dur_s}s", "--latency", url]
        timeout_s = dur_s + 30
    else:
        cmd = [tool_bin, "127.0.0.1", str(port), path, str(conns), str(dur_s), str(warm_s)]
        timeout_s = dur_s + warm_s + 30

    mr = _run_monitored_cmd(cmd, timeout_s, srv_proc)
    rss_samples.extend(mr["rss_samples"])
    if mr["timed_out"] or mr["server_died"] or mr["rc"] != 0:
        return {
            "timed_out": mr["timed_out"],
            "server_died": mr["server_died"],
            "rc": mr["rc"],
            "parse_ok": False,
            "rps": 0,
            "p99_ms": 0.0,
            "errors": 1,
            "rss_samples": rss_samples,
        }

    raw_out = mr["raw_out"]
    if tool_name == "wrk":
        parsed = parse_wrk_output(raw_out)
        return {
            "timed_out": False,
            "server_died": False,
            "rc": 0,
            "parse_ok": bool(parsed["parsed"] and parsed["rps"] > 0),
            "rps": parsed["rps"],
            "p99_ms": parsed["p99_ms"],
            "errors": parsed["errors"],
            "rss_samples": rss_samples,
        }

    m_rps = re.search(r"RPS=(\d+)", raw_out)
    m_err = re.search(r"err=(\d+)", raw_out)
    m_p99 = re.search(r"p99=([0-9.]+)", raw_out)
    rps_val = int(m_rps.group(1)) if m_rps else 0
    return {
        "timed_out": False,
        "server_died": False,
        "rc": 0,
        "parse_ok": bool(m_rps and rps_val > 0),
        "rps": rps_val,
        "p99_ms": float(m_p99.group(1)) if m_p99 else 0.0,
        "errors": int(m_err.group(1)) if m_err else 0,
        "rss_samples": rss_samples,
    }


def run_tier(
    gc_kind,
    srv_bin,
    tool_name,
    tool_bin,
    work_dir,
    heap_sz,
    cache_sz,
    dur,
    old_trig,
    base_env=None,
    concurrencies=(32, 64),
    json_dur=5,
    wrk_threads=4,
    run_suffix="",
    periodic_gc_sec=0.0,
):
    port = pick_free_port()
    wd = Path(work_dir)
    tag = f"doubling_{gc_kind}_{heap_sz}{run_suffix}"
    csv_path = wd / f"{tag}.csv"
    stdout_path = wd / f"{tag}.stdout.log"
    stderr_path = wd / f"{tag}.stderr.log"
    for p in (csv_path, stdout_path, stderr_path):
        if p.exists():
            p.unlink()

    if base_env is not None:
        env = dict(base_env)
    else:
        env, _ = sanitize_helix_bench_env(os.environ)
    env["TMPDIR"] = str(work_dir)
    env["GC_INITIAL_HEAP_SIZE"] = heap_sz
    env["GC_MAXIMUM_HEAP_SIZE"] = heap_sz
    if gc_kind == "helix":
        env["GC_HELIX_OLD_TRIGGER_RATIO"] = old_trig
        if periodic_gc_sec > 0.0:
            env["GC_HELIX_PERIODIC_GC_SEC"] = str(periodic_gc_sec)
        env["GC_HELIX_MEMORY_SUMMARY_ON_EXIT"] = "1"
    env["GC_STATS_FILE"] = str(csv_path)
    env["SCALANATIVE_GC_LOG_LEVEL"] = "WARNING"

    metrics = {
        "gc": gc_kind,
        "tier": heap_sz,
        "sessions": cache_sz,
        "load_tool": tool_name,
        "json_rps": 0,
        "svc32_rps": 0,
        "svc64_rps": 0,
        "svc64_p99": 0.0,
        "concurrencies": {},
        "errors": 0,
        "rss_mb": 0.0,
        "rss_after_json_mb": 0.0,
        "rss_peak_mb": 0.0,
        "rss_steady_drift_mb": 0.0,
        "stats_exists": False,
        "stw_cnt": 0,
        "stw_p99": 0.0,
        "stw_max": 0.0,
        "work_max": 0.0,
        "ttsp_max": 0.0,
        "full_cnt": 0,
        "young_cnt": 0,
        "young_max": 0.0,
        "mark_cnt": 0,
        "mark_max": 0.0,
        "grp_cnt": 0,
        "grp_max": 0.0,
        "satb_fallbacks": 0,
        "yc_count": 0,
        "total_promoted_bytes": 0,
        "total_promoted_mb": 0.0,
        "top_pauses": [],
        "skew_count": 0,
        "skew_max_if": 0.0,
        "mem_summary": None,
        "warn_count": 0,
        "warns": [],
        "exit_code": None,
        "status": "OK",
    }

    with stdout_path.open("wb") as out_f, stderr_path.open("wb") as err_f:
        try:
            proc = subprocess.Popen(
                [srv_bin, str(port), str(cache_sz)],
                stdout=out_f,
                stderr=err_f,
                env=env,
            )
        except Exception as e:
            metrics["errors"] = 1
            metrics["warn_count"] = 1
            metrics["warns"] = [f"SPAWN_ERR({e})"]
            metrics["status"] = f"SPAWN_ERR({e})"
            return metrics

        try:
            # Dual readiness check: stdout READY banner OR loopback TCP connect
            # (immune to libc full-buffering when stdout is redirected to a file).
            ready = False
            deadline = time.monotonic() + 120.0
            while time.monotonic() < deadline:
                if proc.poll() is not None:
                    break
                if stdout_path.exists():
                    try:
                        if b"READY" in stdout_path.read_bytes():
                            ready = True
                            break
                    except OSError:
                        pass
                if tcp_port_open("127.0.0.1", port, timeout_s=0.05):
                    ready = True
                    break
                time.sleep(0.05)

            if not ready:
                rc = proc.poll()
                metrics["status"] = f"START_FAIL(rc={rc})" if rc is not None else "START_TIMEOUT(120s)"
                metrics["errors"] += 1
                if proc.poll() is None:
                    proc.kill()
                    try:
                        proc.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        pass
            else:
                phases = [("json", "/json", min(32, max(concurrencies)), json_dur, 1)]
                for c in concurrencies:
                    phases.append((f"svc{c}", "/service", c, dur, 1))
                all_rss = []
                for key, path, conns, d, warm in phases:
                    if proc.poll() is not None:
                        metrics["status"] = f"CRASH_MID_LOAD({key},rc={proc.returncode})"
                        metrics["errors"] += 1
                        break
                    pr = _run_load_phase(tool_name, tool_bin, port, path, conns, d, warm, wrk_threads, proc)
                    all_rss.extend(pr["rss_samples"])
                    if pr.get("server_died"):
                        metrics["status"] = f"CRASH_MID_LOAD({key},rc={proc.poll()})"
                        metrics["errors"] += 1
                        break
                    if pr["timed_out"]:
                        metrics["status"] = f"LOAD_TIMEOUT({key})"
                        metrics["errors"] += 1
                        break
                    if pr["rc"] != 0:
                        metrics["status"] = f"LOAD_FAIL({key},rc={pr['rc']})"
                        metrics["errors"] += 1
                        break
                    metrics["errors"] += pr["errors"]
                    if not pr.get("parse_ok", False):
                        metrics["status"] = f"LOAD_ZERO_OR_UNPARSEABLE({key})"
                        metrics["errors"] += 1
                        break
                    if key == "json":
                        metrics["json_rps"] = pr["rps"]
                        if proc.poll() is None:
                            r_after = sample_rss_mb(proc.pid)
                            if r_after > 0.0:
                                metrics["rss_after_json_mb"] = round(r_after, 2)
                                all_rss.append(r_after)
                    else:
                        metrics["concurrencies"][str(conns)] = {
                            "rps": pr["rps"],
                            "p99_ms": round(pr["p99_ms"], 3),
                            "errors": pr["errors"],
                        }
                        if conns == 32:
                            metrics["svc32_rps"] = pr["rps"]
                        elif conns == 64:
                            metrics["svc64_rps"] = pr["rps"]
                            metrics["svc64_p99"] = round(pr["p99_ms"], 3)
                # Preserve backward-compatible `svc64_rps`/`svc64_p99` fallback when
                # custom `--concurrencies` omits 64 (use highest concurrency tested).
                if 64 not in concurrencies and concurrencies:
                    hi = str(max(concurrencies))
                    if hi in metrics["concurrencies"]:
                        metrics["svc64_rps"] = metrics["concurrencies"][hi]["rps"]
                        metrics["svc64_p99"] = metrics["concurrencies"][hi]["p99_ms"]

                if proc.poll() is None:
                    end_rss = sample_rss_mb(proc.pid)
                    if end_rss > 0.0:
                        all_rss.append(end_rss)
                    metrics["rss_mb"] = round(end_rss, 2)
                    if metrics["rss_after_json_mb"] > 0.0 and end_rss > 0.0:
                        metrics["rss_steady_drift_mb"] = round(end_rss - metrics["rss_after_json_mb"], 2)
                    try:
                        with urllib.request.urlopen(
                            f"http://127.0.0.1:{port}/shutdown", timeout=10
                        ) as resp:
                            resp.read()
                    except Exception as e:
                        metrics["errors"] += 1
                        if metrics["status"] == "OK":
                            metrics["status"] = f"SHUTDOWN_ERR({e})"
                if all_rss:
                    metrics["rss_peak_mb"] = round(max(all_rss), 2)
        except BaseException:
            if proc.poll() is None:
                try:
                    proc.kill()
                    proc.wait(timeout=5)
                except Exception:
                    pass
            raise
        finally:
            if proc.poll() is None:
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    if metrics["status"] == "OK":
                        metrics["status"] = "SHUTDOWN_TIMEOUT(20s)"
                    metrics["errors"] += 1
                    proc.kill()
                    proc.wait(timeout=5)
            metrics["exit_code"] = proc.returncode
            if proc.returncode not in (0, None) and metrics["status"] == "OK":
                metrics["status"] = f"EXIT_FAIL(rc={proc.returncode})"
                metrics["errors"] += 1

    err = stderr_path.read_text(errors="replace") if stderr_path.exists() else ""
    try:
        gc = parse_gc_stats_csv(csv_path, gc_kind)
    except OSError:
        gc = parse_gc_stats_csv(Path("/nonexistent"), gc_kind)
    metrics["stats_exists"] = bool(gc.get("exists", False))
    metrics["stw_cnt"] = gc["stw_events"]
    metrics["stw_p99"] = gc["p99_stw_ms"]
    metrics["stw_max"] = gc["max_stw_ms"]
    metrics["work_max"] = gc["max_work_ms"]
    metrics["ttsp_max"] = gc["max_ttsp_ms"]
    metrics["full_cnt"] = gc["full_stw_count"]
    metrics["young_cnt"] = gc["young_cnt"]
    metrics["young_max"] = gc["young_max_ms"]
    metrics["mark_cnt"] = gc["mark_cnt"]
    metrics["mark_max"] = gc["mark_max_ms"]
    metrics["grp_cnt"] = gc["grp_cnt"]
    metrics["grp_max"] = gc["grp_max_ms"]
    metrics["satb_fallbacks"] = gc.get("satb_fallbacks", 0)
    metrics["yc_count"] = gc.get("yc_count", 0)
    metrics["total_promoted_bytes"] = gc.get("total_promoted_bytes", 0)
    metrics["total_promoted_mb"] = gc.get("total_promoted_mb", 0.0)
    metrics["top_pauses"] = gc["top_pauses"]
    skew = parse_helix_skew_warnings(err)
    metrics["skew_count"] = skew["total"]
    metrics["skew_max_if"] = skew["max_if"]
    if gc_kind == "helix":
        metrics["mem_summary"] = parse_helix_memory_summary(err)
    warns = [
        l for l in err.splitlines()
        if "Warning" in l or "Error" in l or "abort" in l.lower()
    ]
    metrics["warn_count"] = len(warns)
    metrics["warns"] = warns[:10]
    return metrics


def _apply_tier_status(m, gc_kind, max_stw_ms):
    if m["status"] == "OK":
        bad_parts = []
        if m["errors"] > 0:
            bad_parts.append(f"ERR({m['errors']})")
        if m.get("svc64_rps", 0) <= 0:
            bad_parts.append("ZERO_RPS")
        if gc_kind == "helix" and m["full_cnt"] > 0:
            bad_parts.append(f"FULL({m['full_cnt']})")
        if gc_kind == "helix" and m.get("skew_count", 0) > 0:
            bad_parts.append(f"SKEW({m['skew_count']})")
        if gc_kind == "helix" and m["stw_max"] > max_stw_ms:
            bad_parts.append(f"STW>{max_stw_ms:g}ms")
        if bad_parts:
            m["status"] = ",".join(bad_parts)
    return m


def _skip_row(gc_kind, heap_sz, cache_sz, tool_name="http_load_bench"):
    return {
        "gc": gc_kind,
        "tier": heap_sz,
        "sessions": cache_sz,
        "load_tool": tool_name,
        "json_rps": 0,
        "svc32_rps": 0,
        "svc64_rps": 0,
        "svc64_p99": 0.0,
        "concurrencies": {},
        "errors": 0,
        "rss_mb": 0.0,
        "rss_after_json_mb": 0.0,
        "rss_peak_mb": 0.0,
        "rss_steady_drift_mb": 0.0,
        "stats_exists": False,
        "stw_cnt": 0,
        "stw_p99": 0.0,
        "stw_max": 0.0,
        "work_max": 0.0,
        "ttsp_max": 0.0,
        "full_cnt": 0,
        "young_cnt": 0,
        "young_max": 0.0,
        "mark_cnt": 0,
        "mark_max": 0.0,
        "grp_cnt": 0,
        "grp_max": 0.0,
        "satb_fallbacks": 0,
        "yc_count": 0,
        "total_promoted_bytes": 0,
        "total_promoted_mb": 0.0,
        "top_pauses": [],
        "skew_count": 0,
        "skew_max_if": 0.0,
        "mem_summary": None,
        "warn_count": 0,
        "warns": [],
        "exit_code": None,
        "skipped_ram": True,
        "status": "SKIP_RAM",
    }


def _aggregate_abba_rows(rows, gc_kind, max_stw_ms):
    """Aggregate paired ABBA runs for one `(gc_kind, tier)` into a canonical tier row."""
    first = dict(rows[0])
    first["json_rps"] = int(round(statistics.median([r["json_rps"] for r in rows])))
    first["svc32_rps"] = int(round(statistics.median([r["svc32_rps"] for r in rows])))
    first["svc64_rps"] = int(round(statistics.median([r["svc64_rps"] for r in rows])))
    first["svc64_p99"] = round(statistics.median([r["svc64_p99"] for r in rows]), 3)
    all_ckeys = sorted({ck for r in rows for ck in r.get("concurrencies", {}).keys()}, key=int)
    agg_conns = {}
    for ck in all_ckeys:
        c_rows = [r["concurrencies"][ck] for r in rows if ck in r.get("concurrencies", {})]
        if c_rows:
            agg_conns[ck] = {
                "rps": int(round(statistics.median([c["rps"] for c in c_rows]))),
                "p99_ms": round(statistics.median([c["p99_ms"] for c in c_rows]), 3),
                "errors": sum(c["errors"] for c in c_rows),
            }
    first["concurrencies"] = agg_conns
    first["errors"] = sum(r["errors"] for r in rows)
    first["rss_mb"] = round(statistics.median([r["rss_mb"] for r in rows]), 2)
    first["rss_after_json_mb"] = round(statistics.median([r["rss_after_json_mb"] for r in rows]), 2)
    first["rss_peak_mb"] = round(max(r["rss_peak_mb"] for r in rows), 2)
    first["rss_steady_drift_mb"] = round(statistics.median([r["rss_steady_drift_mb"] for r in rows]), 2)
    first["stats_exists"] = all(r.get("stats_exists", False) for r in rows)
    first["stw_cnt"] = sum(r["stw_cnt"] for r in rows)
    first["stw_p99"] = round(statistics.median([r["stw_p99"] for r in rows]), 3)
    first["stw_max"] = round(max(r["stw_max"] for r in rows), 3)
    first["work_max"] = round(max(r["work_max"] for r in rows), 3)
    first["ttsp_max"] = round(max(r["ttsp_max"] for r in rows), 3)
    first["full_cnt"] = sum(r["full_cnt"] for r in rows)
    first["young_cnt"] = sum(r.get("young_cnt", 0) for r in rows)
    first["young_max"] = round(max(r.get("young_max", 0.0) for r in rows), 3)
    first["mark_cnt"] = sum(r.get("mark_cnt", 0) for r in rows)
    first["mark_max"] = round(max(r.get("mark_max", 0.0) for r in rows), 3)
    first["grp_cnt"] = sum(r.get("grp_cnt", 0) for r in rows)
    first["grp_max"] = round(max(r.get("grp_max", 0.0) for r in rows), 3)
    first["satb_fallbacks"] = sum(r.get("satb_fallbacks", 0) for r in rows)
    first["yc_count"] = sum(r.get("yc_count", 0) for r in rows)
    first["total_promoted_bytes"] = sum(
        r.get("total_promoted_bytes", 0) for r in rows
    )
    first["total_promoted_mb"] = round(
        first["total_promoted_bytes"] / (1024.0 * 1024.0), 3
    )
    all_pauses = [p for r in rows for p in (r.get("top_pauses") or [])]
    all_pauses.sort(key=lambda p: float(p.get("total_ms", 0.0)), reverse=True)
    first["top_pauses"] = all_pauses[:5]
    non_zero_rcs = [r.get("exit_code") for r in rows if r.get("exit_code") not in (0, None)]
    first["exit_code"] = non_zero_rcs[0] if non_zero_rcs else rows[-1].get("exit_code")
    valid_mems = [r.get("mem_summary") for r in rows if r.get("mem_summary") is not None]
    first["mem_summary"] = valid_mems[-1] if valid_mems else None
    first["skew_count"] = sum(r["skew_count"] for r in rows)
    first["skew_max_if"] = round(max(r["skew_max_if"] for r in rows), 3)
    first["warn_count"] = sum(r["warn_count"] for r in rows)
    first["warns"] = [w for r in rows for w in r["warns"]][:10]
    bad_statuses = [r["status"] for r in rows if r["status"] != "OK"]
    first["status"] = bad_statuses[0] if bad_statuses else "OK"
    first["abba_rounds"] = len(rows)
    return _apply_tier_status(first, gc_kind, max_stw_ms)


def run_suite(
    gc_kind,
    srv_bin,
    tool_name,
    tool_bin,
    work_dir,
    tiers,
    max_stw_ms,
    ram_limit_bytes,
    allow_oversubscribe,
    base_env,
    concurrencies,
    json_dur,
    wrk_threads,
    periodic_gc_sec=0.0,
):
    print(f"\n=== {gc_kind.upper()} Full Doubling-Ladder Sweep ({tiers[0][0]} -> {tiers[-1][0]}, tool={tool_name}, conns={concurrencies}) ===")
    print(f"Binary: {srv_bin}")
    print(
        f"{'Tier':<5} | {'/json32':>8} | {'/svc32':>8} | {'/svc64':>8} | {'p99ms':>6} | "
        f"{'STW#':>5} | {'STWp99':>7} | {'STWmax':>7} | {'WrkMax':>7} | {'TTSPmx':>7} | {'Full':>4} | {'Warn':>4} | {'RSS(MB)':>7} | {'Drift':>6} | Status"
    )
    print("-" * 135)
    sys.stdout.flush()

    results = []
    for heap_sz, cache_sz, dur, old_trig in tiers:
        if not allow_oversubscribe and parse_size_bytes(heap_sz) > ram_limit_bytes:
            m = _skip_row(gc_kind, heap_sz, cache_sz, tool_name)
            results.append(m)
            print(
                f"{heap_sz:<5} | {'SKIP':>8} | {'SKIP':>8} | {'SKIP':>8} | {'---':>6} | "
                f"{'0':>5} | {'---':>7} | {'---':>7} | {'---':>7} | {'---':>7} | {'0':>4} | {'0':>4} | {'---':>7} | {'---':>6} | SKIP_RAM"
            )
            continue

        m = run_tier(
            gc_kind,
            srv_bin,
            tool_name,
            tool_bin,
            work_dir,
            heap_sz,
            cache_sz,
            dur,
            old_trig,
            base_env=base_env,
            concurrencies=concurrencies,
            json_dur=json_dur,
            wrk_threads=wrk_threads,
            periodic_gc_sec=periodic_gc_sec,
        )
        _apply_tier_status(m, gc_kind, max_stw_ms)
        results.append(m)
        has_stats = m.get("stats_exists", True)
        p99_s = f"{m['stw_p99']:7.3f}" if has_stats else "    N/A"
        max_s = f"{m['stw_max']:7.3f}" if has_stats else "    N/A"
        wrk_s = f"{m['work_max']:7.3f}" if has_stats else "    N/A"
        ttsp_s = f"{m['ttsp_max']:7.3f}" if has_stats else "    N/A"
        print(
            f"{m['tier']:<5} | {m['json_rps']:8d} | {m['svc32_rps']:8d} | {m['svc64_rps']:8d} | "
            f"{m['svc64_p99']:6.2f} | {m['stw_cnt']:5d} | {p99_s} | {max_s} | "
            f"{wrk_s} | {ttsp_s} | {m['full_cnt']:4d} | {m['warn_count']:4d} | "
            f"{m['rss_mb']:7.1f} | {m['rss_steady_drift_mb']:+6.1f} | {m['status']}"
        )
        if not has_stats:
            print(
                f"    ! [{m['tier']} {gc_kind}] GC_STATS_FILE missing (binary compiled with statsEnabled=false; "
                f"relink with GarbageCollectorConfig.withStatsEnabled(true) for STW metrics)"
            )
        extra_conns = [c for c in concurrencies if c not in (32, 64) and str(c) in m["concurrencies"]]
        if extra_conns:
            extra_s = ", ".join(
                f"c={c}:{m['concurrencies'][str(c)]['rps']}rps(p99={m['concurrencies'][str(c)]['p99_ms']:.2f}ms)"
                for c in extra_conns
            )
            print(f"    + [{m['tier']}] {extra_s}")
        for w in m["warns"][:5]:
            print(f"    ! [{m['tier']}] {w}")
        sys.stdout.flush()

    print("-" * 135)
    executed = [r for r in results if not r.get("skipped_ram")]
    bad = [
        r for r in executed
        if r["status"] != "OK" or r["errors"] > 0 or (gc_kind == "helix" and r["full_cnt"] > 0)
    ]
    warn_total = sum(r["warn_count"] for r in executed)
    print(f"Summary ({gc_kind}): {len(executed) - len(bad)}/{len(executed)} clean (0 Full STW, 0 load errors, STW <= {max_stw_ms:g}ms), total warnings={warn_total}")
    return results


def run_abba_both(
    helix_bin,
    commix_bin,
    tool_name,
    tool_bin,
    work_dir,
    tiers,
    pairs,
    max_stw_ms,
    ram_limit_bytes,
    allow_oversubscribe,
    base_env,
    concurrencies,
    json_dur,
    wrk_threads,
    periodic_gc_sec=0.0,
):
    """Run Helix vs Commix in counterbalanced ABBA paired blocks per tier."""
    schedule = build_abba_schedule("helix", "commix", pairs)
    print(f"\n=== HELIX vs COMMIX Counterbalanced ABBA Sweep (pairs={pairs}, order={[lbl for _, lbl in schedule]}) ===")
    res = {"helix": [], "commix": []}
    abba_summary = {}
    for heap_sz, cache_sz, dur, old_trig in tiers:
        if not allow_oversubscribe and parse_size_bytes(heap_sz) > ram_limit_bytes:
            print(f"  [ABBA {heap_sz:<4}] SKIP_RAM (exceeds 85% effective RAM)", flush=True)
            res["helix"].append(_skip_row("helix", heap_sz, cache_sz, tool_name))
            res["commix"].append(_skip_row("commix", heap_sz, cache_sz, tool_name))
            continue
        h_runs = []
        c_runs = []
        h_pair_rps = [None] * pairs
        c_pair_rps = [None] * pairs
        for slot_idx, (pair_idx, gc_k) in enumerate(schedule):
            srv_bin = helix_bin if gc_k == "helix" else commix_bin
            m = run_tier(
                gc_k,
                srv_bin,
                tool_name,
                tool_bin,
                work_dir,
                heap_sz,
                cache_sz,
                dur,
                old_trig,
                base_env=base_env,
                concurrencies=concurrencies,
                json_dur=json_dur,
                wrk_threads=wrk_threads,
                run_suffix=f"_p{pair_idx}_s{slot_idx}",
                periodic_gc_sec=periodic_gc_sec,
            )
            _apply_tier_status(m, gc_k, max_stw_ms)
            has_stats = m.get("stats_exists", True)
            stw_s = f"{m['stw_max']:6.3f}ms" if has_stats else "     N/A"
            wrk_s = f"{m['work_max']:6.3f}ms" if has_stats else "     N/A"
            print(
                f"  [ABBA {heap_sz:<4} p{pair_idx} s{slot_idx} {gc_k:<6}] "
                f"svc64={m['svc64_rps']:7d} p99={m['svc64_p99']:5.2f}ms "
                f"STWmax={stw_s} WrkMax={wrk_s} "
                f"RSS={m['rss_mb']:6.1f}MB ({m['rss_steady_drift_mb']:+.1f}) {m['status']}",
                flush=True,
            )
            if not has_stats and slot_idx <= 1:
                print(
                    f"    ! [ABBA {heap_sz} {gc_k}] GC_STATS_FILE missing "
                    f"(binary compiled with statsEnabled=false; relink with "
                    f"GarbageCollectorConfig.withStatsEnabled(true))",
                    flush=True,
                )
            for w in m.get("warns", [])[:3]:
                print(f"    ! [ABBA {heap_sz} p{pair_idx} s{slot_idx} {gc_k}] {w}", flush=True)
            if gc_k == "helix":
                h_runs.append(m)
                if m["status"] == "OK" and m["errors"] == 0 and m["svc64_rps"] > 0:
                    h_pair_rps[pair_idx] = float(m["svc64_rps"])
            else:
                c_runs.append(m)
                if m["status"] == "OK" and m["errors"] == 0 and m["svc64_rps"] > 0:
                    c_pair_rps[pair_idx] = float(m["svc64_rps"])
        res["helix"].append(_aggregate_abba_rows(h_runs, "helix", max_stw_ms))
        res["commix"].append(_aggregate_abba_rows(c_runs, "commix", max_stw_ms))
        ab = summarize_abba_pairs(h_pair_rps, c_pair_rps)
        abba_summary[heap_sz] = ab
        print(
            f"  [ABBA {heap_sz:<4} SUMMARY] pairs={ab['pairs']} "
            f"geomean(H/C)={ab['geomean_a_over_b']:.4f}x "
            f"tetrad_geomean={ab['tetrad_geomean_a_over_b']:.4f}x",
            flush=True,
        )
    return res, abba_summary


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Repeatable http4s 16M..12G doubling-ladder & keep-alive sweep for Helix vs Commix"
    )
    ap.add_argument("--gc", choices=["helix", "commix", "both"], default="helix")
    ap.add_argument("--helix-bin", default=None)
    ap.add_argument("--commix-bin", default=None)
    ap.add_argument("--load-bin", default=None)
    ap.add_argument(
        "--load-tool",
        choices=["auto", "http_load_bench", "wrk"],
        default="auto",
        help="HTTP/1.1 keep-alive load generator (auto prefers http_load_bench, falls back to wrk)",
    )
    ap.add_argument("--wrk-threads", type=int, default=4, help="Worker threads when --load-tool wrk is used")
    ap.add_argument("--concurrencies", default="32,64", help="Comma-separated /service keep-alive concurrency levels, e.g. 32,64,128,256")
    ap.add_argument("--json-duration", type=int, default=5, help="Duration seconds for initial /json warmup/probe phase")
    ap.add_argument("--work-dir", default=str(DEFAULT_WORK_DIR))
    ap.add_argument("--tiers", default="", help="Comma-separated subset, e.g. 16M,32M,128M,4G,12G")
    ap.add_argument("--duration", type=int, default=0, help="Override per-phase service duration seconds (0 = tier default 60s)")
    ap.add_argument(
        "--old-trigger-ratio",
        type=float,
        default=0.0,
        help="Optional override for GC_HELIX_OLD_TRIGGER_RATIO in [0.05, 1.0) (e.g. 0.35 to verify Old GC reclamation on low-promotion wrk soaks without changing production 0.65 default)",
    )
    ap.add_argument(
        "--periodic-gc-sec",
        type=float,
        default=0.0,
        help="Optional GC_HELIX_PERIODIC_GC_SEC idle collection interval in seconds (0 = disabled)",
    )
    ap.add_argument("--max-stw-ms", type=float, default=1.0)
    ap.add_argument("--allow-oversubscribe", action="store_true", help="Allow tiers exceeding 85%% of effective RAM")
    ap.add_argument("--fail-on-anomaly", action="store_true")
    ap.add_argument("--abba", action="store_true", help="Use counterbalanced ABBA interleaving when --gc both")
    ap.add_argument("--pairs", type=int, default=2, help="Number of ABBA pairs per tier when --abba is set (default: 2 = 4-slot tetrad)")
    ap.add_argument(
        "--require-quiet-host",
        action="store_true",
        help=f"Abort with exit {BENCH_EXIT_INCONCLUSIVE} (INCONCLUSIVE) on noisy host",
    )
    ap.add_argument("--max-quiet-load-ratio", type=float, default=0.35)
    ap.add_argument("--preserve-helix-env", action="store_true", help="Keep ambient GC_HELIX_* env vars")
    ap.add_argument("--strict-freshness", action="store_true", help="Fail fast (rc=2) if helix binary is older than gc/helix sources")
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    args = ap.parse_args()

    if args.duration < 0 or args.json_duration < 1 or args.wrk_threads < 1 or args.pairs < 1:
        print("ERROR: require --duration >= 0, --json-duration >= 1, --wrk-threads >= 1, --pairs >= 1", file=sys.stderr)
        return 2
    if args.old_trigger_ratio != 0.0 and not (0.05 <= args.old_trigger_ratio < 1.0):
        print("ERROR: --old-trigger-ratio must be 0 (default) or within [0.05, 1.0)", file=sys.stderr)
        return 2
    if args.periodic_gc_sec < 0.0:
        print("ERROR: --periodic-gc-sec must be >= 0", file=sys.stderr)
        return 2
    try:
        concurrencies = tuple(int(c.strip()) for c in args.concurrencies.split(",") if c.strip())
    except ValueError:
        print(f"ERROR: invalid --concurrencies={args.concurrencies!r}", file=sys.stderr)
        return 2
    if not concurrencies or any(c < 1 for c in concurrencies) or len(set(concurrencies)) != len(concurrencies):
        print(f"ERROR: --concurrencies must be unique positive integers (got {args.concurrencies!r})", file=sys.stderr)
        return 2

    tiers = TIERS
    if args.tiers:
        want = {t.strip() for t in args.tiers.split(",") if t.strip()}
        tiers = [t for t in TIERS if t[0] in want]
        if not tiers:
            print(f"ERROR: no tiers matched '{args.tiers}'", file=sys.stderr)
            return 2
    if args.duration > 0:
        tiers = [(h, s, args.duration, r) for (h, s, _, r) in tiers]
    if args.old_trigger_ratio > 0.0:
        ot_str = f"{args.old_trigger_ratio:.2f}".rstrip("0").rstrip(".")
        tiers = [(h, s, d, ot_str) for (h, s, d, _) in tiers]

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
    elif args.require_quiet_host:
        inst_s = (
            f", instant_cpu={quiet_details['instant_cpu_ratio']:.3f}"
            if "instant_cpu_ratio" in quiet_details
            else ""
        )
        print(
            f"[quiet-host] OK (loadavg_1m={quiet_details.get('loadavg_1m', 0.0):.2f}, "
            f"load_ratio={quiet_details.get('load_ratio', 0.0):.3f}{inst_s})",
            flush=True,
        )

    helix_bin = _resolve_bin(
        args.helix_bin,
        "HELIX_SRV",
        [
            BENCH_DIR / "httpHelix" / "target" / "scala-3.3.9" / "httphelix",
            BENCH_DIR / "httpHelix_wave2a",
            BENCH_DIR / "httpHelix_bin",
        ],
    )
    commix_bin = _resolve_bin(
        args.commix_bin,
        "COMMIX_SRV",
        [
            BENCH_DIR / "httpCommix" / "target" / "scala-3.3.9" / "httpcommix",
            BENCH_DIR / "httpCommix_wave1",
            BENCH_DIR / "httpCommix_bin",
        ],
    )
    tool_name, tool_bin = _resolve_load_tool(args.load_tool, args.load_bin)

    if not tool_bin:
        print(
            f"ERROR: missing executable HTTP load generator for --load-tool={args.load_tool} "
            f"(checked {DEFAULT_LOAD_BIN} and PATH `wrk`)",
            file=sys.stderr,
        )
        return 2
    if args.gc in ("helix", "both") and not (os.path.exists(helix_bin) and os.access(helix_bin, os.X_OK)):
        print(f"ERROR: missing executable helix server: {helix_bin}", file=sys.stderr)
        return 2
    if args.gc in ("commix", "both") and not (os.path.exists(commix_bin) and os.access(commix_bin, os.X_OK)):
        print(f"ERROR: missing executable commix server: {commix_bin}", file=sys.stderr)
        return 2

    if args.gc in ("helix", "both"):
        _, stale_bins = find_stale_helix_binaries(REPO_ROOT, [("httpHelix", Path(helix_bin))])
        if stale_bins:
            if args.strict_freshness:
                print(
                    f"ERROR: stale Helix binary detected ({', '.join(stale_bins)}); relink before benchmarking.",
                    file=sys.stderr,
                )
                return 2
            print(f"WARNING: stale Helix binary detected ({', '.join(stale_bins)}).", file=sys.stderr)

    # Elevate soft RLIMIT_NOFILE so high-concurrency runs (`c=128/256`) never hit macOS EMFILE.
    want_fds = max(4096, max(concurrencies) * 4 + 256)
    old_fd, new_fd, _ = ensure_fd_limit(want_fds)
    if old_fd > 0 and new_fd > old_fd:
        print(f"[fd-limit] raised RLIMIT_NOFILE soft limit {old_fd} -> {new_fd}")

    if args.preserve_helix_env:
        clean_base_env = os.environ.copy()
        scrubbed_env = []
    else:
        clean_base_env, scrubbed_env = sanitize_helix_bench_env(os.environ)
        if scrubbed_env:
            print(
                f"[env-hygiene] scrubbed ambient GC_HELIX_* vars ({', '.join(scrubbed_env)}); "
                "pass --preserve-helix-env to retain."
            )

    os.makedirs(args.work_dir, exist_ok=True)
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)

    ram_bytes = detect_effective_ram_bytes()
    ram_limit_bytes = int(ram_bytes * 0.85)

    res = {}
    abba_summary = None
    if args.gc == "both" and args.abba:
        res, abba_summary = run_abba_both(
            helix_bin,
            commix_bin,
            tool_name,
            tool_bin,
            args.work_dir,
            tiers,
            args.pairs,
            args.max_stw_ms,
            ram_limit_bytes,
            args.allow_oversubscribe,
            clean_base_env,
            concurrencies,
            args.json_duration,
            args.wrk_threads,
            periodic_gc_sec=args.periodic_gc_sec,
        )
    else:
        if args.gc in ("helix", "both"):
            res["helix"] = run_suite(
                "helix",
                helix_bin,
                tool_name,
                tool_bin,
                args.work_dir,
                tiers,
                args.max_stw_ms,
                ram_limit_bytes,
                args.allow_oversubscribe,
                clean_base_env,
                concurrencies,
                args.json_duration,
                args.wrk_threads,
                periodic_gc_sec=args.periodic_gc_sec,
            )
        if args.gc in ("commix", "both"):
            res["commix"] = run_suite(
                "commix",
                commix_bin,
                tool_name,
                tool_bin,
                args.work_dir,
                tiers,
                args.max_stw_ms,
                ram_limit_bytes,
                args.allow_oversubscribe,
                clean_base_env,
                concurrencies,
                args.json_duration,
                args.wrk_threads,
                periodic_gc_sec=args.periodic_gc_sec,
            )

    if "helix" in res and "commix" in res:
        print("\n=== HEAD-TO-HEAD SUMMARY (Helix vs Commix) ===")
        print(
            f"{'Tier':<5} | {'json H/C':>9} | {'svc32 H/C':>9} | {'svc64 H/C':>9} | "
            f"{'p99 H vs C':>16} | {'STWmax H vs C':>20} | {'RSS H vs C':>17}"
        )
        print("-" * 102)
        for h, c in zip(res["helix"], res["commix"]):
            if h.get("skipped_ram") or c.get("skipped_ram"):
                continue
            jr = h["json_rps"] / c["json_rps"] if c["json_rps"] else 0.0
            s32 = h["svc32_rps"] / c["svc32_rps"] if c["svc32_rps"] else 0.0
            s64 = h["svc64_rps"] / c["svc64_rps"] if c["svc64_rps"] else 0.0
            h_stw = f"{h['stw_max']:7.3f}" if h.get("stats_exists", True) else "    N/A"
            c_stw = f"{c['stw_max']:7.3f}ms" if c.get("stats_exists", True) else "      N/A"
            print(
                f"{h['tier']:<5} | {jr:8.2f}x | {s32:8.2f}x | {s64:8.2f}x | "
                f"{h['svc64_p99']:6.2f} vs {c['svc64_p99']:6.2f} | "
                f"{h_stw} vs {c_stw} | "
                f"{h['rss_mb']:6.0f} vs {c['rss_mb']:6.0f}MB"
            )

    report = {
        "helix_bin": helix_bin if "helix" in res else None,
        "commix_bin": commix_bin if "commix" in res else None,
        "load_tool": tool_name,
        "concurrencies": list(concurrencies),
        "effective_ram_gb": round(ram_bytes / (1024 ** 3), 2),
        "host_cpu_budget": cpu_budget,
        "quiet_host": {"is_quiet": is_quiet, **quiet_details},
        "scrubbed_helix_env": scrubbed_env,
        "schedule": "ABBA" if abba_summary is not None else "sequential",
        "abba_svc64_summary": abba_summary,
        "max_stw_ms_threshold": args.max_stw_ms,
        "results": res,
    }
    with open(args.out, "w") as wf:
        json.dump(report, wf, indent=2)
    print(f"\nSaved http4s doubling report to {args.out}")

    if args.fail_on_anomaly:
        for gc_k, rows in res.items():
            executed = [r for r in rows if not r.get("skipped_ram")]
            if not executed:
                return 1
            if gc_k == "helix" and any(
                r["status"] != "OK"
                or r["errors"] > 0
                or r["full_cnt"] > 0
                or r.get("skew_count", 0) > 0
                or r.get("svc64_rps", 0) <= 0
                for r in executed
            ):
                return 1
            if gc_k == "commix" and any(
                r["status"] != "OK" or r["errors"] > 0 or r.get("svc64_rps", 0) <= 0
                for r in executed
            ):
                return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
