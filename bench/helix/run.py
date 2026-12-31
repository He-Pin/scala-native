#!/usr/bin/env python3
"""
Unified Repeatable Helix GC Benchmark, Doubling-Ladder, Stress & Fuzz Suite.

See `bench/helix/BENCHMARK.md` for full documentation and examples.

Orchestrates the specialized Helix GC validation harnesses under
`bench/helix/suites/` with process-group isolation (zero orphaned multi-GB
servers on Ctrl-C or timeout), ambient `GC_HELIX_*` environment scrubbing,
dual-metric host/cgroup CPU disclosure, optional `--require-quiet-host`
(`exit 3` `INCONCLUSIVE` on noisy hosts), per-step wall-clock watchdogs, and
strict red-line / baseline regression gates:
  1. sjsonnet   (`suites/sjsonnet.py`): 12-case ABBA suite + 16M..12G ABBA ladder
  2. http4s     (`suites/http4s_doubling.py`): 16M..12G doubling sweep
  3. stress     (`suites/stress.py`): HTTP/2 gRPC + scalafmt --test
  4. fuzz       (`suites/fuzz.py`): deterministic randomized GC param fuzzing
  5. actor_vt   (`suites/actor_vt.py`): Pekko-style 1M..12M actors + delimcc VTs
  6. medium_buf (`suites/medium_buf.py`): bimodal `(0.5R, 2.0R]` medium-buffer pool
  7. game_loop  (`suites/game_loop.py`): Playdate 50 FPS + 60/120 FPS game loop
  8. ceiling    (`suites/destructive_ceiling.py`): uncapped 1x..Nx + 10% destructive ceiling seeker

All artifacts (JSON reports + raw logs + summary.json) are stored under
`target/Release/helix_bench_results/<tag>/` (never in system temp directories).
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import threading
import time


BENCH_ROOT = Path(__file__).resolve().parent
if str(BENCH_ROOT) not in sys.path:
    sys.path.insert(0, str(BENCH_ROOT))

from lib.common import (
    BENCH_EXIT_INCONCLUSIVE,
    check_quiet_host,
    newest_helix_source_mtime,
    probe_host_cpu_budget,
    sanitize_helix_bench_env,
)

SUITES_DIR = BENCH_ROOT / "suites"
REPO_ROOT = BENCH_ROOT.parent.parent
RESULTS_ROOT = REPO_ROOT / "target" / "Release" / "helix_bench_results"
TMP_DIR = REPO_ROOT / "target" / "Debug"
VALID_SUITES = ("sjsonnet", "http4s", "grpc", "scalafmt", "fuzz", "actor_vt", "medium_buf", "game_loop", "ceiling")


def git_short_rev() -> str:
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "--short", "HEAD"], cwd=str(REPO_ROOT), text=True
        ).strip()
    except Exception:
        return "unknown"


def _terminate_process_group(proc: subprocess.Popen) -> None:
    """Escalate SIGINT -> SIGTERM -> SIGKILL across the step's process group."""
    if proc.poll() is not None:
        return
    if hasattr(os, "killpg"):
        try:
            pgid = os.getpgid(proc.pid)
        except OSError:
            pgid = None
        if pgid is not None:
            for sig, wait_s in ((signal.SIGINT, 3.0), (signal.SIGTERM, 3.0), (signal.SIGKILL, 3.0)):
                if proc.poll() is not None:
                    return
                try:
                    os.killpg(pgid, sig)
                except OSError:
                    pass
                try:
                    proc.wait(timeout=wait_s)
                    return
                except subprocess.TimeoutExpired:
                    continue
    for action, wait_s in ((proc.terminate, 3.0), (proc.kill, 3.0)):
        if proc.poll() is not None:
            return
        try:
            action()
            proc.wait(timeout=wait_s)
            return
        except Exception:
            continue


def run_step(
    name: str,
    cmd: list,
    log_path: Path,
    env: dict,
    timeout_sec: float,
    compact: bool = False,
) -> int:
    t0 = time.monotonic()
    if compact:
        print(f"[{name}] running ... (log: {log_path})")
    else:
        print(f"\n==================== [{name}] ====================")
        print("CMD:", " ".join(cmd))
    sys.stdout.flush()
    log_path.parent.mkdir(parents=True, exist_ok=True)
    timed_out = False
    with open(log_path, "w") as lf:
        popen_kwargs = dict(
            cwd=str(REPO_ROOT),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
        if os.name != "nt":
            popen_kwargs["start_new_session"] = True
        proc = subprocess.Popen(cmd, **popen_kwargs)

        def _pump():
            assert proc.stdout is not None
            try:
                for ln in proc.stdout:
                    if not compact:
                        sys.stdout.write(ln)
                        sys.stdout.flush()
                    lf.write(ln)
                    lf.flush()
            finally:
                try:
                    proc.stdout.close()
                except Exception:
                    pass

        reader = threading.Thread(target=_pump, daemon=True)
        reader.start()
        try:
            rc = proc.wait(timeout=timeout_sec)
        except subprocess.TimeoutExpired:
            timed_out = True
            msg = f"\n[ERROR] Step '{name}' timed out after {int(timeout_sec)}s; terminating process group\n"
            sys.stderr.write(msg)
            lf.write(msg)
            _terminate_process_group(proc)
            rc = -124
        except BaseException:
            _terminate_process_group(proc)
            raise
        finally:
            if proc.poll() is None:
                _terminate_process_group(proc)
            reader.join(timeout=5.0)
    dt = time.monotonic() - t0
    if compact:
        print(f"[{name}] done rc={rc}{' (TIMEOUT)' if timed_out else ''} in {dt:.1f}s")
    else:
        print(f"==================== [{name}] rc={rc}{' (TIMEOUT)' if timed_out else ''} ({dt:.1f}s) ====================")
    sys.stdout.flush()
    return rc


def _newest_helix_source_mtime() -> tuple[float, str]:
    return newest_helix_source_mtime(REPO_ROOT)


def _first_exec(candidates: list[Path]) -> Path | None:
    for c in candidates:
        if c.exists() and os.access(c, os.X_OK):
            return c
    return None


def check_binary_freshness(suites: list[str], args: argparse.Namespace) -> list[str]:
    src_mtime, src_name = _newest_helix_source_mtime()
    if src_mtime <= 0.0:
        return []
    bench_dir = REPO_ROOT / "target" / "Release" / "bench_head_vs_commix"
    stress_dir = REPO_ROOT / "target" / "Release" / "helix_stress_suite"
    actor_dir = REPO_ROOT / "target" / "Release" / "helix_actor_vt_bench"
    med_dir = REPO_ROOT / "target" / "Release" / "helix_medium_buf_bench"
    game_dir = REPO_ROOT / "target" / "Release" / "helix_game_loop_bench"

    checks: list[tuple[str, Path | None]] = []
    if "sjsonnet" in suites:
        cands = ([Path(args.sjsonnet_helix_bin).expanduser()] if args.sjsonnet_helix_bin else [])
        if os.environ.get("HELIX_SJSONNET_BIN"):
            cands.append(Path(os.environ["HELIX_SJSONNET_BIN"]).expanduser())
        cands += [
            bench_dir / "sjsonnetHelix" / "target" / "scala-3.3.9" / "sjsonnethelix",
            bench_dir / "sjsonnetHelix_wave2a",
            bench_dir / "sjsonnetHelix_bin",
        ]
        checks.append(("sjsonnetHelix", _first_exec(cands)))
    if "http4s" in suites and args.http4s_gc in ("helix", "both"):
        cands = ([Path(args.http4s_helix_bin).expanduser()] if args.http4s_helix_bin else [])
        if os.environ.get("HELIX_SRV"):
            cands.append(Path(os.environ["HELIX_SRV"]).expanduser())
        cands += [
            bench_dir / "httpHelix" / "target" / "scala-3.3.9" / "httphelix",
            bench_dir / "httpHelix_wave2a",
            bench_dir / "httpHelix_bin",
        ]
        checks.append(("httpHelix", _first_exec(cands)))
    if "grpc" in suites or "fuzz" in suites:
        checks.append((
            "grpcHelix",
            _first_exec([stress_dir / "grpcHelix" / "target" / "scala-3.3.9" / "grpchelix"]),
        ))
    if "scalafmt" in suites or "fuzz" in suites:
        checks.append((
            "scalafmtHelix",
            _first_exec([stress_dir / "scalafmtHelix" / "target" / "scala-3.3.9" / "scalafmthelix"]),
        ))
    if "actor_vt" in suites and args.actor_vt_gc in ("helix", "both"):
        checks.append(("actorPingPongHelix", _first_exec([actor_dir / "actorPingPongHelix"])))
        checks.append(("vtPingPongHelix", _first_exec([actor_dir / "vtPingPongHelix"])))
    if "medium_buf" in suites and args.medium_buf_gc in ("helix", "both"):
        checks.append(("mediumBufHelix", _first_exec([med_dir / "mediumBufHelix"])))
    if "game_loop" in suites and any(
        p.strip() != "commix" for p in args.game_loop_profiles.split(",") if p.strip()
    ):
        checks.append(("gameLoopHelix", _first_exec([game_dir / "gameLoopHelix"])))
    if "ceiling" in suites:
        ceil_wls = {w.strip() for w in args.ceiling_workloads.split(",") if w.strip()}
        checked_labels = {lbl for lbl, _ in checks}
        if "http4s" in ceil_wls and "httpHelix" not in checked_labels:
            checks.append(("httpHelix", _first_exec([
                Path(args.http4s_helix_bin) if args.http4s_helix_bin else None,
                Path(os.environ["HELIX_SRV"]) if os.environ.get("HELIX_SRV") else None,
                bench_dir / "httpHelix" / "target" / "scala-3.3.9" / "httphelix",
                bench_dir / "httpHelix_bin",
            ])))
        if "grpc" in ceil_wls and "grpcHelix" not in checked_labels:
            checks.append(("grpcHelix", _first_exec([
                Path(os.environ["HELIX_GRPC_BIN"]) if os.environ.get("HELIX_GRPC_BIN") else None,
                stress_dir / "grpcHelix" / "target" / "scala-3.3.9" / "grpchelix",
            ])))
        if "actor_vt" in ceil_wls and "vtPingPongHelix" not in checked_labels:
            checks.append(("vtPingPongHelix", _first_exec([
                Path(os.environ["HELIX_VT_BIN"]) if os.environ.get("HELIX_VT_BIN") else None,
                actor_dir / "vtPingPongHelix",
            ])))

    stale: list[str] = []
    if checks:
        print(f"[freshness] newest Helix source: {src_name}")
        for label, bpath in checks:
            if bpath is None:
                print(f"  - {label:20s}: MISSING (will auto-build if supported)")
                continue
            delta_s = src_mtime - bpath.stat().st_mtime
            if delta_s > 2.0:
                print(f"  - {label:20s}: STALE (-{delta_s:.0f}s behind {src_name}) [{bpath}]")
                stale.append(label)
            else:
                print(f"  - {label:20s}: FRESH [{bpath.name}]")
    return stale


def summarize_dir(out_dir: Path) -> dict:
    summary: dict = {"dir": str(out_dir)}
    sj = out_dir / "sjsonnet.json"
    if sj.exists():
        d = json.loads(sj.read_text())
        suite_rows = d.get("suite", [])
        ladder_rows = [r for r in d.get("ladder", []) if not r.get("skipped_ram")]
        ladder_ok = [r for r in ladder_rows if r.get("rc_helix") == 0]
        suite_max_stw = max(
            (r.get("gc_helix", {}).get("stw_max_ms", 0.0) for r in suite_rows),
            default=0.0,
        )
        suite_full = sum(r.get("gc_helix", {}).get("full_cnt", 0) for r in suite_rows)
        suite_failures = sum(
            1 for r in suite_rows
            if r.get("rc_helix", 0) != 0 or r.get("anomalies")
        )
        ladder_failures = sum(
            1 for r in ladder_rows
            if r.get("helix_bad", False)
            or (r.get("rc_helix", 0) != 0 and not r.get("helix_oom", False))
        )
        ladder_max_stw = max(
            (r["gc_helix"]["stw_max_ms"] for r in ladder_ok), default=0.0
        )
        ladder_full = sum(r["gc_helix"]["full_cnt"] for r in ladder_ok)
        summary["sjsonnet"] = {
            "geomean_h_over_c": d.get("suite_geomean_h_over_c"),
            "suite_cases": len(suite_rows),
            "suite_max_stw_ms": suite_max_stw,
            "suite_full_gc": suite_full,
            "suite_failures": suite_failures,
            "ladder_tiers": len(ladder_rows),
            "ladder_ok_tiers": len(ladder_ok),
            "ladder_failures": ladder_failures,
            "ladder_non_oom_max_stw_ms": ladder_max_stw,
            "ladder_non_oom_full_gc": ladder_full,
            "max_stw_ms": max(suite_max_stw, ladder_max_stw),
            "any_anomaly": bool(d.get("any_anomaly", False) or suite_failures > 0 or ladder_failures > 0),
        }

    hp = out_dir / "http4s.json"
    if hp.exists():
        d = json.loads(hp.read_text())
        h_rows = [r for r in d.get("results", {}).get("helix", []) if not r.get("skipped_ram")]
        c_rows = [r for r in d.get("results", {}).get("commix", []) if not r.get("skipped_ram")]
        failed_tiers = [
            r["tier"] for r in h_rows
            if r.get("status") != "OK" or r.get("errors", 0) > 0 or r.get("full_cnt", 0) > 0
        ]
        commix_failed_tiers = [
            r["tier"] for r in c_rows
            if r.get("status") != "OK" or r.get("errors", 0) > 0
        ]
        summary["http4s"] = {
            "tiers": len(h_rows),
            "failed_tiers": failed_tiers,
            "errors": sum(r.get("errors", 0) for r in h_rows),
            "max_stw_ms": max((r.get("stw_max", 0.0) for r in h_rows), default=0.0),
            "max_work_ms": max((r.get("work_max", 0.0) for r in h_rows), default=0.0),
            "full_gc": sum(r.get("full_cnt", 0) for r in h_rows),
            "warnings": sum(r.get("warn_count", 0) for r in h_rows),
            "svc64_by_tier": {r["tier"]: r.get("svc64_rps", 0) for r in h_rows},
            "stw_by_tier": {r["tier"]: r.get("stw_max", 0.0) for r in h_rows},
            "commix_tiers": len(c_rows),
            "commix_failed_tiers": commix_failed_tiers,
            "commix_errors": sum(r.get("errors", 0) for r in c_rows),
            "commix_max_stw_ms": max((r.get("stw_max", 0.0) for r in c_rows), default=0.0),
        }

    st = out_dir / "stress.json"
    if st.exists():
        d = json.loads(st.read_text())
        grpc_entries = d.get("grpc", [])
        sfmt_entries = d.get("scalafmt", [])
        grpc_stw = max(
            (
                e["results"]["helix"]["summary"]["stw_max_ms_worst"]
                for e in grpc_entries
                if "helix" in e.get("results", {})
            ),
            default=0.0,
        )
        grpc_wrk = max(
            (
                e["results"]["helix"]["summary"].get("wrk_max_ms_worst", 0.0)
                for e in grpc_entries
                if "helix" in e.get("results", {})
            ),
            default=0.0,
        )
        grpc_full = sum(
            e["results"]["helix"]["summary"].get("full_stw_total", 0)
            for e in grpc_entries
            if "helix" in e.get("results", {})
        )
        grpc_qps = {
            f"{e.get('mode')}_c{e.get('c')}_{e.get('heap')}": e["results"]["helix"]["summary"].get("qps_med", 0.0)
            for e in grpc_entries
            if "helix" in e.get("results", {})
        }
        sfmt_stw = max(
            (
                e["results"]["helix"]["stw_max_ms_worst"]
                for e in sfmt_entries
                if "helix" in e.get("results", {})
            ),
            default=0.0,
        )
        sfmt_ms = {
            str(e.get("heap")): e["results"]["helix"].get("elapsed_ms_med", 0.0)
            for e in sfmt_entries
            if "helix" in e.get("results", {})
        }
        summary["stress"] = {
            "grpc_cases": len(grpc_entries),
            "scalafmt_cases": len(sfmt_entries),
            "grpc_max_stw_ms": grpc_stw,
            "grpc_max_work_ms": grpc_wrk,
            "grpc_full_gc": grpc_full,
            "grpc_qps_by_case": grpc_qps,
            "scalafmt_max_stw_ms": sfmt_stw,
            "scalafmt_ms_by_heap": sfmt_ms,
            "any_anomaly": bool(d.get("any_anomaly", False)),
        }

    fz = out_dir / "fuzz.json"
    if fz.exists():
        d = json.loads(fz.read_text())
        rows = d.get("results", [])
        failed = [r for r in rows if r.get("failures")]
        summary["fuzz"] = {
            "seed": d.get("seed"),
            "trials": len(rows),
            "failed_trials": len(failed),
            "max_stw_ms": max(
                (r.get("gc_stats", {}).get("max_stw_ms", 0.0) for r in rows),
                default=0.0,
            ),
        }

    av = out_dir / "actor_vt.json"
    if av.exists():
        d = json.loads(av.read_text())
        a_rows = [r for r in d.get("actor", {}).get("helix", []) if not r.get("skipped_ram")]
        v_rows = [r for r in d.get("vt", {}).get("helix", []) if not r.get("skipped_ram")]
        ca_rows = [r for r in d.get("actor", {}).get("commix", []) if not r.get("skipped_ram")]
        cv_rows = [r for r in d.get("vt", {}).get("commix", []) if not r.get("skipped_ram")]
        all_h = a_rows + v_rows
        all_c = ca_rows + cv_rows
        failed = [
            f"{r['workload']}:{r['tier']}" for r in all_h
            if r.get("status") != "OK" or r.get("full_cnt", 0) > 0 or r.get("warn_count", 0) > 0
        ]
        commix_failed = [
            f"{r['workload']}:{r['tier']}({r.get('status')})" for r in all_c
            if r.get("status") != "OK"
        ]
        summary["actor_vt"] = {
            "actor_tiers": len(a_rows),
            "vt_tiers": len(v_rows),
            "commix_actor_tiers": len(ca_rows),
            "commix_vt_tiers": len(cv_rows),
            "failed_tiers": failed,
            "commix_failed_tiers": commix_failed,
            "max_stw_ms": max((r.get("stw_max", 0.0) for r in all_h), default=0.0),
            "max_work_ms": max((r.get("work_max", 0.0) for r in all_h), default=0.0),
            "commix_max_stw_ms": max((r.get("stw_max", 0.0) for r in all_c), default=0.0),
            "full_gc": sum(r.get("full_cnt", 0) for r in all_h),
            "warnings": sum(r.get("warn_count", 0) for r in all_h),
            "any_anomaly": bool(d.get("any_anomaly", False)),
        }

    mb = out_dir / "medium_buf.json"
    if mb.exists():
        d = json.loads(mb.read_text())
        h_rows = [r for r in d.get("results", {}).get("helix", []) if not r.get("skipped_ram")]
        c_rows = [r for r in d.get("results", {}).get("commix", []) if not r.get("skipped_ram")]
        failed = [
            r["tier"] for r in h_rows
            if r.get("status") != "OK" or r.get("full_cnt", 0) > 0 or r.get("warn_count", 0) > 0
        ]
        c_failed = [r["tier"] for r in c_rows if r.get("status") != "OK"]
        summary["medium_buf"] = {
            "requested_gc": d.get("requested_gc", "both"),
            "tiers": len(h_rows),
            "commix_tiers": len(c_rows),
            "failed_tiers": failed,
            "commix_failed_tiers": c_failed,
            "max_stw_ms": max((r.get("stw_max", 0.0) for r in h_rows), default=0.0),
            "max_work_ms": max((r.get("work_max", 0.0) for r in h_rows), default=0.0),
            "commix_max_stw_ms": max((r.get("stw_max", 0.0) for r in c_rows), default=0.0),
            "full_gc": sum(r.get("full_cnt", 0) for r in h_rows),
            "warnings": sum(r.get("warn_count", 0) for r in h_rows),
            "mbs_by_tier": {r["tier"]: r.get("throughput_mbs") or 0.0 for r in h_rows},
            "rss_by_tier": {r["tier"]: r.get("rss_mb") or 0.0 for r in h_rows},
            "any_anomaly": bool(d.get("any_anomaly", False)),
        }

    gl = out_dir / "game_loop.json"
    if gl.exists():
        d = json.loads(gl.read_text())
        res = d.get("results", {})
        hp_rows = [r for r in res.get("helix", []) if not r.get("skipped_ram")]
        he_rows = [r for r in res.get("helix_eco", []) if not r.get("skipped_ram")]
        hh_rows = [r for r in res.get("helix_hint", []) if not r.get("skipped_ram")]
        heh_rows = [r for r in res.get("helix_eco_hint", []) if not r.get("skipped_ram")]
        c_rows = [r for r in res.get("commix", []) if not r.get("skipped_ram")]
        all_h = hp_rows + he_rows + hh_rows + heh_rows
        primary_h = hh_rows or hp_rows or heh_rows or he_rows
        failed = [
            f"{r['profile']}:{r['tier']}" for r in all_h
            if r.get("status") != "OK" or r.get("full_cnt", 0) > 0 or r.get("warn_count", 0) > 0
        ]
        c_failed = [r["tier"] for r in c_rows if r.get("status") != "OK"]
        summary["game_loop"] = {
            "requested_profiles": d.get("requested_profiles", []),
            "tiers": len(hp_rows),
            "eco_tiers": len(he_rows),
            "hint_tiers": len(hh_rows) + len(heh_rows),
            "commix_tiers": len(c_rows),
            "failed_tiers": failed,
            "commix_failed_tiers": c_failed,
            "max_stw_ms": max((r.get("stw_max") or 0.0 for r in all_h), default=0.0),
            "max_work_ms": max((r.get("work_max") or 0.0 for r in all_h), default=0.0),
            "commix_max_stw_ms": max((r.get("stw_max") or 0.0 for r in c_rows), default=0.0),
            "full_gc": sum(r.get("full_cnt") or 0 for r in all_h),
            "warnings": sum(r.get("warn_count") or 0 for r in all_h),
            "dropped_total": sum(r.get("dropped_frames") or 0 for r in primary_h),
            "all_dropped_total": sum(r.get("dropped_frames") or 0 for r in all_h),
            "commix_dropped_total": sum(r.get("dropped_frames") or 0 for r in c_rows),
            "p99_by_tier": {r["tier"]: r.get("frame_p99_ms") or 0.0 for r in primary_h},
            "low1_by_tier": {r["tier"]: r.get("low_1pct_fps") or 0.0 for r in primary_h},
            "any_anomaly": bool(d.get("any_anomaly", False)),
        }

    cl = out_dir / "ceiling.json"
    if cl.exists():
        d = json.loads(cl.read_text())
        rows = d.get("results", [])
        failed = [
            f"{r.get('workload')}:{r.get('tier')}({r.get('status')})"
            for r in rows
            if r.get("status") != "OK"
        ]
        rec_failed = [
            f"{r.get('workload')}:{r.get('tier')}"
            for r in rows
            if not (r.get("recovery") or {}).get("passed")
        ]
        rec_stw_max = max(
            (float((r.get("recovery") or {}).get("stw_max_ms") or 0.0) for r in rows),
            default=0.0,
        )
        full_stw_total = sum(
            sum(int(st.get("full_stw_count") or 0) for st in (r.get("steps") or []))
            for r in rows
        )
        ceilings = {
            f"{r.get('workload')}:{r.get('tier')}": float(r.get("fine_ceiling_multiplier") or 0.0)
            for r in rows
        }
        summary["ceiling"] = {
            "cases": len(rows),
            "stage_sec": d.get("stage_sec", 60),
            "failed_cases": failed,
            "recovery_failed": rec_failed,
            "recovery_max_stw_ms": rec_stw_max,
            "full_stw_total": full_stw_total,
            "ceilings_by_case": ceilings,
            "any_anomaly": bool(d.get("any_anomaly", False)),
        }
    return summary


def _parse_tier_mb(tier: str) -> float:
    s = str(tier).strip().upper()
    try:
        if s.endswith("GB"):
            return float(s[:-2]) * 1024.0
        if s.endswith("G"):
            return float(s[:-1]) * 1024.0
        if s.endswith("MB"):
            return float(s[:-2])
        if s.endswith("M"):
            return float(s[:-1])
        if s.endswith("KB"):
            return float(s[:-2]) / 1024.0
        if s.endswith("K"):
            return float(s[:-1]) / 1024.0
    except ValueError:
        return 0.0
    return 0.0


def evaluate_verdict(cur: dict, prev: dict, max_stw_ms: float) -> bool:
    print("\n================ BENCHMARK GATE VERDICT ================")
    passed = True
    failed_steps = {k: v for k, v in cur.get("rcs", {}).items() if v != 0}
    if failed_steps:
        print(f"  step_rc  | FAILED steps: {failed_steps}")
        passed = False
    checkmark_exempt = bool(cur.get("stw_exempt", False))
    if "sjsonnet" in cur:
        c = cur["sjsonnet"]
        p = prev.get("sjsonnet", {})
        gm_c = c.get("geomean_h_over_c")
        gm_p = p.get("geomean_h_over_c")
        stw_c = c.get("max_stw_ms", 0.0)
        stw_p = p.get("max_stw_ms", p.get("ladder_non_oom_max_stw_ms"))
        full_c = c.get("suite_full_gc", 0) + c.get("ladder_non_oom_full_gc", 0)
        print(
            f"  sjsonnet | geomean={gm_c} (prev={gm_p}) | STWmax={stw_c:.3f}ms (prev={stw_p}) | "
            f"full={full_c} | failures={c.get('suite_failures', 0) + c.get('ladder_failures', 0)}"
        )
        if c.get("any_anomaly") or (not checkmark_exempt and stw_c > max_stw_ms) or full_c > 0:
            passed = False
        if c.get("ladder_tiers", 0) > 0 and c.get("ladder_ok_tiers", 0) == 0:
            print("    ! sjsonnet ladder had 0 passing tiers")
            passed = False
        if gm_c is not None and gm_p is not None and gm_c > gm_p + 0.01:
            print(f"    ! sjsonnet geomean regressed: {gm_c:.4f}x vs prev {gm_p:.4f}x")
            passed = False

    if "http4s" in cur:
        c = cur["http4s"]
        p = prev.get("http4s", {})
        c_tiers = c.get("commix_tiers", 0)
        c_errs = c.get("commix_errors", 0)
        c_failed = c.get("commix_failed_tiers", [])
        print(
            f"  http4s   | helix_tiers={c['tiers']} failed={c['failed_tiers']} | "
            f"commix_tiers={c_tiers} failed={c_failed} | "
            f"STWmax={c['max_stw_ms']:.3f}ms (prev={p.get('max_stw_ms')}) | "
            f"WrkMax={c['max_work_ms']:.3f}ms | full={c['full_gc']} | warns={c['warnings']} (prev={p.get('warnings')})"
        )
        if c["tiers"] == 0 and c_tiers == 0:
            passed = False
        if c["tiers"] > 0 and (
            c["failed_tiers"]
            or c["errors"] > 0
            or (not checkmark_exempt and c["max_stw_ms"] > max_stw_ms)
            or c["full_gc"] > 0
            or c["warnings"] > 0
        ):
            passed = False
        if c_tiers > 0 and (c_failed or c_errs > 0):
            passed = False

    if "stress" in cur:
        c = cur["stress"]
        p = prev.get("stress", {})
        print(
            f"  stress   | gRPC STWmax={c['grpc_max_stw_ms']:.3f}ms (prev={p.get('grpc_max_stw_ms')}) | "
            f"scalafmt STWmax={c['scalafmt_max_stw_ms']:.3f}ms (prev={p.get('scalafmt_max_stw_ms')}) | "
            f"any_anomaly={c['any_anomaly']}"
        )
        if c["any_anomaly"] or (
            not checkmark_exempt
            and (c["grpc_max_stw_ms"] > max_stw_ms or c["scalafmt_max_stw_ms"] > max_stw_ms)
        ):
            passed = False

    if "fuzz" in cur:
        c = cur["fuzz"]
        print(
            f"  fuzz     | seed={c['seed']} trials={c['trials']} failed={c['failed_trials']} | "
            f"STWmax={c['max_stw_ms']:.3f}ms{' (checkmark-exempt)' if checkmark_exempt else ''}"
        )
        if c["trials"] == 0 or c["failed_trials"] > 0 or (not checkmark_exempt and c["max_stw_ms"] > max_stw_ms):
            passed = False

    if "actor_vt" in cur:
        c = cur["actor_vt"]
        p = prev.get("actor_vt", {})
        h_total = c["actor_tiers"] + c["vt_tiers"]
        c_total = c.get("commix_actor_tiers", 0) + c.get("commix_vt_tiers", 0)
        c_failed = c.get("commix_failed_tiers", [])
        if h_total > 0:
            print(
                f"  actor_vt | helix(actor={c['actor_tiers']} vt={c['vt_tiers']}) failed={c['failed_tiers']} | "
                f"commix(actor={c.get('commix_actor_tiers', 0)} vt={c.get('commix_vt_tiers', 0)}) failed={c_failed} | "
                f"STWmax={c['max_stw_ms']:.3f}ms (prev={p.get('max_stw_ms')}) | "
                f"WrkMax={c['max_work_ms']:.3f}ms | full={c['full_gc']} | warns={c['warnings']}"
            )
        else:
            print(
                f"  actor_vt | commix-only(actor={c.get('commix_actor_tiers', 0)} vt={c.get('commix_vt_tiers', 0)}) "
                f"failed={c_failed} | CommixSTWmax={c.get('commix_max_stw_ms', 0.0):.3f}ms"
            )
        if h_total + c_total == 0:
            passed = False
        if h_total > 0 and (
            c["failed_tiers"]
            or (not checkmark_exempt and c["max_stw_ms"] > max_stw_ms)
            or c["full_gc"] > 0
            or c["warnings"] > 0
            or c["any_anomaly"]
        ):
            passed = False
        if h_total == 0 and c_failed:
            passed = False

    if "medium_buf" in cur:
        c = cur["medium_buf"]
        p = prev.get("medium_buf", {})
        print(
            f"  med_buf  | helix_tiers={c['tiers']} failed={c['failed_tiers']} | "
            f"commix_tiers={c.get('commix_tiers', 0)} failed={c.get('commix_failed_tiers', [])} | "
            f"STWmax={c['max_stw_ms']:.3f}ms (prev={p.get('max_stw_ms')}) | "
            f"WrkMax={c['max_work_ms']:.3f}ms | full={c['full_gc']} | warns={c['warnings']}"
        )
        if c["tiers"] == 0 and c.get("commix_tiers", 0) == 0:
            passed = False
        if c.get("requested_gc", "both") in ("helix", "both") and c["tiers"] == 0:
            passed = False
        if c["tiers"] > 0:
            rss_anomalies = []
            rss_map = c.get("rss_by_tier") or {}
            if not rss_map:
                print("    ! med_buf RSS plateau gate skipped: rss_by_tier missing from summary")
            prev_rss = p.get("rss_by_tier") or {}
            for tier, raw_rss in rss_map.items():
                rss_mb = float(raw_rss or 0.0)
                cap_mb = _parse_tier_mb(tier)
                if cap_mb <= 0.0:
                    print(f"    ! med_buf RSS cap check skipped: unparseable tier '{tier}'")
                elif rss_mb > max(cap_mb * 1.85 + 64.0, 96.0):
                    rss_anomalies.append(f"{tier}:{rss_mb:.1f}MB>cap({cap_mb:.0f}MB)")
                p_rss = prev_rss.get(tier)
                if p_rss and rss_mb > float(p_rss) * 1.25 + 32.0:
                    rss_anomalies.append(f"{tier}:{rss_mb:.1f}MB>prev({float(p_rss):.1f}MB)")
            if rss_anomalies:
                print(f"    ! med_buf RSS plateau anomaly: {rss_anomalies}")
                passed = False
        if c["tiers"] > 0 and (
            c["failed_tiers"]
            or (not checkmark_exempt and c["max_stw_ms"] > max_stw_ms)
            or c["full_gc"] > 0
            or c["warnings"] > 0
            or c["any_anomaly"]
        ):
            passed = False
        if c["tiers"] == 0 and c.get("commix_tiers", 0) > 0 and c.get("commix_failed_tiers"):
            passed = False

    if "game_loop" in cur:
        c = cur["game_loop"]
        p = prev.get("game_loop", {})
        h_total = c["tiers"] + c["eco_tiers"] + c.get("hint_tiers", 0)
        print(
            f"  game_lp  | helix={c['tiers']} eco={c['eco_tiers']} hint={c.get('hint_tiers', 0)} failed={c['failed_tiers']} | "
            f"commix={c.get('commix_tiers', 0)} failed={c.get('commix_failed_tiers', [])} | "
            f"drop(H/C)={c['dropped_total']}/{c['commix_dropped_total']} | "
            f"STWmax={c['max_stw_ms']:.3f}ms (prev={p.get('max_stw_ms')}) | "
            f"WrkMax={c['max_work_ms']:.3f}ms | full={c['full_gc']} | warns={c['warnings']}"
        )
        requested_h = any(p != "commix" for p in c.get("requested_profiles", []))
        if h_total + c.get("commix_tiers", 0) == 0 or (requested_h and h_total == 0):
            passed = False
        if h_total > 0 and (
            c["failed_tiers"]
            or (not checkmark_exempt and c["max_stw_ms"] > max_stw_ms)
            or c["full_gc"] > 0
            or c["warnings"] > 0
            or c["any_anomaly"]
        ):
            passed = False
        if h_total == 0 and c.get("commix_tiers", 0) > 0 and c.get("commix_failed_tiers"):
            passed = False

    if "ceiling" in cur:
        c = cur["ceiling"]
        print(
            f"  ceiling  | cases={c['cases']} stage={c['stage_sec']}s failed={c['failed_cases']} | "
            f"rec_failed={c['recovery_failed']} | RecSTWmax={c['recovery_max_stw_ms']:.3f}ms"
        )
        if (
            c["cases"] == 0
            or c["failed_cases"]
            or c["recovery_failed"]
            or (not checkmark_exempt and c["recovery_max_stw_ms"] > max_stw_ms)
            or c["any_anomaly"]
        ):
            passed = False

    stw_label = "exempt (CHECKMARK/VERIFY)" if checkmark_exempt else f"<= {max_stw_ms:g}ms"
    print(f"  GATE VERDICT (STW {stw_label}, 0 Full GC, 0 errors): {'PASS' if passed else 'FAIL'}")
    print("========================================================")
    return passed


def write_summary_markdown(
    cur: dict, prev: dict, max_stw_ms: float, gate_ok: bool, out_dir: Path
) -> str:
    """Write a compact ~25-line summary scoreboard to `<out_dir>/summary.md`."""
    cpu_b = cur.get("host_cpu_budget", {})
    cpu_note = (
        f"parallelism={cpu_b.get('parallelism', '?')}, "
        f"quota_cpus={cpu_b.get('quota_cpus', 'unbounded')}, "
        f"effective={cpu_b.get('effective_cpus', '?')}, "
        f"burst_unbounded={cpu_b.get('burst_unbounded', False)}"
    )
    lines = [
        f"# Helix GC Benchmark Summary (`{out_dir.name}` @ `{cur.get('git_rev', 'unknown')}`)",
        "",
        f"**Verdict**: `{'PASS' if gate_ok else 'FAIL'}` (red-line STW <= `{max_stw_ms:g} ms`, 0 non-OOM Full GC, 0 errors)",
        f"**Host CPU Budget**: `{cpu_note}`",
        "",
        "| Suite | Key Metric | STWmax | WrkMax | Full | Warns/Err | Prev Delta |",
        "|---|---|---:|---:|---:|---:|---|",
    ]
    if "sjsonnet" in cur:
        c = cur["sjsonnet"]
        p = prev.get("sjsonnet", {})
        gm = c.get("geomean_h_over_c")
        pgm = p.get("geomean_h_over_c")
        delta = f"{gm - pgm:+.4f}x" if (gm is not None and pgm is not None) else "-"
        full = c.get("suite_full_gc", 0) + c.get("ladder_non_oom_full_gc", 0)
        errs = c.get("suite_failures", 0) + c.get("ladder_failures", 0)
        gm_s = f"geomean={gm:.4f}x ({c.get('ladder_ok_tiers', 0)}/{c.get('ladder_tiers', 0)} ladder)" if gm is not None else "n/a"
        lines.append(f"| sjsonnet | {gm_s} | {c.get('max_stw_ms', 0.0):.3f}ms | - | {full} | {errs} | {delta} |")
    if "http4s" in cur:
        c = cur["http4s"]
        p = prev.get("http4s", {})
        svc = c.get("svc64_by_tier", {})
        key = ", ".join(f"{t}:{svc[t]:,.0f}" for t in ("1G", "4G", "8G", "12G") if t in svc) or f"{c['tiers']} tiers"
        pstw = p.get("max_stw_ms")
        delta = f"STW {c['max_stw_ms'] - pstw:+.3f}ms" if pstw is not None else "-"
        lines.append(
            f"| http4s | {key} | {c['max_stw_ms']:.3f}ms | {c['max_work_ms']:.3f}ms | "
            f"{c['full_gc']} | {c['warnings']}/{c['errors']} | {delta} |"
        )
    if "stress" in cur:
        c = cur["stress"]
        p = prev.get("stress", {})
        qps = c.get("grpc_qps_by_case", {})
        sfmt = c.get("scalafmt_ms_by_heap", {})
        parts = []
        if qps:
            parts.append("gRPC " + ", ".join(f"{k}:{v:,.0f}" for k, v in list(qps.items())[:4]))
        if sfmt:
            parts.append("sfmt " + ", ".join(f"{k}:{v:.0f}ms" for k, v in sfmt.items()))
        pstw = p.get("grpc_max_stw_ms")
        delta = f"gRPC STW {c['grpc_max_stw_ms'] - pstw:+.3f}ms" if pstw is not None else "-"
        lines.append(
            f"| stress | {'; '.join(parts) or 'ok'} | {max(c['grpc_max_stw_ms'], c['scalafmt_max_stw_ms']):.3f}ms | "
            f"{c.get('grpc_max_work_ms', 0.0):.3f}ms | {c.get('grpc_full_gc', 0)} | "
            f"{'ANOM' if c['any_anomaly'] else '0'} | {delta} |"
        )
    if "actor_vt" in cur:
        c = cur["actor_vt"]
        p = prev.get("actor_vt", {})
        pstw = p.get("max_stw_ms")
        delta = f"STW {c['max_stw_ms'] - pstw:+.3f}ms" if pstw is not None else "-"
        lines.append(
            f"| actor_vt | actor={c['actor_tiers']} vt={c['vt_tiers']} | {c['max_stw_ms']:.3f}ms | "
            f"{c['max_work_ms']:.3f}ms | {c['full_gc']} | {c['warnings']}/{len(c['failed_tiers'])} | {delta} |"
        )
    if "medium_buf" in cur:
        c = cur["medium_buf"]
        p = prev.get("medium_buf", {})
        mbs = c.get("mbs_by_tier", {})
        key = ", ".join(f"{t}:{v:,.0f}MB/s" for t, v in mbs.items()) or f"{c['tiers']} tiers"
        pstw = p.get("max_stw_ms")
        delta = f"STW {c['max_stw_ms'] - pstw:+.3f}ms" if pstw is not None else "-"
        lines.append(
            f"| medium_buf | {key} | {c['max_stw_ms']:.3f}ms | {c['max_work_ms']:.3f}ms | "
            f"{c['full_gc']} | {c['warnings']}/{len(c['failed_tiers'])} | {delta} |"
        )
    if "game_loop" in cur:
        c = cur["game_loop"]
        p = prev.get("game_loop", {})
        low1 = c.get("low1_by_tier", {})
        key = ", ".join(f"{t.split('_')[0]}:{v:.1f}fps" for t, v in low1.items()) or f"{c['tiers']} tiers"
        pstw = p.get("max_stw_ms")
        delta = f"STW {c['max_stw_ms'] - pstw:+.3f}ms" if pstw is not None else "-"
        lines.append(
            f"| game_loop | {key} (drop {c['dropped_total']} vs C:{c['commix_dropped_total']}) | {c['max_stw_ms']:.3f}ms | "
            f"{c['max_work_ms']:.3f}ms | {c['full_gc']} | {c['warnings']}/{len(c['failed_tiers'])} | {delta} |"
        )
    if "ceiling" in cur:
        c = cur["ceiling"]
        top_c = ", ".join(f"{k}={v:.1f}x" for k, v in list(c.get("ceilings_by_case", {}).items())[:4]) or f"{c['cases']} cases"
        errs = len(c.get("failed_cases", [])) + len(c.get("recovery_failed", []))
        lines.append(
            f"| ceiling | {top_c} ({c['stage_sec']}s) | {c['recovery_max_stw_ms']:.3f}ms | - | {c.get('full_stw_total', 0)} | {errs} | - |"
        )
    if "fuzz" in cur:
        c = cur["fuzz"]
        lines.append(
            f"| fuzz | seed={c['seed']} trials={c['trials']} | {c['max_stw_ms']:.3f}ms | - | 0 | {c['failed_trials']} | - |"
        )
    md = "\n".join(lines) + "\n"
    (out_dir / "summary.md").write_text(md)
    return md


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Unified Repeatable Helix GC Benchmark, Doubling-Ladder, Stress & Fuzz Suite"
    )
    ap.add_argument(
        "--preset",
        choices=["quick", "standard", "full"],
        default="standard",
        help="quick: fast subset; standard: all 7 core suites (sjsonnet+http4s+grpc+scalafmt+actor_vt+medium_buf+game_loop); full: standard+fuzz",
    )
    ap.add_argument(
        "--suites",
        default="",
        help="Comma-separated override from: sjsonnet,http4s,scalafmt,grpc,fuzz,actor_vt,medium_buf,game_loop,ceiling",
    )
    ap.add_argument("--tag", default=f"run_{git_short_rev()}_{int(time.time())}")
    ap.add_argument("--out-root", default=str(RESULTS_ROOT))
    ap.add_argument("--compare", default="", help="Previous result dir to compare against")
    ap.add_argument("--max-stw-ms", type=float, default=1.0)
    ap.add_argument("--step-timeout-sec", type=float, default=14400.0, help="Hard wall-clock watchdog per suite step")
    ap.add_argument("--sjsonnet-helix-bin", default=None)
    ap.add_argument("--sjsonnet-commix-bin", default=None)
    ap.add_argument("--http4s-helix-bin", default=None)
    ap.add_argument("--http4s-commix-bin", default=None)
    ap.add_argument("--http4s-gc", choices=["helix", "commix", "both"], default="helix")
    ap.add_argument("--http4s-tiers", default="")
    ap.add_argument(
        "--old-trigger-ratio",
        type=float,
        default=0.0,
        help="Optional GC_HELIX_OLD_TRIGGER_RATIO override forwarded to http4s and stress suites",
    )
    ap.add_argument(
        "--periodic-gc-sec",
        type=float,
        default=0.0,
        help="Optional GC_HELIX_PERIODIC_GC_SEC override forwarded to http4s and stress suites",
    )
    ap.add_argument("--sjsonnet-tiers", default="")
    ap.add_argument("--actor-vt-gc", choices=["helix", "commix", "both"], default="helix")
    ap.add_argument("--actor-tiers", default="")
    ap.add_argument("--vt-tiers", default="")
    ap.add_argument("--medium-buf-gc", choices=["helix", "commix", "both"], default="both")
    ap.add_argument("--medium-buf-tiers", default="")
    ap.add_argument("--game-loop-profiles", default="helix,helix_eco,helix_hint,helix_eco_hint,commix")
    ap.add_argument("--game-loop-tiers", default="")
    ap.add_argument("--ceiling-workloads", default="http4s,grpc,actor_vt")
    ap.add_argument("--ceiling-tiers", default="")
    ap.add_argument("--ceiling-stage-sec", type=int, default=60)
    ap.add_argument("--ceiling-allow-short-stage", action="store_true")
    ap.add_argument("--fuzz-trials", type=int, default=8)
    ap.add_argument("--fuzz-seed", type=int, default=42)
    ap.add_argument(
        "--compact",
        action="store_true",
        help="Compact console mode: write full raw logs to files and emit only 1-line progress + summary.md",
    )
    ap.add_argument(
        "--strict-freshness",
        action="store_true",
        help="Fail fast (rc=2) if any Helix benchmark binary is older than gc/helix or HelixLowering sources",
    )
    ap.add_argument(
        "--require-quiet-host",
        action="store_true",
        help=f"Abort with exit {BENCH_EXIT_INCONCLUSIVE} (INCONCLUSIVE) when host load ratio exceeds --max-quiet-load-ratio",
    )
    ap.add_argument(
        "--max-quiet-load-ratio",
        type=float,
        default=0.35,
        help="Maximum allowed 1m loadavg / effective_cpus ratio when --require-quiet-host is set (default: 0.35)",
    )
    ap.add_argument(
        "--preserve-helix-env",
        action="store_true",
        help="Preserve ambient GC_HELIX_* env vars instead of scrubbing them for clean baseline runs",
    )
    args = ap.parse_args()

    if args.step_timeout_sec <= 0:
        print("ERROR: --step-timeout-sec must be > 0", file=sys.stderr)
        return 2
    if args.old_trigger_ratio != 0.0 and not (0.05 <= args.old_trigger_ratio < 1.0):
        print("ERROR: --old-trigger-ratio must be 0 (default) or within [0.05, 1.0)", file=sys.stderr)
        return 2
    if args.periodic_gc_sec < 0.0:
        print("ERROR: --periodic-gc-sec must be >= 0", file=sys.stderr)
        return 2

    if args.suites:
        suites = [s.strip() for s in args.suites.split(",") if s.strip()]
        invalid = [s for s in suites if s not in VALID_SUITES]
        if not suites or invalid:
            print(
                f"ERROR: invalid --suites={args.suites!r}; expected subset of {VALID_SUITES}",
                file=sys.stderr,
            )
            return 2
    elif args.preset == "quick":
        suites = ["sjsonnet", "http4s", "scalafmt", "game_loop"]
    elif args.preset == "full":
        suites = ["sjsonnet", "http4s", "grpc", "scalafmt", "actor_vt", "medium_buf", "game_loop", "fuzz"]
    else:
        suites = ["sjsonnet", "http4s", "grpc", "scalafmt", "actor_vt", "medium_buf", "game_loop"]

    cpu_budget = probe_host_cpu_budget()
    is_quiet, quiet_reason, quiet_details = check_quiet_host(
        max_load_ratio=args.max_quiet_load_ratio, cpu_budget=cpu_budget
    )
    print(
        f"[host] logical={cpu_budget['logical_cpus']} parallelism={cpu_budget['parallelism']} "
        f"quota_cpus={cpu_budget['quota_cpus']} effective={cpu_budget['effective_cpus']} "
        f"burst_unbounded={cpu_budget['burst_unbounded']} load1={quiet_details['loadavg_1m']:.2f} "
        f"(ratio={quiet_details['load_ratio']:.2f})"
    )
    if cpu_budget["burst_unbounded"]:
        print(
            "WARNING: running in a burst_unbounded container (parallelism > 1 with no CFS CPU quota); "
            "shared-host neighbor contention can skew TTSP/throughput.",
            file=sys.stderr,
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

    for flag_name, bin_arg in (
        ("--sjsonnet-helix-bin", args.sjsonnet_helix_bin),
        ("--http4s-helix-bin", args.http4s_helix_bin),
    ):
        if bin_arg:
            p = Path(bin_arg).expanduser()
            if not (p.exists() and os.access(p, os.X_OK)):
                print(
                    f"ERROR: explicit {flag_name}={bin_arg!r} does not exist or is not executable",
                    file=sys.stderr,
                )
                return 2

    stale_bins = check_binary_freshness(suites, args)
    if stale_bins:
        if args.strict_freshness:
            print(
                f"ERROR: stale Helix benchmark binaries detected ({', '.join(stale_bins)}); "
                "republish nativelib and relink before benchmarking (or drop --strict-freshness).",
                file=sys.stderr,
            )
            return 2
        print(
            f"WARNING: stale Helix benchmark binaries detected ({', '.join(stale_bins)}); "
            "results may not reflect current gc/helix or compiler sources.",
            file=sys.stderr,
        )

    out_dir = Path(args.out_root).expanduser().resolve() / args.tag
    out_dir.mkdir(parents=True, exist_ok=True)
    TMP_DIR.mkdir(parents=True, exist_ok=True)

    if args.preserve_helix_env:
        env = os.environ.copy()
        scrubbed_env: list[str] = []
    else:
        env, scrubbed_env = sanitize_helix_bench_env(os.environ)
        if scrubbed_env:
            print(
                f"[env-hygiene] scrubbed ambient GC_HELIX_* vars ({', '.join(scrubbed_env)}); "
                "pass --preserve-helix-env when intentionally benchmarking an experimental knob."
            )
    env["TMPDIR"] = str(TMP_DIR)
    env["PYTHONUNBUFFERED"] = "1"
    enable_checkmark = env.get("GC_HELIX_CHECKMARK", "").strip().lower() in ("1", "true", "yes")
    enable_verify = env.get("GC_HELIX_VERIFY", "").strip().lower() in ("1", "true", "yes")
    stw_exempt = enable_checkmark or enable_verify
    suite_stw_ms = 60000.0 if stw_exempt else args.max_stw_ms

    rcs = {}
    if "sjsonnet" in suites:
        cmd = [
            sys.executable,
            str(SUITES_DIR / "sjsonnet.py"),
            "--max-stw-ms", str(suite_stw_ms),
            "--fail-on-anomaly",
            "--out", str(out_dir / "sjsonnet.json"),
        ]
        if args.preserve_helix_env:
            cmd.append("--preserve-helix-env")
        if args.sjsonnet_helix_bin:
            cmd += ["--helix-bin", args.sjsonnet_helix_bin]
        if args.sjsonnet_commix_bin:
            cmd += ["--commix-bin", args.sjsonnet_commix_bin]
        if args.preset == "quick":
            cmd += ["--reps", "5", "--ladder-reps", "1"]
        if args.sjsonnet_tiers:
            cmd += ["--tiers", args.sjsonnet_tiers]
        elif args.preset == "quick":
            cmd += ["--tiers", "32M,64M,128M,512M,4G"]
        rcs["sjsonnet"] = run_step("sjsonnet", cmd, out_dir / "sjsonnet.log", env, args.step_timeout_sec, args.compact)

    if "http4s" in suites:
        cmd = [
            sys.executable,
            str(SUITES_DIR / "http4s_doubling.py"),
            "--gc", args.http4s_gc,
            "--max-stw-ms", str(suite_stw_ms),
            "--fail-on-anomaly",
            "--out", str(out_dir / "http4s.json"),
        ]
        if args.preserve_helix_env:
            cmd.append("--preserve-helix-env")
        if args.http4s_helix_bin:
            cmd += ["--helix-bin", args.http4s_helix_bin]
        if args.http4s_commix_bin:
            cmd += ["--commix-bin", args.http4s_commix_bin]
        if args.http4s_tiers:
            cmd += ["--tiers", args.http4s_tiers]
        elif args.preset == "quick":
            cmd += ["--tiers", "16M,32M,64M,128M,4G,12G"]
        if args.old_trigger_ratio > 0.0:
            cmd += ["--old-trigger-ratio", str(args.old_trigger_ratio)]
        if args.periodic_gc_sec > 0.0:
            cmd += ["--periodic-gc-sec", str(args.periodic_gc_sec)]
        rcs["http4s"] = run_step("http4s", cmd, out_dir / "http4s.log", env, args.step_timeout_sec, args.compact)

    stress_scenes = []
    if "grpc" in suites:
        stress_scenes.extend(["echo", "nested", "server_stream", "bidi_stream"])
    if "scalafmt" in suites:
        stress_scenes.append("scalafmt")
    if stress_scenes:
        cmd = [
            sys.executable,
            str(SUITES_DIR / "stress.py"),
            "--scenes", ",".join(stress_scenes),
            "--max-stw-ms", str(suite_stw_ms),
            "--out", str(out_dir / "stress.json"),
        ]
        if args.preserve_helix_env:
            cmd.append("--preserve-helix-env")
        if args.old_trigger_ratio > 0.0:
            cmd += ["--old-trigger-ratio", str(args.old_trigger_ratio)]
        if args.periodic_gc_sec > 0.0:
            cmd += ["--periodic-gc-sec", str(args.periodic_gc_sec)]
        if args.preset == "quick":
            cmd += ["--rounds", "1", "--warmup", "5", "--duration", "60", "--gcs", "helix"]
        rcs["stress"] = run_step("stress", cmd, out_dir / "stress.log", env, args.step_timeout_sec, args.compact)

    if "fuzz" in suites:
        cmd = [
            sys.executable,
            str(SUITES_DIR / "fuzz.py"),
            "--seed", str(args.fuzz_seed),
            "--trials", str(args.fuzz_trials),
            "--max-stw-ms", str(args.max_stw_ms),
            "--out", str(out_dir / "fuzz.json"),
        ]
        if enable_checkmark:
            cmd.append("--checkmark")
        if enable_verify:
            cmd.append("--verify")
        rcs["fuzz"] = run_step("fuzz", cmd, out_dir / "fuzz.log", env, args.step_timeout_sec, args.compact)

    if "actor_vt" in suites:
        cmd = [
            sys.executable,
            str(SUITES_DIR / "actor_vt.py"),
            "--gc", args.actor_vt_gc,
            "--max-stw-ms", str(suite_stw_ms),
            "--fail-on-anomaly",
            "--out", str(out_dir / "actor_vt.json"),
        ]
        if args.actor_tiers:
            cmd += ["--actor-tiers", args.actor_tiers]
        elif args.preset == "quick":
            cmd += ["--actor-tiers", "64M,256M_tight,1G"]
        if args.vt_tiers:
            cmd += ["--vt-tiers", args.vt_tiers]
        elif args.preset == "quick":
            cmd += ["--vt-tiers", "64M,256M,1G"]
        if args.preset == "quick":
            cmd += ["--duration", "60"]
        rcs["actor_vt"] = run_step("actor_vt", cmd, out_dir / "actor_vt.log", env, args.step_timeout_sec, args.compact)

    if "medium_buf" in suites:
        cmd = [
            sys.executable,
            str(SUITES_DIR / "medium_buf.py"),
            "--gc", args.medium_buf_gc,
            "--max-stw-ms", str(suite_stw_ms),
            "--fail-on-anomaly",
            "--out", str(out_dir / "medium_buf.json"),
        ]
        if args.medium_buf_tiers:
            cmd += ["--tiers", args.medium_buf_tiers]
        elif args.preset == "quick":
            cmd += ["--tiers", "64M,256M,1G", "--duration", "60"]
        rcs["medium_buf"] = run_step("medium_buf", cmd, out_dir / "medium_buf.log", env, args.step_timeout_sec, args.compact)

    if "game_loop" in suites:
        cmd = [
            sys.executable,
            str(SUITES_DIR / "game_loop.py"),
            "--profiles", args.game_loop_profiles,
            "--max-stw-ms", str(suite_stw_ms),
            "--fail-on-anomaly",
            "--out", str(out_dir / "game_loop.json"),
        ]
        if args.game_loop_tiers:
            cmd += ["--tiers", args.game_loop_tiers]
        elif args.preset == "quick":
            cmd += ["--tiers", "16M_playdate_50fps,64M_handheld_120fps,256M_console_120fps", "--duration", "60"]
        rcs["game_loop"] = run_step("game_loop", cmd, out_dir / "game_loop.log", env, args.step_timeout_sec, args.compact)

    if "ceiling" in suites:
        cmd = [
            sys.executable,
            str(SUITES_DIR / "destructive_ceiling.py"),
            "--workloads", args.ceiling_workloads,
            "--stage-sec", str(args.ceiling_stage_sec),
            "--max-stw-ms", str(suite_stw_ms),
            "--max-stw-p99-ms", str(suite_stw_ms),
            "--fail-on-anomaly",
            "--out", str(out_dir / "ceiling.json"),
        ]
        if args.strict_freshness:
            cmd.append("--strict-freshness")
        if args.ceiling_tiers:
            cmd += ["--tiers", args.ceiling_tiers]
        if args.ceiling_allow_short_stage:
            cmd.append("--allow-short-stage")
        if args.preserve_helix_env:
            cmd.append("--preserve-helix-env")
        if args.http4s_helix_bin:
            cmd += ["--http4s-bin", args.http4s_helix_bin]
        if args.old_trigger_ratio > 0.0:
            cmd += ["--old-trigger-ratio", str(args.old_trigger_ratio)]
        rcs["ceiling"] = run_step("ceiling", cmd, out_dir / "ceiling.log", env, args.step_timeout_sec, args.compact)

    summary = summarize_dir(out_dir)
    summary["git_rev"] = git_short_rev()
    summary["rcs"] = rcs
    summary["host_cpu_budget"] = cpu_budget
    summary["quiet_host"] = {"is_quiet": is_quiet, **quiet_details}
    summary["scrubbed_helix_env"] = scrubbed_env
    summary["stw_exempt"] = stw_exempt
    (out_dir / "summary.json").write_text(json.dumps(summary, indent=2))
    print(f"\nSuite summary written to {out_dir / 'summary.json'}")

    prev_sum: dict = {}
    if args.compare:
        prev_dir = Path(args.compare).expanduser().resolve()
        prev_sum = (
            json.loads((prev_dir / "summary.json").read_text())
            if (prev_dir / "summary.json").exists()
            else summarize_dir(prev_dir)
        )
    gate_ok = evaluate_verdict(summary, prev_sum, args.max_stw_ms)
    md = write_summary_markdown(summary, prev_sum, args.max_stw_ms, gate_ok, out_dir)
    if args.compact:
        print("\n" + md)
    else:
        print(f"Compact markdown summary written to {out_dir / 'summary.md'}")

    return 0 if (gate_ok and all(v == 0 for v in rcs.values())) else 1


if __name__ == "__main__":
    sys.exit(main())
