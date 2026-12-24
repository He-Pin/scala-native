#!/usr/bin/env python3
"""
Unified Repeatable Helix GC Benchmark, Doubling-Ladder, Stress & Fuzz Suite.

See `bench/helix/BENCHMARK.md` for full documentation and examples.

Orchestrates the 4 specialized Helix GC validation harnesses under
`bench/helix/suites/` with process-group isolation (zero orphaned multi-GB
servers on Ctrl-C or timeout), per-step wall-clock watchdogs, and strict
red-line / baseline regression gates:
  1. sjsonnet (`suites/sjsonnet.py`): 12-case suite + 16M..12G ladder
  2. http4s   (`suites/http4s_doubling.py`): 16M..12G doubling sweep
  3. stress   (`suites/stress.py`): HTTP/2 gRPC + scalafmt --test
  4. fuzz     (`suites/fuzz.py`): deterministic randomized GC param fuzzing
  5. actor_vt (`suites/actor_vt.py`): Pekko-style 1M..12M actors + delimcc VTs

All artifacts (JSON reports + raw logs + summary.json) are stored under
`target/Release/helix_bench_results/<tag>/` (never in system temp directories).
"""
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
SUITES_DIR = BENCH_ROOT / "suites"
REPO_ROOT = BENCH_ROOT.parent.parent
RESULTS_ROOT = REPO_ROOT / "target" / "Release" / "helix_bench_results"
TMP_DIR = REPO_ROOT / "target" / "Debug"
VALID_SUITES = ("sjsonnet", "http4s", "grpc", "scalafmt", "fuzz", "actor_vt")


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


def run_step(name: str, cmd: list, log_path: Path, env: dict, timeout_sec: float) -> int:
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
                    sys.stdout.write(ln)
                    lf.write(ln)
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
    print(f"==================== [{name}] rc={rc}{' (TIMEOUT)' if timed_out else ''} ====================")
    return rc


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
        grpc_stw = max(
            (
                e["results"]["helix"]["summary"]["stw_max_ms_worst"]
                for e in d.get("grpc", [])
                if "helix" in e.get("results", {})
            ),
            default=0.0,
        )
        sfmt_stw = max(
            (
                e["results"]["helix"]["stw_max_ms_worst"]
                for e in d.get("scalafmt", [])
                if "helix" in e.get("results", {})
            ),
            default=0.0,
        )
        summary["stress"] = {
            "grpc_cases": len(d.get("grpc", [])),
            "scalafmt_cases": len(d.get("scalafmt", [])),
            "grpc_max_stw_ms": grpc_stw,
            "scalafmt_max_stw_ms": sfmt_stw,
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
    return summary


def evaluate_verdict(cur: dict, prev: dict, max_stw_ms: float) -> bool:
    print("\n================ BENCHMARK GATE VERDICT ================")
    passed = True
    checkmark_exempt = os.environ.get("GC_HELIX_CHECKMARK", "") in ("1", "true", "TRUE", "yes") or os.environ.get("GC_HELIX_VERIFY", "") in ("1", "true", "TRUE", "yes")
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

    stw_label = "exempt (CHECKMARK/VERIFY)" if checkmark_exempt else f"<= {max_stw_ms:g}ms"
    print(f"  GATE VERDICT (STW {stw_label}, 0 Full GC, 0 errors): {'PASS' if passed else 'FAIL'}")
    print("========================================================")
    return passed


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Unified Repeatable Helix GC Benchmark, Doubling-Ladder, Stress & Fuzz Suite"
    )
    ap.add_argument(
        "--preset",
        choices=["quick", "standard", "full"],
        default="standard",
        help="quick: fast subset; standard: sjsonnet+http4s+scalafmt+grpc; full: standard+fuzz",
    )
    ap.add_argument(
        "--suites",
        default="",
        help="Comma-separated override from: sjsonnet,http4s,scalafmt,grpc,fuzz,actor_vt",
    )
    ap.add_argument("--tag", default=f"run_{git_short_rev()}_{int(time.time())}")
    ap.add_argument("--out-root", default=str(RESULTS_ROOT))
    ap.add_argument("--compare", default="", help="Previous result dir to compare against")
    ap.add_argument("--max-stw-ms", type=float, default=1.0)
    ap.add_argument("--step-timeout-sec", type=float, default=3600.0, help="Hard wall-clock watchdog per suite step")
    ap.add_argument("--sjsonnet-helix-bin", default=None)
    ap.add_argument("--sjsonnet-commix-bin", default=None)
    ap.add_argument("--http4s-helix-bin", default=None)
    ap.add_argument("--http4s-commix-bin", default=None)
    ap.add_argument("--http4s-gc", choices=["helix", "commix", "both"], default="helix")
    ap.add_argument("--http4s-tiers", default="")
    ap.add_argument("--sjsonnet-tiers", default="")
    ap.add_argument("--actor-vt-gc", choices=["helix", "commix", "both"], default="helix")
    ap.add_argument("--actor-tiers", default="")
    ap.add_argument("--vt-tiers", default="")
    ap.add_argument("--fuzz-trials", type=int, default=8)
    ap.add_argument("--fuzz-seed", type=int, default=42)
    args = ap.parse_args()

    if args.step_timeout_sec <= 0:
        print("ERROR: --step-timeout-sec must be > 0", file=sys.stderr)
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
        suites = ["sjsonnet", "http4s", "scalafmt"]
    elif args.preset == "full":
        suites = ["sjsonnet", "http4s", "grpc", "scalafmt", "actor_vt", "fuzz"]
    else:
        suites = ["sjsonnet", "http4s", "grpc", "scalafmt"]

    out_dir = Path(args.out_root).expanduser().resolve() / args.tag
    out_dir.mkdir(parents=True, exist_ok=True)
    TMP_DIR.mkdir(parents=True, exist_ok=True)

    env = os.environ.copy()
    env["TMPDIR"] = str(TMP_DIR)
    enable_checkmark = env.get("GC_HELIX_CHECKMARK", "") in ("1", "true", "TRUE", "yes")
    enable_verify = env.get("GC_HELIX_VERIFY", "") in ("1", "true", "TRUE", "yes")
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
        rcs["sjsonnet"] = run_step("sjsonnet", cmd, out_dir / "sjsonnet.log", env, args.step_timeout_sec)

    if "http4s" in suites:
        cmd = [
            sys.executable,
            str(SUITES_DIR / "http4s_doubling.py"),
            "--gc", args.http4s_gc,
            "--max-stw-ms", str(suite_stw_ms),
            "--fail-on-anomaly",
            "--out", str(out_dir / "http4s.json"),
        ]
        if args.http4s_helix_bin:
            cmd += ["--helix-bin", args.http4s_helix_bin]
        if args.http4s_commix_bin:
            cmd += ["--commix-bin", args.http4s_commix_bin]
        if args.http4s_tiers:
            cmd += ["--tiers", args.http4s_tiers]
        elif args.preset == "quick":
            cmd += ["--tiers", "16M,32M,64M,128M,4G,12G"]
        rcs["http4s"] = run_step("http4s", cmd, out_dir / "http4s.log", env, args.step_timeout_sec)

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
        if args.preset == "quick":
            cmd += ["--rounds", "1", "--warmup", "3", "--duration", "8", "--gcs", "helix"]
        rcs["stress"] = run_step("stress", cmd, out_dir / "stress.log", env, args.step_timeout_sec)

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
        rcs["fuzz"] = run_step("fuzz", cmd, out_dir / "fuzz.log", env, args.step_timeout_sec)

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
            cmd += ["--duration", "4"]
        rcs["actor_vt"] = run_step("actor_vt", cmd, out_dir / "actor_vt.log", env, args.step_timeout_sec)

    summary = summarize_dir(out_dir)
    summary["git_rev"] = git_short_rev()
    summary["rcs"] = rcs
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

    return 0 if (gate_ok and all(v == 0 for v in rcs.values())) else 1


if __name__ == "__main__":
    sys.exit(main())
