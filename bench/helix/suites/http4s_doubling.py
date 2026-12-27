#!/usr/bin/env python3
"""
Repeatable Full Doubling-Ladder http4s Sweep (16M -> 12G).

Runs Helix and/or Commix across power-of-2 heap tiers (16M..12G, bounded to
85% of effective host/container RAM unless `--allow-oversubscribe`) with:
  - disk-backed stdout/stderr + dual READY / non-blocking TCP readiness probe
    (immune to stdio full-buffering hangs)
  - strict load and shutdown timeouts with guaranteed process/FD cleanup
  - accurate raw GC_STATS_FILE CSV parsing for both Helix and Commix
  - Top-5 STW pause forensics (total, work, TTSP, phase) & JSON output
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.request

BENCH_ROOT = Path(__file__).resolve().parent.parent
if str(BENCH_ROOT) not in sys.path:
    sys.path.insert(0, str(BENCH_ROOT))

from lib.common import (
    detect_effective_ram_bytes,
    parse_gc_stats_csv,
    parse_size_bytes,
    pick_free_port,
    sample_rss_mb,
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


def run_tier(gc_kind, srv_bin, load_bin, work_dir, heap_sz, cache_sz, dur, old_trig):
    port = pick_free_port()
    wd = Path(work_dir)
    csv_path = wd / f"doubling_{gc_kind}_{heap_sz}.csv"
    stdout_path = wd / f"doubling_{gc_kind}_{heap_sz}.stdout.log"
    stderr_path = wd / f"doubling_{gc_kind}_{heap_sz}.stderr.log"
    for p in (csv_path, stdout_path, stderr_path):
        if p.exists():
            p.unlink()

    env = os.environ.copy()
    env["TMPDIR"] = str(work_dir)
    env["GC_INITIAL_HEAP_SIZE"] = heap_sz
    env["GC_MAXIMUM_HEAP_SIZE"] = heap_sz
    if gc_kind == "helix":
        env["GC_HELIX_OLD_TRIGGER_RATIO"] = old_trig
    env["GC_STATS_FILE"] = str(csv_path)
    env["SCALANATIVE_GC_LOG_LEVEL"] = "WARNING"

    metrics = {
        "gc": gc_kind,
        "tier": heap_sz,
        "sessions": cache_sz,
        "json_rps": 0,
        "svc32_rps": 0,
        "svc64_rps": 0,
        "svc64_p99": 0.0,
        "errors": 0,
        "rss_mb": 0.0,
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
        "top_pauses": [],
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
                for key, path, conns, d, warm in [
                    ("json", "/json", 32, 5, 1),
                    ("svc32", "/service", 32, dur, 1),
                    ("svc64", "/service", 64, dur, 1),
                ]:
                    try:
                        out = subprocess.check_output(
                            [load_bin, "127.0.0.1", str(port), path, str(conns), str(d), str(warm)],
                            text=True,
                            stderr=subprocess.STDOUT,
                            timeout=d + warm + 30,
                        )
                    except subprocess.TimeoutExpired:
                        metrics["status"] = f"LOAD_TIMEOUT({key})"
                        metrics["errors"] += 1
                        break
                    except subprocess.CalledProcessError as e:
                        metrics["status"] = f"LOAD_FAIL({key},rc={e.returncode})"
                        metrics["errors"] += 1
                        break
                    m_rps = re.search(r"RPS=(\d+)", out)
                    m_err = re.search(r"err=(\d+)", out)
                    m_p99 = re.search(r"p99=([0-9.]+)", out)
                    if m_err:
                        metrics["errors"] += int(m_err.group(1))
                    if key == "json" and m_rps:
                        metrics["json_rps"] = int(m_rps.group(1))
                    elif key == "svc32" and m_rps:
                        metrics["svc32_rps"] = int(m_rps.group(1))
                    elif key == "svc64":
                        if m_rps:
                            metrics["svc64_rps"] = int(m_rps.group(1))
                        if m_p99:
                            metrics["svc64_p99"] = float(m_p99.group(1))

                if proc.poll() is None:
                    metrics["rss_mb"] = round(sample_rss_mb(proc.pid), 2)
                    try:
                        with urllib.request.urlopen(
                            f"http://127.0.0.1:{port}/shutdown", timeout=10
                        ) as resp:
                            resp.read()
                    except Exception as e:
                        if metrics["status"] == "OK":
                            metrics["status"] = f"SHUTDOWN_ERR({e})"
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
    metrics["top_pauses"] = gc["top_pauses"]
    warns = [
        l for l in err.splitlines()
        if "Warning" in l or "Error" in l or "abort" in l.lower()
    ]
    metrics["warn_count"] = len(warns)
    metrics["warns"] = warns[:10]
    return metrics


def run_suite(gc_kind, srv_bin, load_bin, work_dir, tiers, max_stw_ms, ram_limit_bytes, allow_oversubscribe):
    print(f"\n=== {gc_kind.upper()} Full Doubling-Ladder Sweep ({tiers[0][0]} -> {tiers[-1][0]}) ===")
    print(f"Binary: {srv_bin}")
    print(
        f"{'Tier':<5} | {'/json32':>8} | {'/svc32':>8} | {'/svc64':>8} | {'p99ms':>6} | "
        f"{'STW#':>5} | {'STWp99':>7} | {'STWmax':>7} | {'WrkMax':>7} | {'TTSPmx':>7} | {'Full':>4} | {'Warn':>4} | {'RSS(MB)':>7} | Status"
    )
    print("-" * 126)
    sys.stdout.flush()

    results = []
    for heap_sz, cache_sz, dur, old_trig in tiers:
        if not allow_oversubscribe and parse_size_bytes(heap_sz) > ram_limit_bytes:
            m = {
                "gc": gc_kind,
                "tier": heap_sz,
                "sessions": cache_sz,
                "json_rps": 0,
                "svc32_rps": 0,
                "svc64_rps": 0,
                "svc64_p99": 0.0,
                "errors": 0,
                "rss_mb": 0.0,
                "stw_cnt": 0,
                "stw_p99": 0.0,
                "stw_max": 0.0,
                "work_max": 0.0,
                "ttsp_max": 0.0,
                "full_cnt": 0,
                "warn_count": 0,
                "warns": [],
                "skipped_ram": True,
                "status": "SKIP_RAM",
            }
            results.append(m)
            print(
                f"{heap_sz:<5} | {'SKIP':>8} | {'SKIP':>8} | {'SKIP':>8} | {'---':>6} | "
                f"{'0':>5} | {'---':>7} | {'---':>7} | {'---':>7} | {'---':>7} | {'0':>4} | {'0':>4} | {'---':>7} | SKIP_RAM"
            )
            continue

        m = run_tier(gc_kind, srv_bin, load_bin, work_dir, heap_sz, cache_sz, dur, old_trig)
        if m["status"] == "OK":
            bad_parts = []
            if m["errors"] > 0:
                bad_parts.append(f"ERR({m['errors']})")
            if gc_kind == "helix" and m["full_cnt"] > 0:
                bad_parts.append(f"FULL({m['full_cnt']})")
            if gc_kind == "helix" and m["stw_max"] > max_stw_ms:
                bad_parts.append(f"STW>{max_stw_ms:g}ms")
            if bad_parts:
                m["status"] = ",".join(bad_parts)
        results.append(m)
        print(
            f"{m['tier']:<5} | {m['json_rps']:8d} | {m['svc32_rps']:8d} | {m['svc64_rps']:8d} | "
            f"{m['svc64_p99']:6.2f} | {m['stw_cnt']:5d} | {m['stw_p99']:7.3f} | {m['stw_max']:7.3f} | "
            f"{m['work_max']:7.3f} | {m['ttsp_max']:7.3f} | {m['full_cnt']:4d} | {m['warn_count']:4d} | {m['rss_mb']:7.1f} | {m['status']}"
        )
        for w in m["warns"][:5]:
            print(f"    ! [{m['tier']}] {w}")
        sys.stdout.flush()

    print("-" * 126)
    executed = [r for r in results if not r.get("skipped_ram")]
    bad = [
        r for r in executed
        if r["status"] != "OK" or r["errors"] > 0 or (gc_kind == "helix" and r["full_cnt"] > 0)
    ]
    warn_total = sum(r["warn_count"] for r in executed)
    print(f"Summary ({gc_kind}): {len(executed) - len(bad)}/{len(executed)} clean (0 Full STW, 0 load errors, STW <= {max_stw_ms:g}ms), total warnings={warn_total}")
    return results


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Repeatable http4s 16M..12G doubling-ladder sweep for Helix vs Commix"
    )
    ap.add_argument("--gc", choices=["helix", "commix", "both"], default="helix")
    ap.add_argument("--helix-bin", default=None)
    ap.add_argument("--commix-bin", default=None)
    ap.add_argument("--load-bin", default=None)
    ap.add_argument("--work-dir", default=str(DEFAULT_WORK_DIR))
    ap.add_argument("--tiers", default="", help="Comma-separated subset, e.g. 16M,32M,128M,4G,12G")
    ap.add_argument("--duration", type=int, default=0, help="Override per-phase service duration seconds (0 = tier default 60s)")
    ap.add_argument("--max-stw-ms", type=float, default=1.0)
    ap.add_argument("--allow-oversubscribe", action="store_true", help="Allow tiers exceeding 85% of effective RAM")
    ap.add_argument("--fail-on-anomaly", action="store_true")
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    args = ap.parse_args()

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
    load_bin = _resolve_bin(args.load_bin, "HTTP_LOAD_BIN", [DEFAULT_LOAD_BIN])

    if not (os.path.exists(load_bin) and os.access(load_bin, os.X_OK)):
        print(f"ERROR: missing executable load generator: {load_bin}", file=sys.stderr)
        return 2
    if args.gc in ("helix", "both") and not (os.path.exists(helix_bin) and os.access(helix_bin, os.X_OK)):
        print(f"ERROR: missing executable helix server: {helix_bin}", file=sys.stderr)
        return 2
    if args.gc in ("commix", "both") and not (os.path.exists(commix_bin) and os.access(commix_bin, os.X_OK)):
        print(f"ERROR: missing executable commix server: {commix_bin}", file=sys.stderr)
        return 2

    if args.duration < 0:
        print(f"ERROR: --duration must be >= 0 (got {args.duration})", file=sys.stderr)
        return 2

    os.makedirs(args.work_dir, exist_ok=True)
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)

    tiers = TIERS
    if args.tiers:
        want = {t.strip() for t in args.tiers.split(",") if t.strip()}
        tiers = [t for t in TIERS if t[0] in want]
        if not tiers:
            print(f"ERROR: no tiers matched '{args.tiers}'", file=sys.stderr)
            return 2
    if args.duration > 0:
        tiers = [(h, s, args.duration, r) for (h, s, _, r) in tiers]

    ram_bytes = detect_effective_ram_bytes()
    ram_limit_bytes = int(ram_bytes * 0.85)

    res = {}
    if args.gc in ("helix", "both"):
        res["helix"] = run_suite(
            "helix", helix_bin, load_bin, args.work_dir, tiers,
            args.max_stw_ms, ram_limit_bytes, args.allow_oversubscribe,
        )
    if args.gc in ("commix", "both"):
        res["commix"] = run_suite(
            "commix", commix_bin, load_bin, args.work_dir, tiers,
            args.max_stw_ms, ram_limit_bytes, args.allow_oversubscribe,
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
            print(
                f"{h['tier']:<5} | {jr:8.2f}x | {s32:8.2f}x | {s64:8.2f}x | "
                f"{h['svc64_p99']:6.2f} vs {c['svc64_p99']:6.2f} | "
                f"{h['stw_max']:7.3f} vs {c['stw_max']:7.3f}ms | "
                f"{h['rss_mb']:6.0f} vs {c['rss_mb']:6.0f}MB"
            )

    report = {
        "helix_bin": helix_bin if "helix" in res else None,
        "commix_bin": commix_bin if "commix" in res else None,
        "effective_ram_gb": round(ram_bytes / (1024 ** 3), 2),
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
                r["status"] != "OK" or r["errors"] > 0 or r["full_cnt"] > 0
                for r in executed
            ):
                return 1
            if gc_k == "commix" and any(r["status"] != "OK" or r["errors"] > 0 for r in executed):
                return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
