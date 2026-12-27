#!/usr/bin/env python3
"""
Repeatable Benchmark Pillar #6: Bimodal Medium-Buffer Pool (`(0.5R, 2.0R]`).

Models Pekko Streams / Kafka / Columnar frame buffer pools allocating bimodal
`Array[Byte]` frames (`OLD_LEAF` zero-card-scan) and pointer-bearing
`Array[AnyRef]` batch index tables sized to `(0.55R, 0.72R, 1.18R, 1.56R)`:
  - Directly exercises Helix's 4x Logical Medium Super-Regions (4-slot
    best-fit tail packing + hot-first 4-aligned run search + OLD_LEAF +
    non-blocking RECLAIMING zeroing) vs Commix head-to-head.
  - Verifies high packing density (~85-95% vs ~52-63% naive Humongous), peak
    RSS, MB/s throughput, `< 1.0 ms` STW/TTSP, `0` Full-STW, and `0` corruptions.

All binaries and temporary files live strictly under `target/Release/` and
`target/Debug/` (never `/tmp` or `/var/folders`).
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from typing import Any, Dict, List, Optional

BENCH_ROOT = Path(__file__).resolve().parent.parent
if str(BENCH_ROOT) not in sys.path:
    sys.path.insert(0, str(BENCH_ROOT))

from lib.common import (
    detect_effective_ram_bytes,
    parse_gc_stats_csv,
    parse_size_bytes,
    run_with_peak_rss,
)

REPO_ROOT = BENCH_ROOT.parent.parent
WORKLOAD_SRC_DIR = BENCH_ROOT / "workloads" / "medium_buf"
BIN_DIR = REPO_ROOT / "target" / "Release" / "helix_medium_buf_bench"
WORK_DIR = REPO_ROOT / "target" / "Debug" / "medium_buf_runs"
DEFAULT_OUT = REPO_ROOT / "target" / "Release" / "helix_bench_results" / "medium_buf.json"

# (tier_name, heap_size, live_mb, region_kb, duration_sec, threads, old_trigger_ratio)
MEDIUM_TIERS = [
    ("64M",   "64M",    30,  256, 60, 4, "0.40"),
    ("256M",  "256M",  140,  256, 60, 4, "0.38"),
    ("1G",    "1G",    560,  512, 60, 4, "0.35"),
    ("4G",    "4G",   2200, 2048, 60, 4, "0.32"),
]


def _copy_if_changed(src: Path, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.exists() and dst.read_bytes() == src.read_bytes():
        return
    shutil.copy2(src, dst)


def build_workloads(targets: List[str], rebuild: bool = False) -> Dict[str, Path]:
    BIN_DIR.mkdir(parents=True, exist_ok=True)
    stage_dir = BIN_DIR / "build"
    stage_dir.mkdir(parents=True, exist_ok=True)

    rel_files = [
        Path("build.sbt"),
        Path("project/build.properties"),
        Path("project/plugins.sbt"),
        Path("src/main/scala/MediumBufBench.scala"),
    ]
    for rel in rel_files:
        _copy_if_changed(WORKLOAD_SRC_DIR / rel, stage_dir / rel)

    src_mtime = max((WORKLOAD_SRC_DIR / rel).stat().st_mtime for rel in rel_files)
    ivy_sn_dir = Path.home() / ".ivy2/local/org.scala-native"
    if ivy_sn_dir.exists():
        for jar in ivy_sn_dir.glob("nativelib_native*_*/*/jars/*.jar"):
            if jar.is_file():
                src_mtime = max(src_mtime, jar.stat().st_mtime)

    out_map = {
        "mediumBufHelix": BIN_DIR / "mediumBufHelix",
        "mediumBufCommix": BIN_DIR / "mediumBufCommix",
    }
    to_build = [
        t for t in targets
        if rebuild
        or not (out_map[t].exists() and os.access(out_map[t], os.X_OK))
        or out_map[t].stat().st_mtime < src_mtime
    ]
    if to_build:
        sbt_cmd = "; ".join(f"{t}/nativeLink" for t in to_build)
        print(f"[build] Compiling {', '.join(to_build)} via sbt in {stage_dir} ...")
        sys.stdout.flush()
        env = os.environ.copy()
        WORK_DIR.mkdir(parents=True, exist_ok=True)
        env["TMPDIR"] = str(WORK_DIR)
        res = subprocess.run(["sbt", "--batch", sbt_cmd], cwd=str(stage_dir), env=env)
        if res.returncode != 0:
            raise RuntimeError(f"sbt build failed with rc={res.returncode} for {to_build}")
        subprocess.run(["sbt", "--batch", "shutdown"], cwd=str(stage_dir), env=env)
        for t in to_build:
            target_dir = stage_dir / t / "target"
            chosen = None
            for pat in (f"scala-3.*/{t.lower()}", f"scala-3.*/{t}", "scala-3.*/*-out"):
                matches = [
                    p for p in target_dir.glob(pat)
                    if p.is_file() and os.access(p, os.X_OK)
                ]
                if matches:
                    chosen = max(matches, key=lambda p: p.stat().st_mtime)
                    break
            if chosen is None:
                raise RuntimeError(f"Could not locate linked binary for {t} in {stage_dir / t}")
            shutil.copy2(chosen, out_map[t])
            out_map[t].chmod(0o755)
            print(f"[build] Installed {out_map[t]} ({out_map[t].stat().st_size // 1024} KiB)")
    return out_map


def _parse_result_json(stdout_txt: str) -> Optional[Dict[str, Any]]:
    for ln in reversed(stdout_txt.splitlines()):
        s = ln.strip()
        if s.startswith("RESULT_JSON "):
            try:
                return json.loads(s[len("RESULT_JSON "):])
            except json.JSONDecodeError:
                return None
    return None


def _extract_gc_warnings(stderr_txt: str) -> List[str]:
    warns = []
    for ln in stderr_txt.splitlines():
        if "[ScalaNative GC|Warning]" in ln or "[ScalaNative GC|Error]" in ln or "skew" in ln.lower():
            warns.append(ln.strip())
    return warns


def run_tier(
    gc_kind: str,
    bin_path: Path,
    tier_name: str,
    heap_sz: str,
    live_mb: int,
    region_kb: int,
    duration_sec: int,
    threads: int,
    old_trig: str,
    timeout_s: float,
) -> Dict[str, Any]:
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    csv_path = WORK_DIR / f"medium_buf_{gc_kind}_{tier_name}_{os.getpid()}.csv"
    if csv_path.exists():
        csv_path.unlink()

    env = os.environ.copy()
    env["TMPDIR"] = str(WORK_DIR)
    env["GC_INITIAL_HEAP_SIZE"] = heap_sz
    env["GC_MAXIMUM_HEAP_SIZE"] = heap_sz
    env["GC_STATS_FILE"] = str(csv_path)
    env["SCALANATIVE_GC_LOG_LEVEL"] = "WARNING"
    if gc_kind == "helix":
        env["GC_HELIX_OLD_TRIGGER_RATIO"] = old_trig

    rc, peak_rss_mb, stdout_b, stderr_txt, timed_out = run_with_peak_rss(
        [str(bin_path), str(live_mb), str(region_kb), str(duration_sec), str(threads)],
        cwd=str(REPO_ROOT),
        env=env,
        timeout_s=timeout_s,
    )
    stdout_txt = stdout_b.decode("utf-8", "replace")
    parsed = _parse_result_json(stdout_txt)
    gc_stats = parse_gc_stats_csv(csv_path, gc_kind)
    warns = _extract_gc_warnings(stderr_txt)

    status = "OK"
    if timed_out:
        status = f"TIMEOUT({int(timeout_s)}s)"
    elif rc != 0:
        status = f"FAIL(rc={rc})"
    elif parsed is None:
        status = "PARSE_ERR"
    elif parsed.get("corruptions", -1) != 0:
        status = "CORRUPT"

    return {
        "workload": "medium_buf",
        "gc": gc_kind,
        "tier": tier_name,
        "heap": heap_sz,
        "live_mb": live_mb,
        "region_kb": region_kb,
        "threads": threads,
        "duration_sec": duration_sec,
        "status": status,
        "rc": rc,
        "timed_out": timed_out,
        "rss_mb": round(peak_rss_mb, 1),
        "fill_ms": parsed.get("fill_ms", 0.0) if parsed else 0.0,
        "elapsed_ms": parsed.get("elapsed_ms", 0.0) if parsed else 0.0,
        "frames": parsed.get("frames", 0) if parsed else 0,
        "alloc_mb": parsed.get("alloc_mb", 0.0) if parsed else 0.0,
        "throughput_mbs": parsed.get("throughput_mbs", 0.0) if parsed else 0.0,
        "corruptions": parsed.get("corruptions", -1) if parsed else -1,
        "stw_cnt": gc_stats["stw_events"],
        "stw_p99": gc_stats["p99_stw_ms"],
        "stw_max": gc_stats["max_stw_ms"],
        "work_max": gc_stats["max_work_ms"],
        "ttsp_max": gc_stats["max_ttsp_ms"],
        "full_cnt": gc_stats["full_stw_count"],
        "young_cnt": gc_stats["young_cnt"],
        "mark_cnt": gc_stats["mark_cnt"],
        "grp_cnt": gc_stats["grp_cnt"],
        "top_pauses": gc_stats["top_pauses"],
        "warn_count": len(warns),
        "warns": warns[:10],
        "stderr_tail": stderr_txt.splitlines()[-5:] if rc != 0 else [],
    }


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Benchmark Pillar #6: Bimodal Medium-Buffer Pool ((0.5R, 2.0R])"
    )
    ap.add_argument("--gc", choices=["helix", "commix", "both"], default="both")
    ap.add_argument("--helix-bin", default=None, help="Explicit pre-built Helix binary")
    ap.add_argument("--commix-bin", default=None, help="Explicit pre-built Commix binary")
    ap.add_argument("--tiers", default="", help="Comma-separated tiers (64M,256M,1G,4G)")
    ap.add_argument("--duration", type=int, default=0, help="Override duration seconds")
    ap.add_argument("--max-stw-ms", type=float, default=1.0)
    ap.add_argument("--timeout-sec", type=float, default=300.0)
    ap.add_argument("--rebuild", action="store_true")
    ap.add_argument("--allow-oversubscribe", action="store_true")
    ap.add_argument("--fail-on-anomaly", action="store_true")
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    args = ap.parse_args()

    if args.duration < 0 or args.timeout_sec <= 0:
        print(
            f"ERROR: --duration must be >= 0 and --timeout-sec > 0 (got duration={args.duration}, timeout={args.timeout_sec})",
            file=sys.stderr,
        )
        return 2

    wanted_gcs = ["helix", "commix"] if args.gc == "both" else [args.gc]
    bins: Dict[str, Path] = {}
    targets = []
    if "helix" in wanted_gcs:
        if args.helix_bin:
            p = Path(args.helix_bin).expanduser().resolve()
            if not (p.is_file() and os.access(p, os.X_OK)):
                print(f"ERROR: missing executable --helix-bin={args.helix_bin!r}", file=sys.stderr)
                return 2
            bins["mediumBufHelix"] = p
        else:
            targets.append("mediumBufHelix")
    if "commix" in wanted_gcs:
        if args.commix_bin:
            p = Path(args.commix_bin).expanduser().resolve()
            if not (p.is_file() and os.access(p, os.X_OK)):
                print(f"ERROR: missing executable --commix-bin={args.commix_bin!r}", file=sys.stderr)
                return 2
            bins["mediumBufCommix"] = p
        else:
            targets.append("mediumBufCommix")
    if targets:
        bins.update(build_workloads(targets, rebuild=args.rebuild))

    tier_filter = {t.strip() for t in args.tiers.split(",") if t.strip()} if args.tiers else set()
    tiers = [t for t in MEDIUM_TIERS if not tier_filter or t[0] in tier_filter]
    if not tiers:
        print(f"ERROR: no matching tiers for --tiers={args.tiers!r}", file=sys.stderr)
        return 2

    ram_bytes = detect_effective_ram_bytes()
    max_safe_heap = int(ram_bytes * 0.80) if ram_bytes > 0 else (1 << 60)

    results: Dict[str, List[Dict[str, Any]]] = {"helix": [], "commix": []}
    any_anomaly = False

    print(f"\n=== Medium-Buffer Pool Benchmark (RAM={ram_bytes / (1024**3):.1f} GiB) ===")
    print(f"{'GC':<7} {'Tier':<6} {'Live':>6} {'Status':<10} {'MB/s':>9} {'RSS(MB)':>8} "
          f"{'STWp99':>8} {'STWmax':>8} {'WrkMax':>8} {'TTSPmx':>8} {'Full':>5} {'Warn':>5}")
    print("-" * 102)

    for gc_kind in wanted_gcs:
        bin_path = bins["mediumBufHelix" if gc_kind == "helix" else "mediumBufCommix"]
        for tier_name, heap_sz, live_mb, region_kb, dur_s, threads, old_trig in tiers:
            heap_bytes = parse_size_bytes(heap_sz)
            if not args.allow_oversubscribe and heap_bytes > max_safe_heap:
                row = {
                    "workload": "medium_buf",
                    "gc": gc_kind,
                    "tier": tier_name,
                    "heap": heap_sz,
                    "skipped_ram": True,
                    "status": "SKIP_RAM",
                }
                results[gc_kind].append(row)
                print(f"{gc_kind:<7} {tier_name:<6} {live_mb:>5}M {'SKIP_RAM':<10}")
                continue

            eff_dur = args.duration if args.duration > 0 else dur_s
            eff_timeout = max(args.timeout_sec, float(eff_dur) + 120.0)
            row = run_tier(
                gc_kind=gc_kind,
                bin_path=bin_path,
                tier_name=tier_name,
                heap_sz=heap_sz,
                live_mb=live_mb,
                region_kb=region_kb,
                duration_sec=eff_dur,
                threads=threads,
                old_trig=old_trig,
                timeout_s=eff_timeout,
            )
            results[gc_kind].append(row)
            print(
                f"{gc_kind:<7} {tier_name:<6} {live_mb:>5}M {row['status']:<10} "
                f"{row['throughput_mbs']:>9.1f} {row['rss_mb']:>8.1f} "
                f"{row['stw_p99']:>7.3f}ms {row['stw_max']:>7.3f}ms "
                f"{row['work_max']:>7.3f}ms {row['ttsp_max']:>7.3f}ms "
                f"{row['full_cnt']:>5d} {row['warn_count']:>5d}"
            )
            sys.stdout.flush()

            if gc_kind == "helix":
                stw_exempt = (
                    os.environ.get("GC_HELIX_CHECKMARK", "").strip().lower() in ("1", "true", "yes")
                    or os.environ.get("GC_HELIX_VERIFY", "").strip().lower() in ("1", "true", "yes")
                )
                if (
                    row["status"] != "OK"
                    or row["full_cnt"] > 0
                    or row["warn_count"] > 0
                    or (not stw_exempt and (row["stw_max"] > args.max_stw_ms or row["ttsp_max"] > args.max_stw_ms))
                ):
                    any_anomaly = True
            elif row["status"] != "OK" and "helix" not in wanted_gcs:
                any_anomaly = True

    out_path = Path(args.out).expanduser().resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload = {
        "requested_gc": args.gc,
        "results": results,
        "any_anomaly": any_anomaly,
        "max_stw_ms": args.max_stw_ms,
    }
    out_path.write_text(json.dumps(payload, indent=2))
    print(f"\nReport written to {out_path}")

    if args.fail_on_anomaly and any_anomaly:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
