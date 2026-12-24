#!/usr/bin/env python3
"""
Repeatable Benchmark Pillar #5: Pekko-Style Million-Actor & Virtual-Thread Suite.

Runs TWO strictly separate sub-benchmark processes (never stacking both live
sets inside one process, avoiding macOS memory-compressor/swap TTSP distortion):

  1. `actor_pingpong`: Clean-room Scala 3 Pekko-style Million-Actor Ping-Pong
     (lock-free MPSC AbstractNodeQueue mailbox + throughput=5 batching +
     90% cold Old-gen fleet / 10% hot rotating ping-pong tokens):
     linear `1M actors / GiB` scaling (`64M -> 64k` .. `256M_tight -> 1M` ..
     `1G -> 1M` .. `4G -> 4M` .. `8G -> 8M` .. `12G -> 12M` actors).
  2. `vt_pingpong`: Real `delimcc_oneshot` Parked Virtual-Thread Ping-Pong
     (`Thread.startVirtualThread` + `LockSupport.park/unpark` + periodic SATB
     dormant-VT unpark storms + stack-exclusive anchor soundness checks),
     automatically capping total off-heap OS stack RSS to physical RAM limits.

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
import time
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
WORKLOAD_SRC_DIR = BENCH_ROOT / "workloads" / "actor_vt"
BIN_DIR = REPO_ROOT / "target" / "Release" / "helix_actor_vt_bench"
WORK_DIR = REPO_ROOT / "target" / "Debug" / "actor_vt_runs"
DEFAULT_OUT = REPO_ROOT / "target" / "Release" / "helix_bench_results" / "actor_vt.json"

# (tier_name, heap_size, num_actors, duration_sec, old_trigger_ratio)
ACTOR_TIERS = [
    ("64M",        "64M",      64_000, 6, "0.40"),
    ("256M",       "256M",    256_000, 6, "0.38"),
    ("256M_tight", "256M",  1_000_000, 6, "0.35"),
    ("1G",         "1G",    1_000_000, 8, "0.35"),
    ("4G",         "4G",    4_000_000, 8, "0.32"),
    ("8G",         "8G",    8_000_000, 8, "0.28"),
    ("12G",        "12G",  12_000_000, 8, "0.22"),
]

# (tier_name, max_heap_size, init_heap_size, num_vts, active_pairs, duration_sec, old_trigger_ratio)
VT_TIERS = [
    ("64M",  "64M",  "64M",    1_000,  64, 6, "0.40"),
    ("256M", "256M", "256M",   4_000, 128, 6, "0.38"),
    ("1G",   "1G",   "512M",  16_000, 128, 6, "0.35"),
    ("4G",   "4G",   "1G",    50_000, 256, 8, "0.32"),
    ("8G",   "8G",   "1G",   100_000, 256, 8, "0.28"),
    ("12G",  "12G",  "1G",   150_000, 256, 8, "0.22"),
]


def _page_size_bytes() -> int:
    try:
        return int(os.sysconf("SC_PAGESIZE"))
    except Exception:
        return 16384 if sys.platform == "darwin" else 4096


def _resolve_bin(cli_val: Optional[str], env_key: str, default_path: Path) -> Path:
    if cli_val:
        return Path(cli_val).expanduser().resolve()
    env_val = os.environ.get(env_key)
    if env_val:
        return Path(env_val).expanduser().resolve()
    return default_path.resolve()


def _copy_if_changed(src: Path, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.exists() and dst.read_bytes() == src.read_bytes():
        return
    shutil.copy2(src, dst)


def build_workloads(
    targets: List[str],
    rebuild: bool = False,
) -> Dict[str, Path]:
    """Stage Scala 3 workload sources under target/Release and compile via sbt."""
    BIN_DIR.mkdir(parents=True, exist_ok=True)
    stage_dir = BIN_DIR / "build"
    stage_dir.mkdir(parents=True, exist_ok=True)

    # Mirror clean in-repo sources into staging build directory so bench/helix stays clean.
    rel_files = [
        Path("build.sbt"),
        Path("project/build.properties"),
        Path("project/plugins.sbt"),
        Path("actor/src/main/scala/ActorPingPong.scala"),
        Path("vt/src/main/scala/VtPingPong.scala"),
    ]
    for rel in rel_files:
        _copy_if_changed(WORKLOAD_SRC_DIR / rel, stage_dir / rel)

    src_mtime = max((WORKLOAD_SRC_DIR / rel).stat().st_mtime for rel in rel_files)
    # Also fold local Ivy nativelib snapshot JAR mtime (globbed across versions)
    # so GC runtime edits published via `nativelib3/publishLocal` always trigger relink.
    ivy_sn_dir = Path.home() / ".ivy2/local/org.scala-native"
    if ivy_sn_dir.exists():
        for jar in ivy_sn_dir.glob("nativelib_native*_*/*/jars/*.jar"):
            if jar.is_file():
                src_mtime = max(src_mtime, jar.stat().st_mtime)

    out_map = {
        "actorHelix": BIN_DIR / "actorPingPongHelix",
        "actorCommix": BIN_DIR / "actorPingPongCommix",
        "vtHelix": BIN_DIR / "vtPingPongHelix",
        "vtCommix": BIN_DIR / "vtPingPongCommix",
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
        res = subprocess.run(
            ["sbt", "--batch", sbt_cmd],
            cwd=str(stage_dir),
            env=env,
        )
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


def run_actor_tier(
    gc_kind: str,
    bin_path: Path,
    tier_name: str,
    heap_sz: str,
    num_actors: int,
    duration_sec: int,
    old_trig: str,
    timeout_s: float,
) -> Dict[str, Any]:
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    csv_path = WORK_DIR / f"actor_{gc_kind}_{tier_name}.csv"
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
        [str(bin_path), str(num_actors), str(duration_sec)],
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
    elif parsed.get("corruptions", 0) != 0 or parsed.get("verified_actors", 0) != num_actors:
        status = "CORRUPT"

    return {
        "workload": "actor_pingpong",
        "gc": gc_kind,
        "tier": tier_name,
        "heap": heap_sz,
        "actors": num_actors,
        "duration_sec": duration_sec,
        "status": status,
        "rc": rc,
        "timed_out": timed_out,
        "rss_mb": round(peak_rss_mb, 1),
        "spawn_ms": parsed.get("spawn_ms", 0.0) if parsed else 0.0,
        "elapsed_ms": parsed.get("elapsed_ms", 0.0) if parsed else 0.0,
        "total_msgs": parsed.get("total_msgs", 0) if parsed else 0,
        "msgs_per_sec": parsed.get("msgs_per_sec", 0.0) if parsed else 0.0,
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


def run_vt_tier(
    gc_kind: str,
    bin_path: Path,
    tier_name: str,
    max_heap: str,
    init_heap: str,
    num_vts: int,
    active_pairs: int,
    duration_sec: int,
    old_trig: str,
    timeout_s: float,
) -> Dict[str, Any]:
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    csv_path = WORK_DIR / f"vt_{gc_kind}_{tier_name}.csv"
    if csv_path.exists():
        csv_path.unlink()

    env = os.environ.copy()
    env["TMPDIR"] = str(WORK_DIR)
    env["GC_INITIAL_HEAP_SIZE"] = init_heap
    env["GC_MAXIMUM_HEAP_SIZE"] = max_heap
    env["GC_STATS_FILE"] = str(csv_path)
    env["SCALANATIVE_GC_LOG_LEVEL"] = "WARNING"
    if gc_kind == "helix":
        env["GC_HELIX_OLD_TRIGGER_RATIO"] = old_trig

    rc, peak_rss_mb, stdout_b, stderr_txt, timed_out = run_with_peak_rss(
        [str(bin_path), str(num_vts), str(duration_sec), str(active_pairs)],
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
    elif parsed.get("corruptions", 0) != 0:
        status = "CORRUPT"

    return {
        "workload": "vt_pingpong",
        "gc": gc_kind,
        "tier": tier_name,
        "heap": max_heap,
        "init_heap": init_heap,
        "vts": num_vts,
        "active_pairs": active_pairs,
        "duration_sec": duration_sec,
        "status": status,
        "rc": rc,
        "timed_out": timed_out,
        "rss_mb": round(peak_rss_mb, 1),
        "spawn_ms": parsed.get("spawn_ms", 0.0) if parsed else 0.0,
        "elapsed_ms": parsed.get("elapsed_ms", 0.0) if parsed else 0.0,
        "total_msgs": parsed.get("total_msgs", 0) if parsed else 0,
        "msgs_per_sec": parsed.get("msgs_per_sec", 0.0) if parsed else 0.0,
        "dormant_wakes": parsed.get("dormant_wakes", 0) if parsed else 0,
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
        description="Benchmark Pillar #5: Pekko-Style Million-Actor & delimcc Virtual-Thread Suite"
    )
    ap.add_argument("--mode", choices=["both", "actor", "vt"], default="both")
    ap.add_argument("--gc", choices=["helix", "commix", "both"], default="both")
    ap.add_argument("--actor-tiers", default="", help="Comma-separated tier names (e.g. 64M,256M,256M_tight,1G,4G,8G,12G)")
    ap.add_argument("--vt-tiers", default="", help="Comma-separated tier names (e.g. 64M,256M,1G,4G,8G,12G)")
    ap.add_argument("--duration", type=int, default=0, help="Override measurement duration seconds for all tiers")
    ap.add_argument("--max-stw-ms", type=float, default=1.0)
    ap.add_argument("--timeout-sec", type=float, default=240.0)
    ap.add_argument("--build", action="store_true", help="Ensure managed binaries are built (auto-enabled for missing/stale defaults)")
    ap.add_argument("--rebuild", action="store_true", help="Force rebuild binaries via sbt")
    ap.add_argument("--allow-oversubscribe", action="store_true")
    ap.add_argument("--fail-on-anomaly", action="store_true")
    ap.add_argument("--actor-helix-bin", default=None)
    ap.add_argument("--actor-commix-bin", default=None)
    ap.add_argument("--vt-helix-bin", default=None)
    ap.add_argument("--vt-commix-bin", default=None)
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    args = ap.parse_args()

    gcs = ["helix", "commix"] if args.gc == "both" else [args.gc]
    run_actor = args.mode in ("both", "actor")
    run_vt = args.mode in ("both", "vt")

    actor_bins = {
        "helix": _resolve_bin(args.actor_helix_bin, "HELIX_ACTOR_BIN", BIN_DIR / "actorPingPongHelix"),
        "commix": _resolve_bin(args.actor_commix_bin, "COMMIX_ACTOR_BIN", BIN_DIR / "actorPingPongCommix"),
    }
    vt_bins = {
        "helix": _resolve_bin(args.vt_helix_bin, "HELIX_VT_BIN", BIN_DIR / "vtPingPongHelix"),
        "commix": _resolve_bin(args.vt_commix_bin, "COMMIX_VT_BIN", BIN_DIR / "vtPingPongCommix"),
    }

    valid_actor_tiers = {t[0] for t in ACTOR_TIERS}
    valid_vt_tiers = {t[0] for t in VT_TIERS}
    actor_filter = {t.strip() for t in args.actor_tiers.split(",") if t.strip()} if args.actor_tiers else None
    vt_filter = {t.strip() for t in args.vt_tiers.split(",") if t.strip()} if args.vt_tiers else None
    if actor_filter is not None and not actor_filter.issubset(valid_actor_tiers):
        bad = sorted(actor_filter - valid_actor_tiers)
        print(f"ERROR: unknown --actor-tiers {bad}; valid={sorted(valid_actor_tiers)}", file=sys.stderr)
        return 2
    if vt_filter is not None and not vt_filter.issubset(valid_vt_tiers):
        bad = sorted(vt_filter - valid_vt_tiers)
        print(f"ERROR: unknown --vt-tiers {bad}; valid={sorted(valid_vt_tiers)}", file=sys.stderr)
        return 2

    needed_targets: List[str] = []
    if run_actor:
        if "helix" in gcs and not args.actor_helix_bin and not os.environ.get("HELIX_ACTOR_BIN"):
            needed_targets.append("actorHelix")
        if "commix" in gcs and not args.actor_commix_bin and not os.environ.get("COMMIX_ACTOR_BIN"):
            needed_targets.append("actorCommix")
    if run_vt:
        if "helix" in gcs and not args.vt_helix_bin and not os.environ.get("HELIX_VT_BIN"):
            needed_targets.append("vtHelix")
        if "commix" in gcs and not args.vt_commix_bin and not os.environ.get("COMMIX_VT_BIN"):
            needed_targets.append("vtCommix")

    if needed_targets:
        build_workloads(needed_targets, rebuild=args.rebuild)
    elif args.build or args.rebuild:
        print("[build] All target binaries supplied explicitly via CLI/env; skipping sbt build.")

    # Validate every required binary upfront (catching bad explicit --*-bin / env paths).
    bad_bins = [
        (kind, g, p)
        for kind, g, p in (
            ([("actor", g, actor_bins[g]) for g in gcs] if run_actor else []) +
            ([("vt", g, vt_bins[g]) for g in gcs] if run_vt else [])
        )
        if not (p.exists() and os.access(p, os.X_OK))
    ]
    if bad_bins:
        for kind, g, p in bad_bins:
            print(f"ERROR: missing or non-executable {kind}/{g} binary: {p}", file=sys.stderr)
        return 2

    eff_ram = detect_effective_ram_bytes()
    ram_limit = int(eff_ram * 0.85)
    page_sz = _page_size_bytes()
    per_vt_stack_est = max(2 * page_sz, 32768)
    max_safe_vts = max(512, int((eff_ram * 0.55) // per_vt_stack_est))

    print(
        f"=== Helix Benchmark Pillar #5 (actor_vt) | RAM={eff_ram / (1024**3):.1f}GiB "
        f"| page={page_sz // 1024}KiB | maxSafeVTs={max_safe_vts:,} | GCs={','.join(gcs)} ==="
    )

    actor_results: Dict[str, List[Dict[str, Any]]] = {g: [] for g in gcs}
    vt_results: Dict[str, List[Dict[str, Any]]] = {g: [] for g in gcs}
    any_anomaly = False

    try:
        if run_actor:
            print("\n--- [Sub-Benchmark 1/2] Pekko-Style Million-Actor Ping-Pong (Separate Process) ---")
            print(
                f"{'GC':<7} {'Tier':<11} {'Actors':>10} {'Spawn(ms)':>10} {'Msgs/s':>12} "
                f"{'RSS(MB)':>8} {'STWp99':>7} {'STWmax':>7} {'WrkMax':>7} {'TTSPmx':>7} {'Full':>4} {'Warn':>4} {'Status'}"
            )
            for tier_name, heap_sz, num_actors, dur_s, old_trig in ACTOR_TIERS:
                if actor_filter is not None and tier_name not in actor_filter:
                    continue
                heap_bytes = parse_size_bytes(heap_sz)
                dur = args.duration if args.duration > 0 else dur_s
                for g in gcs:
                    if not args.allow_oversubscribe and heap_bytes > ram_limit:
                        row = {
                            "workload": "actor_pingpong",
                            "gc": g,
                            "tier": tier_name,
                            "heap": heap_sz,
                            "actors": num_actors,
                            "skipped_ram": True,
                            "status": "SKIP_RAM",
                        }
                        actor_results[g].append(row)
                        print(f"{g:<7} {tier_name:<11} {num_actors:>10,} {'-':>10} {'-':>12} {'-':>8} {'-':>7} {'-':>7} {'-':>7} {'-':>7} {'-':>4} {'-':>4} SKIP_RAM")
                        continue
                    row = run_actor_tier(
                        g, actor_bins[g], tier_name, heap_sz, num_actors, dur, old_trig, args.timeout_sec
                    )
                    actor_results[g].append(row)
                    print(
                        f"{g:<7} {tier_name:<11} {num_actors:>10,} {row['spawn_ms']:>10.1f} {row['msgs_per_sec']:>12,.0f} "
                        f"{row['rss_mb']:>8.1f} {row['stw_p99']:>7.3f} {row['stw_max']:>7.3f} "
                        f"{row['work_max']:>7.3f} {row['ttsp_max']:>7.3f} {row['full_cnt']:>4} {row['warn_count']:>4} {row['status']}"
                    )
                    sys.stdout.flush()
                    if g == "helix":
                        if (
                            row["status"] != "OK"
                            or row["full_cnt"] > 0
                            or row["stw_max"] > args.max_stw_ms
                            or row["warn_count"] > 0
                        ):
                            any_anomaly = True

        if run_vt:
            print("\n--- [Sub-Benchmark 2/2] Real delimcc_oneshot Parked Virtual-Thread Ping-Pong (Separate Process) ---")
            print(
                f"{'GC':<7} {'Tier':<7} {'VTs':>8} {'Wakes':>7} {'Spawn(ms)':>10} {'Msgs/s':>11} "
                f"{'RSS(MB)':>8} {'STWp99':>7} {'STWmax':>7} {'WrkMax':>7} {'TTSPmx':>7} {'Full':>4} {'Warn':>4} {'Status'}"
            )
            for tier_name, max_heap, init_heap, req_vts, act_pairs, dur_s, old_trig in VT_TIERS:
                if vt_filter is not None and tier_name not in vt_filter:
                    continue
                heap_bytes = parse_size_bytes(max_heap)
                avail_vt_ram = max(0, ram_limit - heap_bytes)
                coupled_max_vts = int(avail_vt_ram // per_vt_stack_est)
                if args.allow_oversubscribe:
                    eff_vts = req_vts
                    skip_ram = False
                else:
                    skip_ram = (heap_bytes > ram_limit) or (coupled_max_vts < 512)
                    eff_vts = min(req_vts, max_safe_vts, max(512, coupled_max_vts))
                dur = args.duration if args.duration > 0 else dur_s
                for g in gcs:
                    if skip_ram:
                        row = {
                            "workload": "vt_pingpong",
                            "gc": g,
                            "tier": tier_name,
                            "heap": max_heap,
                            "requested_vts": req_vts,
                            "vts": 0,
                            "vts_clamped": False,
                            "skipped_ram": True,
                            "status": "SKIP_RAM",
                        }
                        vt_results[g].append(row)
                        print(f"{g:<7} {tier_name:<7} {'-':>8} {'-':>7} {'-':>10} {'-':>11} {'-':>8} {'-':>7} {'-':>7} {'-':>7} {'-':>7} {'-':>4} {'-':>4} SKIP_RAM")
                        continue
                    row = run_vt_tier(
                        g, vt_bins[g], tier_name, max_heap, init_heap, eff_vts, act_pairs, dur, old_trig, args.timeout_sec
                    )
                    row["requested_vts"] = req_vts
                    row["vts_clamped"] = eff_vts < req_vts
                    vt_results[g].append(row)
                    print(
                        f"{g:<7} {tier_name:<7} {eff_vts:>8,} {row['dormant_wakes']:>7,} {row['spawn_ms']:>10.1f} {row['msgs_per_sec']:>11,.0f} "
                        f"{row['rss_mb']:>8.1f} {row['stw_p99']:>7.3f} {row['stw_max']:>7.3f} "
                        f"{row['work_max']:>7.3f} {row['ttsp_max']:>7.3f} {row['full_cnt']:>4} {row['warn_count']:>4} {row['status']}"
                    )
                    sys.stdout.flush()
                    if g == "helix":
                        if (
                            row["status"] != "OK"
                            or row["full_cnt"] > 0
                            or row["stw_max"] > args.max_stw_ms
                            or row["warn_count"] > 0
                        ):
                            any_anomaly = True
    finally:
        out_path = Path(args.out).expanduser().resolve()
        out_path.parent.mkdir(parents=True, exist_ok=True)
        report = {
            "timestamp": int(time.time()),
            "eff_ram_bytes": eff_ram,
            "page_size_bytes": page_sz,
            "max_safe_vts": max_safe_vts,
            "max_stw_ms": args.max_stw_ms,
            "actor": actor_results,
            "vt": vt_results,
            "any_anomaly": any_anomaly,
        }
        out_path.write_text(json.dumps(report, indent=2))
        print(f"\nReport written to {out_path} (any_anomaly={any_anomaly})")

    if args.fail_on_anomaly and any_anomaly:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
