#!/usr/bin/env python3
"""
Repeatable Benchmark Pillar #7: Real-Time Game-Engine 50/60/120 FPS & Playdate-Class Loop.

Benchmarks Helix Performance, Helix Eco (`GC_HELIX_POWER_MODE=eco`), and Commix
head-to-head across 5 game-engine tiers spanning single-core Playdate-class
handhelds to 120 FPS desktop open-world streaming:
  - 16M_playdate_50fps  : 16M heap, GC_NPROCS=1, 50 FPS (20.00 ms budget), 1-bit FB + tilemap
  - 32M_mobile_60fps    : 32M heap, 60 FPS (16.67 ms budget), 1 bg audio/asset thread
  - 64M_handheld_120fps : 64M heap, 120 FPS (8.33 ms budget), 1 bg audio/asset thread
  - 256M_console_120fps : 256M heap, 120 FPS (8.33 ms budget), 2 bg audio/asset threads
  - 1G_desktop_120fps   : 1G heap, 120 FPS (8.33 ms budget), 2 bg audio/asset threads

Measures per-frame compute+GC latency (P50 / P99 / P99.9 / Max), 1% Low FPS,
0.1% Low FPS, Dropped Frames, post-menu Wakeup Frame latency, raw CSV GC pauses
(STWp99 / STWmax / WrkMax / TTSPmx / Full / Warn), peak RSS, and 0 corruptions.

All binaries and temporary files live strictly under `target/Release/` and
`target/Debug/` (never `/tmp` or `/var/folders`).
"""
import argparse
import json
import math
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
WORKLOAD_SRC_DIR = BENCH_ROOT / "workloads" / "game_loop"
BIN_DIR = REPO_ROOT / "target" / "Release" / "helix_game_loop_bench"
WORK_DIR = REPO_ROOT / "target" / "Debug" / "game_loop_runs"
DEFAULT_OUT = REPO_ROOT / "target" / "Release" / "helix_bench_results" / "game_loop.json"

# (tier_name, heap_sz, target_fps, live_mb, frame_alloc_kb, level_mb, bg_threads, frames, nprocs_override)
# Default frame counts target 60s of real-time execution at each tier's target FPS.
GAME_TIERS = [
    ("16M_playdate_50fps",  "16M",   50,   6,   48,   2, 0, 3000, "1"),
    ("32M_mobile_60fps",    "32M",   60,  14,  160,   5, 1, 3600, ""),
    ("64M_handheld_120fps", "64M",  120,  28,  256,  10, 1, 7200, ""),
    ("256M_console_120fps", "256M", 120, 110,  768,  36, 2, 7200, ""),
    ("1G_desktop_120fps",   "1G",   120, 420, 1536, 120, 2, 7200, ""),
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
        Path("src/main/scala/GameLoopBench.scala"),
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
        "gameLoopHelix": BIN_DIR / "gameLoopHelix",
        "gameLoopCommix": BIN_DIR / "gameLoopCommix",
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
            tmp_bin = out_map[t].with_name(f".{out_map[t].name}.{os.getpid()}.tmp")
            shutil.copy2(chosen, tmp_bin)
            tmp_bin.chmod(0o755)
            os.replace(tmp_bin, out_map[t])
            print(f"[build] Installed {out_map[t]} ({out_map[t].stat().st_size // 1024} KiB)")
    return out_map


def _parse_result_json(stdout_txt: str) -> Optional[Dict[str, Any]]:
    for ln in reversed(stdout_txt.splitlines()):
        s = ln.strip()
        if s.startswith("RESULT_JSON "):
            try:
                return json.loads(s[len("RESULT_JSON "):])
            except json.JSONDecodeError:
                continue
    return None


def _extract_gc_warnings(stderr_txt: str) -> List[str]:
    warns = []
    for ln in stderr_txt.splitlines():
        if "[ScalaNative GC|Warning]" in ln or "[ScalaNative GC|Error]" in ln or "skew" in ln.lower():
            warns.append(ln.strip())
    return warns


def run_tier(
    profile: str,
    bin_path: Path,
    tier_name: str,
    heap_sz: str,
    target_fps: int,
    live_mb: int,
    frame_alloc_kb: int,
    level_mb: int,
    bg_threads: int,
    frames: int,
    nprocs_override: str,
    timeout_s: float,
) -> Dict[str, Any]:
    WORK_DIR.mkdir(parents=True, exist_ok=True)
    csv_path = WORK_DIR / f"game_loop_{profile}_{tier_name}_{os.getpid()}.csv"
    if csv_path.exists():
        csv_path.unlink()

    csv_gc_kind = "commix" if profile == "commix" else "helix"
    env = os.environ.copy()
    env["TMPDIR"] = str(WORK_DIR)
    env["GC_INITIAL_HEAP_SIZE"] = heap_sz
    env["GC_MAXIMUM_HEAP_SIZE"] = heap_sz
    env["GC_STATS_FILE"] = str(csv_path)
    env["SCALANATIVE_GC_LOG_LEVEL"] = "WARNING"
    if nprocs_override:
        env["GC_NPROCS"] = nprocs_override
    if profile in ("helix", "helix_hint"):
        env["GC_HELIX_POWER_MODE"] = "performance"
    elif profile in ("helix_eco", "helix_eco_hint"):
        env["GC_HELIX_POWER_MODE"] = "eco"

    hint_arg = "1" if profile.endswith("_hint") else "0"
    rc, peak_rss_mb, stdout_b, stderr_txt, timed_out = run_with_peak_rss(
        [
            str(bin_path),
            str(target_fps),
            str(live_mb),
            str(frame_alloc_kb),
            str(level_mb),
            str(bg_threads),
            str(frames),
            hint_arg,
        ],
        cwd=str(REPO_ROOT),
        env=env,
        timeout_s=timeout_s,
    )
    stdout_txt = stdout_b.decode("utf-8", "replace")
    parsed = _parse_result_json(stdout_txt)
    gc_stats = parse_gc_stats_csv(csv_path, csv_gc_kind)
    warns = _extract_gc_warnings(stderr_txt)

    has_gc_error = any("[ScalaNative GC|Error]" in w for w in warns)
    status = "OK"
    if parsed is not None and parsed.get("corruptions", 0) != 0:
        status = "CORRUPT"
    elif timed_out:
        status = f"TIMEOUT({int(timeout_s)}s)"
    elif rc != 0:
        status = f"FAIL(rc={rc})"
    elif has_gc_error:
        status = "GC_ERROR"
    elif parsed is None:
        status = "PARSE_ERR"

    return {
        "workload": "game_loop",
        "profile": profile,
        "gc": csv_gc_kind,
        "tier": tier_name,
        "heap": heap_sz,
        "target_fps": target_fps,
        "budget_ms": parsed.get("budget_ms", round(1000.0 / target_fps, 3)) if parsed else round(1000.0 / target_fps, 3),
        "live_mb": live_mb,
        "frames": parsed.get("frames", frames) if parsed else 0,
        "status": status,
        "rc": rc,
        "timed_out": timed_out,
        "rss_mb": round(peak_rss_mb, 1),
        "frame_p50_ms": parsed.get("frame_p50_ms", 0.0) if parsed else 0.0,
        "frame_p99_ms": parsed.get("frame_p99_ms", 0.0) if parsed else 0.0,
        "frame_p999_ms": parsed.get("frame_p999_ms", 0.0) if parsed else 0.0,
        "frame_max_ms": parsed.get("frame_max_ms", 0.0) if parsed else 0.0,
        "wakeup_frame_ms": parsed.get("wakeup_frame_ms", 0.0) if parsed else 0.0,
        "avg_fps": parsed.get("avg_fps", 0.0) if parsed else 0.0,
        "low_1pct_fps": parsed.get("low_1pct_fps", 0.0) if parsed else 0.0,
        "low_01pct_fps": parsed.get("low_01pct_fps", 0.0) if parsed else 0.0,
        "dropped_frames": parsed.get("dropped_frames", 0) if parsed else 0,
        "dropped_pct": parsed.get("dropped_pct", 0.0) if parsed else 0.0,
        "slow_frames": parsed.get("slow_frames", []) if parsed else [],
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
        description="Benchmark Pillar #7: Real-Time Game-Engine 50/60/120 FPS & Playdate-Class Loop"
    )
    ap.add_argument(
        "--profiles",
        default="helix,helix_eco,helix_hint,helix_eco_hint,commix",
        help="Comma-separated profiles from: helix, helix_eco, helix_hint, helix_eco_hint, commix",
    )
    ap.add_argument(
        "--tiers",
        default="",
        help="Comma-separated tier names (e.g. 16M_playdate_50fps,64M_handheld_120fps,256M_console_120fps,1G_desktop_120fps)",
    )
    ap.add_argument("--helix-bin", default=None, help="Explicit pre-built Helix binary")
    ap.add_argument("--commix-bin", default=None, help="Explicit pre-built Commix binary")
    ap.add_argument("--frames", type=int, default=0, help="Override measured frame count")
    ap.add_argument("--duration", type=int, default=0, help="Override measured duration seconds (frames = target_fps * duration when --frames == 0)")
    ap.add_argument("--max-stw-ms", type=float, default=1.0)
    ap.add_argument("--timeout-sec", type=float, default=300.0)
    ap.add_argument("--rebuild", action="store_true")
    ap.add_argument("--allow-oversubscribe", action="store_true")
    ap.add_argument("--fail-on-anomaly", action="store_true")
    ap.add_argument("--out", default=str(DEFAULT_OUT))
    args = ap.parse_args()

    valid_profiles = {"helix", "helix_eco", "helix_hint", "helix_eco_hint", "commix"}
    wanted_profiles = [p.strip() for p in args.profiles.split(",") if p.strip()]
    if not wanted_profiles or any(p not in valid_profiles for p in wanted_profiles):
        print(f"ERROR: invalid --profiles={args.profiles!r}; expected subset of {sorted(valid_profiles)}", file=sys.stderr)
        return 2

    if args.frames < 0 or args.duration < 0 or args.timeout_sec <= 0:
        print("ERROR: --frames and --duration must be >= 0 and --timeout-sec > 0", file=sys.stderr)
        return 2

    bins: Dict[str, Path] = {}
    targets = []
    if any(p != "commix" for p in wanted_profiles):
        if args.helix_bin:
            p = Path(args.helix_bin).expanduser().resolve()
            if not (p.is_file() and os.access(p, os.X_OK)):
                print(f"ERROR: missing executable --helix-bin={args.helix_bin!r}", file=sys.stderr)
                return 2
            bins["gameLoopHelix"] = p
        else:
            targets.append("gameLoopHelix")
    if "commix" in wanted_profiles:
        if args.commix_bin:
            p = Path(args.commix_bin).expanduser().resolve()
            if not (p.is_file() and os.access(p, os.X_OK)):
                print(f"ERROR: missing executable --commix-bin={args.commix_bin!r}", file=sys.stderr)
                return 2
            bins["gameLoopCommix"] = p
        else:
            targets.append("gameLoopCommix")
    if targets:
        bins.update(build_workloads(targets, rebuild=args.rebuild))

    tier_filter = {t.strip() for t in args.tiers.split(",") if t.strip()} if args.tiers else set()
    tiers = [t for t in GAME_TIERS if not tier_filter or t[0] in tier_filter]
    if not tiers:
        print(f"ERROR: no matching tiers for --tiers={args.tiers!r}", file=sys.stderr)
        return 2

    ram_bytes = detect_effective_ram_bytes()
    max_safe_heap = int(ram_bytes * 0.80) if ram_bytes > 0 else (1 << 60)

    results: Dict[str, List[Dict[str, Any]]] = {p: [] for p in wanted_profiles}
    any_anomaly = False

    print(f"\n=== Game-Engine Frame-Loop Benchmark (RAM={ram_bytes / (1024**3):.1f} GiB) ===")
    print(
        f"{'Profile':<15} {'Tier':<20} {'Status':<8} {'P99':>7} {'P99.9':>7} {'Max':>7} "
        f"{'1%Low':>6} {'0.1%L':>6} {'Drop':>5} {'Wake':>6} "
        f"{'STWmax':>8} {'WrkMax':>8} {'Full':>4} {'Warn':>4} {'RSS':>6}"
    )
    print("-" * 131)

    for profile in wanted_profiles:
        bin_path = bins["gameLoopCommix" if profile == "commix" else "gameLoopHelix"]
        for tier_name, heap_sz, target_fps, live_mb, frame_alloc_kb, level_mb, bg_threads, frames, nprocs_ov in tiers:
            heap_bytes = parse_size_bytes(heap_sz)
            if not args.allow_oversubscribe and heap_bytes > max_safe_heap:
                row = {
                    "workload": "game_loop",
                    "profile": profile,
                    "gc": "commix" if profile == "commix" else "helix",
                    "tier": tier_name,
                    "heap": heap_sz,
                    "skipped_ram": True,
                    "status": "SKIP_RAM",
                }
                results[profile].append(row)
                print(f"{profile:<15} {tier_name:<20} {'SKIP_RAM':<8}")
                continue

            if args.frames > 0:
                eff_frames = args.frames
            elif args.duration > 0:
                eff_frames = target_fps * args.duration
            else:
                eff_frames = frames
            expected_dur_s = eff_frames / float(max(1, target_fps))
            eff_timeout = max(args.timeout_sec, expected_dur_s + 120.0)
            row = run_tier(
                profile=profile,
                bin_path=bin_path,
                tier_name=tier_name,
                heap_sz=heap_sz,
                target_fps=target_fps,
                live_mb=live_mb,
                frame_alloc_kb=frame_alloc_kb,
                level_mb=level_mb,
                bg_threads=bg_threads,
                frames=eff_frames,
                nprocs_override=nprocs_ov,
                timeout_s=eff_timeout,
            )
            results[profile].append(row)
            print(
                f"{profile:<15} {tier_name:<20} {row['status']:<8} "
                f"{row['frame_p99_ms']:>6.2f}m {row['frame_p999_ms']:>6.2f}m {row['frame_max_ms']:>6.2f}m "
                f"{row['low_1pct_fps']:>6.1f} {row['low_01pct_fps']:>6.1f} {row['dropped_frames']:>5d} "
                f"{row['wakeup_frame_ms']:>5.2f}m "
                f"{row['stw_max']:>7.3f}m {row['work_max']:>7.3f}m "
                f"{row['full_cnt']:>4d} {row['warn_count']:>4d} {row['rss_mb']:>5.0f}M"
            )
            sys.stdout.flush()

            if profile != "commix":
                stw_exempt = (
                    os.environ.get("GC_HELIX_CHECKMARK", "").strip().lower() in ("1", "true", "yes")
                    or os.environ.get("GC_HELIX_VERIFY", "").strip().lower() in ("1", "true", "yes")
                )
                stw_bad = (
                    not math.isfinite(row["stw_max"])
                    or not math.isfinite(row["ttsp_max"])
                    or row["stw_max"] > args.max_stw_ms
                    or row["ttsp_max"] > args.max_stw_ms
                )
                if (
                    row["status"] != "OK"
                    or row["full_cnt"] > 0
                    or row["warn_count"] > 0
                    or (not stw_exempt and stw_bad)
                ):
                    any_anomaly = True
            elif row["status"] != "OK" and all(p == "commix" for p in wanted_profiles):
                any_anomaly = True

    def _sanitize_json(obj: Any) -> Any:
        if isinstance(obj, float):
            return obj if math.isfinite(obj) else None
        if isinstance(obj, dict):
            return {k: _sanitize_json(v) for k, v in obj.items()}
        if isinstance(obj, list):
            return [_sanitize_json(v) for v in obj]
        return obj

    out_path = Path(args.out).expanduser().resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    payload = _sanitize_json(
        {
            "requested_profiles": wanted_profiles,
            "results": results,
            "any_anomaly": any_anomaly,
            "max_stw_ms": args.max_stw_ms,
        }
    )
    tmp_out = out_path.with_name(f".{out_path.name}.{os.getpid()}.tmp")
    tmp_out.write_text(json.dumps(payload, indent=2, allow_nan=False), encoding="utf-8")
    os.replace(tmp_out, out_path)
    print(f"\nReport written to {out_path}")

    if args.fail_on_anomaly and any_anomaly:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
