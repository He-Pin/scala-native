#!/usr/bin/env python3
"""
Repeatable sjsonnet Baseline Runner (Helix vs Commix vs optional jrsonnet):
  Part 1: 12-case suite (cold startup `-e 1` + real-world & microbench cases)
          on default dynamic heap with SHA-256 verification, counterbalanced
          ABBA paired reps, exact child peak RSS (via os.wait4), and raw
          GC_STATS_FILE STW breakdown (red line <= `--max-stw-ms`).
  Part 2: 11-tier 2x Heap Doubling Ladder (16M -> 12G, bounded to 85% effective
          RAM unless `--allow-oversubscribe`) on GC-heavy real-world sjsonnet
          workloads (`rw/kube-prometheus` + `rw/graalvm`), recording ABBA
          wall-clock, peak RSS, SHA-256 exactness, and raw Helix & Commix STW.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time
from typing import List, Optional

BENCH_ROOT = Path(__file__).resolve().parent.parent
if str(BENCH_ROOT) not in sys.path:
    sys.path.insert(0, str(BENCH_ROOT))

from lib.common import (
    build_abba_schedule,
    detect_effective_ram_bytes,
    parse_gc_stats_csv,
    parse_size_bytes,
    probe_host_cpu_budget,
    run_with_peak_rss,
    sanitize_helix_bench_env,
    summarize_abba_pairs,
)

REPO_ROOT = BENCH_ROOT.parent.parent
HOME = Path.home()


def _resolve_dir(cli_val, env_key, candidates):
    if cli_val:
        return Path(cli_val).expanduser().resolve()
    env_val = os.environ.get(env_key)
    if env_val:
        return Path(env_val).expanduser().resolve()
    for c in candidates:
        p = Path(c).expanduser()
        if p.exists():
            return p.resolve()
    return Path(candidates[0]).expanduser()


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


DEFAULT_OUT = str(
    REPO_ROOT / "target" / "Release" / "helix_bench_results" / "sjsonnet_baseline.json"
)
WORK_TMP = str(REPO_ROOT / "target" / "Debug" / "sjsonnet_baseline_runs")

FIB32_EXPR = "local fib(n) = if n <= 1 then n else fib(n - 1) + fib(n - 2); fib(32)"

DOUBLING_TIERS = [
    "16M", "32M", "64M", "128M", "256M", "512M", "1G", "2G", "4G", "8G", "12G"
]


def build_cases(rw_dir: Path, sj_bench_dir: Path):
    rw = str(rw_dir)
    sj = str(sj_bench_dir)
    cases = [("startup/-e1", ["-e", "1"], ["-e", "1"], None)]
    if rw_dir.exists():
        cases.extend([
            ("rw/graalvm", ["-J", f"{rw}/vendor/graal", "-J", f"{rw}/vendor", f"{rw}/entry-graalvm.jsonnet"],
             ["-J", f"{rw}/vendor/graal", "-J", f"{rw}/vendor", f"{rw}/entry-graalvm.jsonnet"], rw),
            ("rw/kube-prometheus", ["-J", f"{rw}/vendor", f"{rw}/entry-kube-prometheus.jsonnet"],
             ["-J", f"{rw}/vendor", f"{rw}/entry-kube-prometheus.jsonnet"], rw),
            ("rw/loki", ["-J", rw, "-J", f"{rw}/vendor", f"{rw}/entry-loki.jsonnet"],
             ["-J", rw, "-J", f"{rw}/vendor", f"{rw}/entry-loki.jsonnet"], rw),
            ("rw/tempo", ["-J", rw, "-J", f"{rw}/vendor", f"{rw}/entry-tempo.jsonnet"],
             ["-J", rw, "-J", f"{rw}/vendor", f"{rw}/entry-tempo.jsonnet"], rw),
        ])
    if sj_bench_dir.exists():
        cases.extend([
            ("perf/realistic2", [f"{sj}/cpp_suite/realistic2.jsonnet"], [f"{sj}/cpp_suite/realistic2.jsonnet"], None),
            ("perf/realistic1", [f"{sj}/cpp_suite/realistic1.jsonnet"], [f"{sj}/cpp_suite/realistic1.jsonnet"], None),
            ("sj/json_import_merge", [f"{sj}/sjsonnet_suite/json_import_merge.jsonnet"],
             [f"{sj}/sjsonnet_suite/json_import_merge.jsonnet"], None),
            ("cpp/02_inherit_rec", [f"{sj}/cpp_suite/bench.02.jsonnet"], [f"{sj}/cpp_suite/bench.02.jsonnet"], None),
            ("go/comparison2", [f"{sj}/go_suite/comparison2.jsonnet"], [f"{sj}/go_suite/comparison2.jsonnet"], None),
            ("go/reverse", [f"{sj}/go_suite/reverse.jsonnet"], [f"{sj}/go_suite/reverse.jsonnet"], None),
        ])
    cases.append(("Fib(32)", ["-e", FIB32_EXPR], ["-e", FIB32_EXPR], None))

    ladder_cases = []
    if rw_dir.exists():
        ladder_cases.extend([
            ("rw/kube-prometheus", ["-J", f"{rw}/vendor", f"{rw}/entry-kube-prometheus.jsonnet"], rw),
            ("rw/graalvm", ["-J", f"{rw}/vendor/graal", "-J", f"{rw}/vendor", f"{rw}/entry-graalvm.jsonnet"], rw),
        ])
    else:
        ladder_cases.append(("Fib(32)", ["-e", FIB32_EXPR], None))
    return cases, ladder_cases


def _is_expected_oom(err_txt: str) -> bool:
    return bool(
        "OutOfMemoryError" in err_txt
        or "Out of memory" in err_txt
        or "out of memory" in err_txt
    )


def run_once(bin_path, args, cwd, env=None, capture_out=False, timeout_s=60.0):
    t0 = time.perf_counter()
    try:
        p = subprocess.run(
            [bin_path] + args,
            cwd=cwd,
            env=env,
            stdout=subprocess.PIPE if capture_out else subprocess.DEVNULL,
            stderr=subprocess.PIPE,
            timeout=timeout_s,
        )
        dt_ms = (time.perf_counter() - t0) * 1000.0
        return p.returncode, dt_ms, (p.stdout if capture_out else b""), p.stderr.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        dt_ms = (time.perf_counter() - t0) * 1000.0
        return -124, dt_ms, b"", f"TIMEOUT({int(timeout_s)}s)"


def measure_rss_and_gc(bin_path, args, cwd, gc_kind, tag, base_env, extra_env=None, timeout_s=60.0):
    os.makedirs(WORK_TMP, exist_ok=True)
    csv_path = Path(WORK_TMP) / f"{tag}.csv"
    if csv_path.exists():
        csv_path.unlink()
    env = dict(base_env)
    env["TMPDIR"] = WORK_TMP
    env["GC_STATS_FILE"] = str(csv_path)
    env["SCALANATIVE_GC_LOG_LEVEL"] = "WARNING"
    if extra_env:
        env.update(extra_env)
    rc, rss_mb, stdout_b, err_txt, timed_out = run_with_peak_rss(
        [bin_path] + args, cwd=cwd, env=env, timeout_s=timeout_s
    )
    sha = hashlib.sha256(stdout_b).hexdigest()[:12] if rc == 0 else "ERR"
    raw_gc = parse_gc_stats_csv(csv_path, gc_kind)
    gc = {
        "stats_exists": bool(raw_gc["exists"]),
        "cnt": raw_gc["stw_events"],
        "stw_max_ms": raw_gc["max_stw_ms"],
        "wrk_max_ms": raw_gc["max_work_ms"],
        "ttsp_max_ms": raw_gc["max_ttsp_ms"],
        "stw_sum_ms": raw_gc["total_stw_ms"],
        "young_cnt": raw_gc["young_cnt"],
        "young_max_ms": raw_gc["young_max_ms"],
        "mark_cnt": raw_gc["mark_cnt"],
        "mark_max_ms": raw_gc["mark_max_ms"],
        "grp_cnt": raw_gc["grp_cnt"],
        "grp_max_ms": raw_gc["grp_max_ms"],
        "full_cnt": raw_gc["full_stw_count"],
        "full_max_ms": raw_gc["full_max_ms"],
    }
    warns = [
        ln for ln in err_txt.splitlines()
        if "Warning" in ln or "Error" in ln or "abort" in ln.lower()
    ]
    if timed_out:
        warns.insert(0, f"TIMEOUT({int(timeout_s)}s)")
    return rc, rss_mb, sha, len(stdout_b), gc, warns, err_txt


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Repeatable sjsonnet 12-case + 16M..12G doubling-ladder Helix vs Commix benchmark"
    )
    ap.add_argument("--helix-bin", default=None)
    ap.add_argument("--commix-bin", default=None)
    ap.add_argument("--realworld-dir", default=None, help="Directory with realworld jsonnet fixtures (env: HELIX_SJSONNET_REALWORLD_DIR)")
    ap.add_argument("--bench-dir", default=None, help="Directory with sjsonnet bench/resources (env: HELIX_SJSONNET_BENCH_DIR)")
    ap.add_argument("--jrsonnet-bin", default=None, help="Optional jrsonnet reference binary (env: HELIX_JRSONNET_BIN)")
    ap.add_argument("--reps", type=int, default=7)
    ap.add_argument("--ladder-reps", type=int, default=3)
    ap.add_argument("--tiers", default=",".join(DOUBLING_TIERS))
    ap.add_argument("--max-stw-ms", type=float, default=1.0)
    ap.add_argument("--allow-oversubscribe", action="store_true", help="Allow ladder tiers exceeding 85%% of effective host/container RAM")
    ap.add_argument("--preserve-helix-env", action="store_true", help="Keep ambient GC_HELIX_* env vars")
    ap.add_argument("--fail-on-anomaly", action="store_true")
    ap.add_argument("--out", default=DEFAULT_OUT)
    ap.add_argument("--skip-ladder", action="store_true")
    ap.add_argument("--skip-suite", action="store_true")
    args = ap.parse_args()

    if args.reps < 1 or args.ladder_reps < 1:
        print("ERROR: --reps and --ladder-reps must be >= 1", file=sys.stderr)
        return 2

    bench_dir = REPO_ROOT / "target" / "Release" / "bench_head_vs_commix"
    args.helix_bin = _resolve_bin(
        args.helix_bin,
        "HELIX_SJSONNET_BIN",
        [
            bench_dir / "sjsonnetHelix" / "target" / "scala-3.3.9" / "sjsonnethelix",
            bench_dir / "sjsonnetHelix_wave2a",
            bench_dir / "sjsonnetHelix_bin",
        ],
    )
    args.commix_bin = _resolve_bin(
        args.commix_bin,
        "COMMIX_SJSONNET_BIN",
        [
            bench_dir / "sjsonnetCommix" / "target" / "scala-3.3.9" / "sjsonnetcommix",
            bench_dir / "sjsonnetCommix_wave1",
            bench_dir / "sjsonnetCommix_bin",
        ],
    )
    for lbl, bpath in (("helix", args.helix_bin), ("commix", args.commix_bin)):
        if not (os.path.exists(bpath) and os.access(bpath, os.X_OK)):
            print(f"ERROR: missing executable {lbl} binary: {bpath}", file=sys.stderr)
            return 2

    rw_dir = _resolve_dir(
        args.realworld_dir,
        "HELIX_SJSONNET_REALWORLD_DIR",
        [REPO_ROOT / "target" / "Release" / "sjsonnet_realworld_bench"],
    )
    sj_bench_dir = _resolve_dir(
        args.bench_dir,
        "HELIX_SJSONNET_BENCH_DIR",
        [
            REPO_ROOT / "target" / "Release" / "sjsonnet_bench_resources",
            HOME / "sjsonnet" / "bench" / "resources",
        ],
    )
    jr_bin = _resolve_bin(
        args.jrsonnet_bin,
        "HELIX_JRSONNET_BIN",
        [HOME / "jrsonnet" / "target" / "release" / "jrsonnet"],
    )

    tiers = [t.strip() for t in args.tiers.split(",") if t.strip()]
    if not args.skip_ladder and not tiers:
        print("ERROR: --tiers must be non-empty when ladder is enabled", file=sys.stderr)
        return 2

    if args.preserve_helix_env:
        clean_base_env = os.environ.copy()
        scrubbed_env = []
    else:
        clean_base_env, scrubbed_env = sanitize_helix_bench_env(os.environ)

    ram_bytes = detect_effective_ram_bytes()
    ram_limit_bytes = int(ram_bytes * 0.85)
    cpu_budget = probe_host_cpu_budget()

    cases, ladder_cases = build_cases(rw_dir, sj_bench_dir)
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    os.makedirs(WORK_TMP, exist_ok=True)
    has_jr = os.path.exists(jr_bin) and os.access(jr_bin, os.X_OK)

    report = {
        "helix_bin": args.helix_bin,
        "commix_bin": args.commix_bin,
        "effective_ram_gb": round(ram_bytes / (1024 ** 3), 2),
        "host_cpu_budget": cpu_budget,
        "scrubbed_helix_env": scrubbed_env,
        "schedule": "ABBA",
        "max_stw_ms_threshold": args.max_stw_ms,
        "suite": [],
        "ladder": [],
        "any_anomaly": False,
        "anomalies": [],
    }

    if not args.skip_suite:
        print(f"=== PART 1: sjsonnet {len(cases)}-Case Flagship Suite (reps={args.reps}, ABBA paired, default dynamic heap) ===")
        bins = [("helix", args.helix_bin), ("commix", args.commix_bin)]
        if has_jr:
            bins.append(("jrsonnet", jr_bin))
        bin_map = dict(bins)
        hdr = (
            f"{'Case':<22} | {'Helix ms':>8} | {'Commix':>8} | {'H/C':>6} | "
            f"{'jrsonnet':>8} | {'RSS H/C MB':>12} | {'STWmax H/C':>15} | {'Full':>4} | SHA"
        )
        print(hdr)
        print("-" * len(hdr))
        sys.stdout.flush()

        ratios = []
        for name, s_args, j_args, cwd in cases:
            rc_h, rss_h, sha_h, out_len, gc_h, warns_h, _ = measure_rss_and_gc(
                args.helix_bin, s_args, cwd, "helix", f"suite_helix_{name.replace('/', '_')}", clean_base_env
            )
            rc_c, rss_c, sha_c, _, gc_c, _, _ = measure_rss_and_gc(
                args.commix_bin, s_args, cwd, "commix", f"suite_commix_{name.replace('/', '_')}", clean_base_env
            )
            case_anoms = []
            if rc_h != 0:
                case_anoms.append(f"HELIX_RC({rc_h})")
            if rc_c != 0:
                case_anoms.append(f"COMMIX_RC({rc_c})")
            if rc_h == 0 and rc_c == 0 and sha_h != sha_c:
                case_anoms.append(f"SHA_MISMATCH({sha_h}!={sha_c})")
            if gc_h["stw_max_ms"] > args.max_stw_ms:
                case_anoms.append(f"STW>{args.max_stw_ms:g}ms({gc_h['stw_max_ms']:.2f}ms)")
            if gc_h["full_cnt"] > 0:
                case_anoms.append(f"FULL({gc_h['full_cnt']})")

            times = {lbl: [] for lbl, _ in bins}
            pair_h: List[Optional[float]] = [None] * args.reps
            pair_c: List[Optional[float]] = [None] * args.reps
            base_env = dict(clean_base_env)
            base_env["TMPDIR"] = WORK_TMP
            if rc_h == 0 and rc_c == 0:
                for pair_idx, lbl in build_abba_schedule("helix", "commix", args.reps):
                    bpath = bin_map[lbl]
                    rc, dt, _, _ = run_once(bpath, s_args, cwd, env=base_env, capture_out=False)
                    if rc == 0:
                        times[lbl].append(dt)
                        if lbl == "helix":
                            pair_h[pair_idx] = dt
                        elif lbl == "commix":
                            pair_c[pair_idx] = dt
                    elif lbl == "helix":
                        case_anoms.append(f"HELIX_REP_RC({rc})")
                    elif lbl == "commix":
                        case_anoms.append(f"COMMIX_REP_RC({rc})")
                    if has_jr and ((pair_idx & 1) == 0 and lbl == "commix" or (pair_idx & 1) == 1 and lbl == "helix"):
                        rc_j, dt_j, _, _ = run_once(jr_bin, j_args, cwd, env=base_env, capture_out=False)
                        if rc_j == 0:
                            times["jrsonnet"].append(dt_j)

            med_h = statistics.median(times["helix"]) if times["helix"] else 0.0
            med_c = statistics.median(times["commix"]) if times["commix"] else 0.0
            med_jr = statistics.median(times["jrsonnet"]) if (has_jr and times.get("jrsonnet")) else 0.0
            abba_stats = summarize_abba_pairs(pair_h, pair_c)
            ratio = (med_h / med_c) if (med_h > 0.0 and med_c > 0.0) else 0.0
            if name != "startup/-e1" and ratio > 0.0:
                ratios.append(ratio)

            if case_anoms:
                report["any_anomaly"] = True
                report["anomalies"].append(f"suite:{name}:{','.join(case_anoms)}")

            h_stw_s = f"{gc_h['stw_max_ms']:5.2f}" if gc_h.get("stats_exists", True) else "  N/A"
            c_stw_s = f"{gc_c['stw_max_ms']:5.2f}" if gc_c.get("stats_exists", True) else "  N/A"
            print(
                f"{name:<22} | {med_h:8.2f} | {med_c:8.2f} | {ratio:5.3f}x | "
                f"{med_jr:8.2f} | {rss_h:5.1f}/{rss_c:5.1f} | "
                f"{h_stw_s}/{c_stw_s}ms | {gc_h['full_cnt']:4d} | {sha_h}"
            )
            for w in warns_h[:3]:
                print(f"    ! [helix {name}] {w}")
            if case_anoms:
                print(f"    ! [ANOMALY {name}] {case_anoms}")
            sys.stdout.flush()

            report["suite"].append({
                "case": name,
                "rc_helix": rc_h,
                "rc_commix": rc_c,
                "helix_ms": med_h,
                "commix_ms": med_c,
                "jrsonnet_ms": med_jr,
                "ratio_h_over_c": ratio,
                "abba_pairs": abba_stats,
                "rss_helix_mb": rss_h,
                "rss_commix_mb": rss_c,
                "sha": sha_h,
                "sha_commix": sha_c,
                "out_bytes": out_len,
                "gc_helix": gc_h,
                "gc_commix": gc_c,
                "warns_helix": warns_h,
                "anomalies": case_anoms,
            })

        if ratios:
            gm = math.exp(sum(math.log(x) for x in ratios) / len(ratios))
            print("-" * len(hdr))
            print(f"{len(ratios)}-Case Geomean (Helix / Commix, <1.000x = Helix faster): {gm:.4f}x\n")
            report["suite_geomean_h_over_c"] = gm

    if not args.skip_ladder:
        print(f"=== PART 2: sjsonnet {len(tiers)}-Tier 2x Heap Doubling Ladder ({tiers[0]} -> {tiers[-1]}, reps={args.ladder_reps}, ABBA paired, RAM={ram_bytes/(1024**3):.1f}GiB) ===")
        hdr2 = (
            f"{'Case':<18} | {'Heap':<5} | {'Helix ms':>8} | {'Commix':>8} | {'H/C':>6} | "
            f"{'RSS H/C MB':>13} | {'STWmax H/C':>15} | {'Y/M/G/F':>13} | Status"
        )
        print(hdr2)
        print("-" * len(hdr2))
        sys.stdout.flush()

        for cname, cargs, cwd in ladder_cases:
            ref_sha = None
            for tier in tiers:
                tier_bytes = parse_size_bytes(tier)
                if not args.allow_oversubscribe and tier_bytes > ram_limit_bytes:
                    print(
                        f"{cname:<18} | {tier:<5} | {'SKIP':>8} | {'SKIP':>8} | {'N/A':>6} | "
                        f"{'---':>13} | {'---':>15} | {'---':>13} | SKIP_RAM(>{ram_limit_bytes/(1024**3):.1f}GiB)"
                    )
                    report["ladder"].append({
                        "case": cname,
                        "tier": tier,
                        "skipped_ram": True,
                        "helix_bad": False,
                        "status": "SKIP_RAM",
                    })
                    continue

                extra = {
                    "GC_INITIAL_HEAP_SIZE": tier,
                    "GC_MAXIMUM_HEAP_SIZE": tier,
                }
                tag_base = f"ladder_{cname.replace('/', '_')}_{tier}"
                rc_h, rss_h, sha_h, _, gc_h, warns_h, err_h = measure_rss_and_gc(
                    args.helix_bin, cargs, cwd, "helix", f"helix_{tag_base}", clean_base_env, extra
                )
                rc_c, rss_c, sha_c, _, gc_c, _, _ = measure_rss_and_gc(
                    args.commix_bin, cargs, cwd, "commix", f"commix_{tag_base}", clean_base_env, extra
                )
                if rc_h == 0 and ref_sha is None:
                    ref_sha = sha_h
                elif rc_c == 0 and ref_sha is None:
                    ref_sha = sha_c

                h_times, c_times = [], []
                pair_h_lad: List[Optional[float]] = [None] * args.ladder_reps
                pair_c_lad: List[Optional[float]] = [None] * args.ladder_reps
                run_env = dict(clean_base_env)
                run_env["TMPDIR"] = WORK_TMP
                run_env.update(extra)
                fail_err_h = err_h
                for pair_idx, lbl in build_abba_schedule("helix", "commix", args.ladder_reps):
                    if lbl == "helix" and rc_h == 0:
                        r1, dt1, _, e1 = run_once(args.helix_bin, cargs, cwd, env=run_env)
                        if r1 == 0:
                            h_times.append(dt1)
                            pair_h_lad[pair_idx] = dt1
                        else:
                            rc_h = r1
                            fail_err_h = e1
                    elif lbl == "commix" and rc_c == 0:
                        r2, dt2, _, _ = run_once(args.commix_bin, cargs, cwd, env=run_env)
                        if r2 == 0:
                            c_times.append(dt2)
                            pair_c_lad[pair_idx] = dt2
                        else:
                            rc_c = r2

                med_h = statistics.median(h_times) if h_times else 0.0
                med_c = statistics.median(c_times) if c_times else 0.0
                abba_stats = summarize_abba_pairs(pair_h_lad, pair_c_lad)
                ratio = (med_h / med_c) if (med_h > 0 and med_c > 0) else 0.0
                helix_oom = (rc_h != 0 and rc_h != -124 and _is_expected_oom(fail_err_h))
                status_parts = []
                helix_bad = False
                if rc_h != 0:
                    if rc_h == -124:
                        status_parts.append("H_TIMEOUT")
                        helix_bad = True
                    elif helix_oom:
                        status_parts.append("H_OOM")
                        if rc_c == 0:
                            helix_bad = True
                    else:
                        status_parts.append(f"H_CRASH({rc_h})")
                        helix_bad = True
                elif ref_sha and sha_h != ref_sha:
                    status_parts.append("H_SHA_MISMATCH")
                    helix_bad = True
                if rc_c != 0:
                    status_parts.append(f"C_OOM({rc_c})")
                elif ref_sha and sha_c != ref_sha:
                    status_parts.append("C_SHA_MISMATCH")
                if rc_h == 0 and gc_h["stw_max_ms"] > args.max_stw_ms:
                    status_parts.append(f"STW>{args.max_stw_ms:g}ms")
                    helix_bad = True
                if rc_h == 0 and gc_h["full_cnt"] > 0:
                    status_parts.append(f"FULL({gc_h['full_cnt']})")
                    helix_bad = True
                status = "OK" if not status_parts else ",".join(status_parts)
                if helix_bad:
                    report["any_anomaly"] = True
                    report["anomalies"].append(f"ladder:{cname}:{tier}:{status}")

                ymgf = f"{gc_h['young_cnt']}/{gc_h['mark_cnt']}/{gc_h['grp_cnt']}/{gc_h['full_cnt']}"
                h_str = f"{med_h:8.2f}" if rc_h == 0 else ("     OOM" if helix_oom else "   CRASH")
                c_str = f"{med_c:8.2f}" if rc_c == 0 else "     OOM"
                r_str = f"{ratio:5.3f}x" if ratio > 0 else "   N/A"
                h_stw_s = f"{gc_h['stw_max_ms']:5.2f}" if gc_h.get("stats_exists", True) else "  N/A"
                c_stw_s = f"{gc_c['stw_max_ms']:5.2f}" if gc_c.get("stats_exists", True) else "  N/A"
                print(
                    f"{cname:<18} | {tier:<5} | {h_str} | {c_str} | {r_str} | "
                    f"{rss_h:6.1f}/{rss_c:6.1f} | {h_stw_s}/{c_stw_s}ms | "
                    f"{ymgf:>13} | {status}"
                )
                for w in warns_h[:3]:
                    print(f"    ! [helix {cname} {tier}] {w}")
                sys.stdout.flush()

                report["ladder"].append({
                    "case": cname,
                    "tier": tier,
                    "rc_helix": rc_h,
                    "rc_commix": rc_c,
                    "helix_oom": helix_oom,
                    "helix_bad": helix_bad,
                    "helix_ms": med_h,
                    "commix_ms": med_c,
                    "ratio_h_over_c": ratio,
                    "abba_pairs": abba_stats,
                    "rss_helix_mb": rss_h,
                    "rss_commix_mb": rss_c,
                    "sha_helix": sha_h,
                    "sha_commix": sha_c,
                    "gc_helix": gc_h,
                    "gc_commix": gc_c,
                    "warns_helix": warns_h,
                    "status": status,
                })

    with open(args.out, "w") as wf:
        json.dump(report, wf, indent=2)
    print(f"\nSaved sjsonnet baseline report to {args.out}")
    if args.fail_on_anomaly and report["any_anomaly"]:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
