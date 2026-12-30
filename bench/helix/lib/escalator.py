#!/usr/bin/env python3
# Licensed to the Apache Software Foundation (ASF) under one or more
# contributor license agreements. See the NOTICE file distributed with
# this work for additional information regarding copyright ownership.
# The ASF licenses this file to You under the Apache License, Version 2.0
# (the "License"); you may not use this file except in compliance with
# the License. You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Deterministic Auto-Step Destructive Ceiling State Machine & Telemetry Helpers.

Implements the uncapped 3-phase destructive ceiling protocol for Helix GC:
  1. COARSE (uncapped 1x -> 2x -> 3x -> 4x -> ...):
     Escalates integer load multipliers without any artificial 200% cap until
     the first SLO violation, error, or process crash/OOM.
  2. FINE10 (+10% / +0.1x backoff localization):
     Rolls back to the last passing coarse multiplier `M_pass` (or `0.0x` when
     `1.0x` itself failed) and climbs in exact tenth increments (`M_pass + 0.1`,
     `M_pass + 0.2`, ..., `M_pass + 0.9`) to pinpoint the exact cliff within 10%.
  3. RECOVERY (<= 99% snap-back verification):
     Drops load to `recovery_ratio * fine_ceiling_multiplier` (default `0.95`,
     clamped to `<= 0.99`) for a full stage duration and verifies that GC STW
     snaps back below the sub-millisecond budget (`<= 1.0 ms`) with 0 errors
     and 0 Full STWs.

Also provides:
  - `validate_stage_duration`: enforces `>= 60s` per stage unless explicitly
    overridden (`allow_short_stage=True`) for smoke/self-test runs.
  - `FULL_HEAP_LADDER` & `filter_heap_ladder_for_ram`: `16M..12G` heap ladder
    automatically bounded to 85% of effective host/container RAM.
  - `parse_ghz_json_output`: structured parser for `ghz --format json`.
  - `parse_gc_csv_delta`: incremental per-stage Helix `GC_STATS_FILE` CSV parser.
  - `ProcStatSampler`: cross-platform background RSS & Linux `/proc/<pid>/stat`
    minor page-fault / CPU sampler.
"""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
import csv
import json
import math
import os
from pathlib import Path
import sys
import tempfile
import threading
import time
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

BENCH_ROOT = Path(__file__).resolve().parent.parent
if str(BENCH_ROOT) not in sys.path:
    sys.path.insert(0, str(BENCH_ROOT))

from lib.common import parse_size_bytes, pct, sample_rss_mb

# Minimum per-stage measurement duration for valid steady-state / GC-pacing
# ceiling discovery (user policy: every destructive ceiling stage >= 60s).
DEFAULT_MIN_STAGE_SEC = 60

# Full 16M -> 12G heap doubling ladder:
# (tier_label, heap_size, http_sessions, default_old_trigger_ratio)
FULL_HEAP_LADDER: Tuple[Tuple[str, str, int, str], ...] = (
    ("16M", "16M", 2048, "0.40"),
    ("32M", "32M", 4096, "0.40"),
    ("64M", "64M", 8192, "0.40"),
    ("128M", "128M", 16384, "0.38"),
    ("256M", "256M", 32768, "0.38"),
    ("512M", "512M", 65536, "0.35"),
    ("1G", "1G", 262144, "0.35"),
    ("2G", "2G", 524288, "0.35"),
    ("4G", "4G", 1048576, "0.35"),
    ("8G", "8G", 2097152, "0.28"),
    ("12G", "12G", 2097152, "0.18"),
)

HEAP_LADDER_BY_LABEL: Dict[str, Tuple[str, str, int, str]] = {
    row[0]: row for row in FULL_HEAP_LADDER
}


def validate_stage_duration(
    stage_sec: int,
    allow_short_stage: bool = False,
    min_stage_sec: int = DEFAULT_MIN_STAGE_SEC,
) -> int:
    """Validate per-stage duration, enforcing >= 60s unless explicitly waived."""
    if stage_sec <= 0:
        raise ValueError(f"stage_sec must be > 0, got {stage_sec}")
    if not allow_short_stage and stage_sec < min_stage_sec:
        raise ValueError(
            f"stage_sec={stage_sec}s is below the minimum {min_stage_sec}s required "
            f"for steady-state destructive ceiling runs (pass --allow-short-stage for smoke tests)"
        )
    return int(stage_sec)


def filter_heap_ladder_for_ram(
    tier_labels: Sequence[str],
    effective_ram_bytes: int,
    ram_fraction: float = 0.85,
    allow_oversubscribe: bool = False,
) -> Tuple[List[str], List[Dict[str, Any]]]:
    """Filter requested heap tiers against effective host/container RAM.

    Returns `(runnable_tiers, skipped_entries)` while preserving input order.
    """
    runnable: List[str] = []
    skipped: List[Dict[str, Any]] = []
    max_allowed = (
        int(effective_ram_bytes * ram_fraction)
        if effective_ram_bytes > 0 and ram_fraction > 0.0
        else 0
    )
    for raw in tier_labels:
        label = raw.strip()
        if not label:
            continue
        tier_bytes = parse_size_bytes(label)
        if tier_bytes <= 0:
            raise ValueError(f"Invalid heap tier specification: {label!r}")
        if not allow_oversubscribe and max_allowed > 0 and tier_bytes > max_allowed:
            skipped.append(
                {
                    "tier": label,
                    "tier_bytes": tier_bytes,
                    "effective_ram_bytes": effective_ram_bytes,
                    "ram_cap_bytes": max_allowed,
                    "reason": (
                        f"heap {label} exceeds {int(round(ram_fraction * 100))}% of "
                        f"effective RAM ({effective_ram_bytes / (1024 ** 3):.2f} GiB)"
                    ),
                }
            )
        else:
            runnable.append(label)
    return runnable, skipped


@dataclass(frozen=True)
class SloThresholds:
    """SLO and health predicates for coarse, +10% fine, and <=99% recovery stages."""

    min_achieve_ratio: float = 0.85
    max_rt_p99_ms: float = 25.0
    max_stw_p99_ms: float = 1.0
    max_stw_max_ms: Optional[float] = None
    max_full_stw: int = 0
    max_errors: int = 0
    # Recovery stage (< 1 ms STW after backing off to <= 99% of ceiling).
    recovery_ratio: float = 0.95
    recovery_stw_max_ms: float = 1.0
    recovery_max_full_stw: int = 0
    recovery_min_achieve_ratio: float = 0.85

    def __post_init__(self) -> None:
        if not (0.0 < self.recovery_ratio <= 0.99):
            raise ValueError(
                f"recovery_ratio must be in (0.0, 0.99], got {self.recovery_ratio}"
            )
        if self.recovery_stw_max_ms <= 0.0:
            raise ValueError(
                f"recovery_stw_max_ms must be > 0, got {self.recovery_stw_max_ms}"
            )


@dataclass
class StepObservation:
    """Normalized telemetry captured for a single escalation or recovery stage."""

    phase: str
    multiplier: float
    target_rps: float = 0.0
    achieved_rps: float = 0.0
    concurrency: int = 0
    errors: int = 0
    p50_ms: float = 0.0
    p95_ms: float = 0.0
    p99_ms: float = 0.0
    p999_ms: float = 0.0
    max_rt_ms: float = 0.0
    stw_events: int = 0
    stw_p99_ms: float = 0.0
    stw_max_ms: float = 0.0
    work_max_ms: float = 0.0
    ttsp_max_ms: float = 0.0
    young_cnt: int = 0
    old_cnt: int = 0
    full_stw_count: int = 0
    alloc_stalls: int = 0
    alloc_stall_ms: float = 0.0
    alloc_stall_wait_ms: float = 0.0
    alloc_stall_assist_ms: float = 0.0
    rss_mb: float = 0.0
    rss_min_mb: float = 0.0
    rss_max_mb: float = 0.0
    minflt_peak_s: int = 0
    cpu_u_avg_pct: int = 0
    cpu_s_avg_pct: int = 0
    server_alive: bool = True
    corruptions: int = 0
    raw_err: str = ""
    driver_saturated: bool = False
    extra: Dict[str, Any] = field(default_factory=dict)


def evaluate_stage_slo(
    obs: StepObservation, slo: SloThresholds
) -> Tuple[bool, List[str]]:
    """Evaluate COARSE / FINE10 pass-fail predicates against `SloThresholds`."""
    reasons: List[str] = []
    if not obs.server_alive:
        reasons.append("server_died")
    if obs.corruptions != 0:
        reasons.append(f"corruptions={obs.corruptions}")
    if obs.errors > slo.max_errors:
        reasons.append(f"errors={obs.errors}")
    if (
        obs.target_rps > 0.0
        and slo.min_achieve_ratio > 0.0
        and obs.achieved_rps < slo.min_achieve_ratio * obs.target_rps
    ):
        reasons.append(
            f"qps_shortfall({obs.achieved_rps:.1f}<{slo.min_achieve_ratio * obs.target_rps:.1f})"
        )
    if slo.max_rt_p99_ms > 0.0 and obs.p99_ms > slo.max_rt_p99_ms:
        reasons.append(f"rt_p99={obs.p99_ms:.2f}ms>{slo.max_rt_p99_ms:g}ms")
    if obs.full_stw_count > slo.max_full_stw:
        reasons.append(f"full_stw={obs.full_stw_count}>{slo.max_full_stw}")
    if slo.max_stw_p99_ms > 0.0 and obs.stw_p99_ms > slo.max_stw_p99_ms:
        reasons.append(f"stw_p99={obs.stw_p99_ms:.3f}ms>{slo.max_stw_p99_ms:g}ms")
    if slo.max_stw_max_ms is not None and obs.stw_max_ms > slo.max_stw_max_ms:
        reasons.append(f"stw_max={obs.stw_max_ms:.3f}ms>{slo.max_stw_max_ms:g}ms")
    return len(reasons) == 0, reasons


def evaluate_recovery_slo(
    obs: StepObservation, slo: SloThresholds
) -> Tuple[bool, List[str]]:
    """Verify <= 99% post-cliff snap-back recovers sub-millisecond max STW."""
    reasons: List[str] = []
    if not obs.server_alive:
        reasons.append("server_died")
    if obs.corruptions != 0:
        reasons.append(f"corruptions={obs.corruptions}")
    if obs.errors > slo.max_errors:
        reasons.append(f"errors={obs.errors}")
    if obs.full_stw_count > slo.recovery_max_full_stw:
        reasons.append(
            f"recovery_full_stw={obs.full_stw_count}>{slo.recovery_max_full_stw}"
        )
    if (
        obs.target_rps > 0.0
        and slo.recovery_min_achieve_ratio > 0.0
        and obs.achieved_rps < slo.recovery_min_achieve_ratio * obs.target_rps
    ):
        reasons.append(
            f"recovery_qps_shortfall({obs.achieved_rps:.1f}<{slo.recovery_min_achieve_ratio * obs.target_rps:.1f})"
        )
    # PITFALL: Recovery must check *max* STW (not just p99) so a single > 1 ms
    # residual redline spike after load retreats fails the snap-back gate.
    if obs.stw_max_ms > slo.recovery_stw_max_ms:
        reasons.append(
            f"recovery_stw_max={obs.stw_max_ms:.3f}ms>{slo.recovery_stw_max_ms:g}ms"
        )
    return len(reasons) == 0, reasons


def _diagnostic_flags(obs: StepObservation) -> List[str]:
    flags: List[str] = []
    if obs.minflt_peak_s >= 5000:
        flags.append(f"PAGE_FAULT_STORM({obs.minflt_peak_s}/s)")
    if (
        obs.alloc_stall_ms >= 500.0
        and obs.alloc_stall_wait_ms >= 0.35 * obs.alloc_stall_ms
    ):
        flags.append(
            f"STALL_WAIT({obs.alloc_stall_wait_ms:.0f}/{obs.alloc_stall_ms:.0f}ms)"
        )
    return flags


class CeilingEscalator:
    """Uncapped 1x..Nx coarse -> +10% fine-step -> <=99% recovery state machine."""

    def __init__(
        self,
        slo: Optional[SloThresholds] = None,
        safety_max_coarse_mult: int = 100,
        allow_sub_1x_fine: bool = True,
        run_recovery: bool = True,
    ) -> None:
        if safety_max_coarse_mult < 0:
            raise ValueError(
                f"safety_max_coarse_mult must be >= 0 (0 = unlimited), got {safety_max_coarse_mult}"
            )
        self.slo = slo or SloThresholds()
        self.safety_max_coarse_mult = safety_max_coarse_mult
        self.allow_sub_1x_fine = allow_sub_1x_fine
        self.run_recovery = run_recovery

    def run(
        self,
        probe_fn: Callable[[str, float], StepObservation],
        restart_fn: Optional[Callable[[], bool]] = None,
        on_step: Optional[Callable[[Dict[str, Any]], None]] = None,
        on_phase_transition: Optional[Callable[[str, str], None]] = None,
    ) -> Dict[str, Any]:
        """Execute all three phases and return a JSON-serializable summary dict."""
        steps: List[Dict[str, Any]] = []
        last_coarse_pass = 0.0
        first_coarse_fail: Optional[float] = None
        hit_safety_cap = False
        server_alive = True

        def _record(phase: str, mult: float, is_recovery: bool = False) -> Dict[str, Any]:
            nonlocal server_alive
            obs = probe_fn(phase, mult)
            obs.phase = phase
            obs.multiplier = round(mult, 3)
            server_alive = obs.server_alive
            if is_recovery:
                passed, reasons = evaluate_recovery_slo(obs, self.slo)
            else:
                passed, reasons = evaluate_stage_slo(obs, self.slo)
            rec = asdict(obs)
            rec["passed"] = passed
            rec["reasons"] = reasons
            rec["diag_flags"] = _diagnostic_flags(obs)
            steps.append(rec)
            if on_step is not None:
                on_step(rec)
            return rec

        # Phase 1: Uncapped coarse climb (1x, 2x, 3x, 4x, ...).
        k = 1
        while True:
            if self.safety_max_coarse_mult > 0 and k > self.safety_max_coarse_mult:
                hit_safety_cap = True
                break
            rec = _record("COARSE", float(k))
            if rec["passed"]:
                last_coarse_pass = float(k)
                if rec.get("driver_saturated"):
                    hit_safety_cap = True
                    break
                k += 1
            else:
                first_coarse_fail = float(k)
                break

        # Phase 2: Back off to `last_coarse_pass` and localize in exact +0.1x (+10%) steps.
        fine_ceiling = last_coarse_pass
        first_fine_fail = first_coarse_fail
        can_enter_fine = (
            first_coarse_fail is not None
            and (last_coarse_pass >= 1.0 or self.allow_sub_1x_fine)
        )
        if can_enter_fine:
            if not server_alive:
                if restart_fn is not None:
                    server_alive = bool(restart_fn())
                else:
                    can_enter_fine = False

        if can_enter_fine and first_coarse_fail is not None:
            if on_phase_transition is not None:
                on_phase_transition(
                    "FINE10",
                    f"Coarse cliff hit at {first_coarse_fail:.1f}x; backing off to "
                    f"{last_coarse_pass:.1f}x and stepping +10% (+0.1x)",
                )
            # PITFALL: Compute fine multipliers in integer tenths to avoid IEEE-754
            # representation drift (e.g. 3.0 + 3 * 0.1 = 3.3000000000000003).
            base_tenths = int(round(last_coarse_pass * 10))
            for step10 in range(1, 10):
                mult = (base_tenths + step10) / 10.0
                rec = _record("FINE10", mult)
                if rec["passed"]:
                    fine_ceiling = mult
                else:
                    first_fine_fail = mult
                    break

        # Phase 3: Recovery snap-back at <= 99% of fine ceiling multiplier.
        recovery_summary: Dict[str, Any] = {
            "executed": False,
            "multiplier": 0.0,
            "passed": False,
            "stw_max_ms": 0.0,
            "stw_p99_ms": 0.0,
            "full_stw_count": 0,
            "errors": 0,
            "reasons": [],
        }
        if self.run_recovery and fine_ceiling > 0.0:
            can_recover = server_alive
            if not can_recover and restart_fn is not None:
                can_recover = bool(restart_fn())
                server_alive = can_recover
            if can_recover:
                rec_mult = round(fine_ceiling * self.slo.recovery_ratio, 3)
                if on_phase_transition is not None:
                    on_phase_transition(
                        "RECOVERY",
                        f"Stepping back to {rec_mult:.3f}x "
                        f"({int(round(self.slo.recovery_ratio * 100))}% of {fine_ceiling:.1f}x ceiling) "
                        f"to verify STW <= {self.slo.recovery_stw_max_ms:g}ms snap-back",
                    )
                rec = _record("RECOVERY", rec_mult, is_recovery=True)
                recovery_summary = {
                    "executed": True,
                    "multiplier": rec_mult,
                    "passed": bool(rec["passed"]),
                    "stw_max_ms": float(rec["stw_max_ms"]),
                    "stw_p99_ms": float(rec["stw_p99_ms"]),
                    "full_stw_count": int(rec["full_stw_count"]),
                    "errors": int(rec["errors"]),
                    "reasons": list(rec["reasons"]),
                }
            else:
                recovery_summary["reasons"] = ["server_unavailable_for_recovery"]

        return {
            "coarse_pass_multiplier": last_coarse_pass,
            "first_coarse_failure": first_coarse_fail,
            "hit_safety_cap": hit_safety_cap,
            "fine_ceiling_multiplier": fine_ceiling,
            "first_fine_failure": first_fine_fail,
            "max_sustainable_multiplier": fine_ceiling,
            "recovery": recovery_summary,
            "steps": steps,
        }


def parse_ghz_json_output(raw_text: str) -> Dict[str, Any]:
    """Parse `ghz --format json` stdout into normalized latency/RPS/error metrics."""
    empty: Dict[str, Any] = {
        "parsed": False,
        "count": 0,
        "ok_count": 0,
        "errors": 0,
        "rps": 0.0,
        "avg_ms": 0.0,
        "p50_ms": 0.0,
        "p95_ms": 0.0,
        "p99_ms": 0.0,
        "p999_ms": 0.0,
        "max_ms": 0.0,
        "status_distribution": {},
        "error_distribution": {},
    }
    text = raw_text.strip()
    if not text:
        return empty
    # Tolerate any leading log line before the JSON object.
    brace = text.find("{")
    if brace < 0:
        return empty
    try:
        j = json.loads(text[brace:])
    except ValueError:
        return empty
    if not isinstance(j, dict) or "count" not in j:
        return empty

    count = int(j.get("count", 0) or 0)
    status_dist = j.get("statusCodeDistribution") or {}
    err_dist = j.get("errorDistribution") or {}
    ok_count = int(status_dist.get("OK", 0) or 0)
    err_sum = sum(int(v or 0) for v in err_dist.values())
    non_ok = max(0, count - ok_count) if count > 0 else 0
    errors = max(non_ok, err_sum)

    lat_map: Dict[float, float] = {}
    for item in j.get("latencyDistribution") or []:
        if not isinstance(item, dict):
            continue
        try:
            p_key = round(float(item["percentage"]), 1)
            lat_ms = float(item["latency"]) / 1e6
        except (KeyError, TypeError, ValueError):
            continue
        lat_map[p_key] = lat_ms

    return {
        "parsed": True,
        "count": count,
        "ok_count": ok_count,
        "errors": errors,
        "rps": round(float(j.get("rps", 0.0) or 0.0), 2),
        "avg_ms": round(float(j.get("average", 0.0) or 0.0) / 1e6, 3),
        "p50_ms": round(lat_map.get(50.0, 0.0), 3),
        "p95_ms": round(lat_map.get(95.0, 0.0), 3),
        "p99_ms": round(lat_map.get(99.0, 0.0), 3),
        "p999_ms": round(lat_map.get(99.9, lat_map.get(99.0, 0.0)), 3),
        "max_ms": round(float(j.get("slowest", 0.0) or 0.0) / 1e6, 3),
        "status_distribution": dict(status_dist),
        "error_distribution": dict(err_dist),
    }


def parse_gc_csv_delta(
    csv_path: Path, start_row: int, min_start_ns: int = 0
) -> Tuple[int, Dict[str, Any]]:
    """Parse Helix `GC_STATS_FILE` rows strictly after `start_row` (1-based data index).

    When `min_start_ns > 0`, skips events whose monotonic `start_ns` timestamp
    (`row[2]`) precedes `min_start_ns` so late-flushed rows from a prior stage
    never contaminate FINE10 or RECOVERY telemetry.

    Matches `HelixSynchronizer.c` CSV columns:
      `event_type,phase,start_ns,ttsp_ns,work_ns,time_ns`
      (`alloc_stall,<cause>,<start_ns>,<cpu_ns>,<assist_ns>,<wall_ns>`)
    """
    empty: Dict[str, Any] = {
        "stw_events": 0,
        "young_cnt": 0,
        "old_cnt": 0,
        "old_mark_cnt": 0,
        "old_group_cnt": 0,
        "full_stw_count": 0,
        "stw_p99_ms": 0.0,
        "stw_max_ms": 0.0,
        "work_max_ms": 0.0,
        "ttsp_max_ms": 0.0,
        "ttsp_max_us": 0.0,
        "alloc_stalls": 0,
        "alloc_stall_ms": 0.0,
        "alloc_stall_assist_ms": 0.0,
        "alloc_stall_wait_ms": 0.0,
        "satb_fallbacks": 0,
        "malformed_rows": 0,
    }
    if not csv_path.exists():
        return start_row, empty

    stw_tot: List[float] = []
    stw_wrk: List[float] = []
    stw_ttsp: List[float] = []
    young_cnt = 0
    old_cnt = 0
    old_mark_cnt = 0
    old_group_cnt = 0
    full_cnt = 0
    alloc_stalls = 0
    alloc_stall_ms = 0.0
    alloc_stall_assist_ms = 0.0
    satb_fallbacks = 0
    malformed = 0

    data_row_idx = 0
    with csv_path.open("r", errors="replace") as fp:
        for raw_line in fp:
            # PITFALL: A live server appends to GC_STATS_FILE concurrently. Only
            # advance the cursor over newline-terminated rows so a half-flushed
            # trailing line is deferred to the next stage delta instead of lost.
            if not raw_line.endswith("\n"):
                break
            row = next(csv.reader([raw_line]), [])
            if not row:
                continue
            ev_type = row[0].strip()
            if ev_type == "event_type":
                continue
            data_row_idx += 1
            if data_row_idx <= start_row:
                continue
            if ev_type not in (
                "stw_pause",
                "concurrent_phase",
                "satb_fallback",
                "gc_summary",
                "alloc_stall",
            ):
                continue
            if len(row) < 6:
                malformed += 1
                continue
            phase = row[1].strip()
            try:
                ev_start_ns = int(row[2].strip())
                ttsp_ns = int(row[3].strip())
                work_ns = int(row[4].strip())
                tot_ns = int(row[5].strip())
            except ValueError:
                malformed += 1
                continue
            if ttsp_ns < 0 or work_ns < 0 or tot_ns < 0:
                malformed += 1
                continue
            if min_start_ns > 0 and ev_start_ns > 0 and ev_start_ns < min_start_ns:
                continue

            if ev_type == "satb_fallback":
                satb_fallbacks += 1
            elif ev_type == "alloc_stall":
                alloc_stalls += 1
                t_ms = tot_ns / 1e6
                alloc_stall_ms += t_ms
                alloc_stall_assist_ms += min(t_ms, work_ns / 1e6)
            elif ev_type == "stw_pause":
                stw_tot.append(tot_ns / 1e6)
                stw_wrk.append(work_ns / 1e6)
                stw_ttsp.append(ttsp_ns / 1e6)
                if phase == "full_stw":
                    full_cnt += 1
                elif phase == "young_stw":
                    young_cnt += 1
                else:
                    old_cnt += 1
                    if phase == "old_mark_stw":
                        old_mark_cnt += 1
                    elif phase == "old_group_stw":
                        old_group_cnt += 1

    ttsp_max_ms = max(stw_ttsp) if stw_ttsp else 0.0
    return data_row_idx, {
        "stw_events": len(stw_tot),
        "young_cnt": young_cnt,
        "old_cnt": old_cnt,
        "old_mark_cnt": old_mark_cnt,
        "old_group_cnt": old_group_cnt,
        "full_stw_count": full_cnt,
        "stw_p99_ms": round(pct(stw_tot, 0.99), 3) if stw_tot else 0.0,
        "stw_max_ms": round(max(stw_tot), 3) if stw_tot else 0.0,
        "work_max_ms": round(max(stw_wrk), 3) if stw_wrk else 0.0,
        "ttsp_max_ms": round(ttsp_max_ms, 3),
        "ttsp_max_us": round(ttsp_max_ms * 1000.0, 1),
        "alloc_stalls": alloc_stalls,
        "alloc_stall_ms": round(alloc_stall_ms, 1),
        "alloc_stall_assist_ms": round(alloc_stall_assist_ms, 1),
        "alloc_stall_wait_ms": round(max(0.0, alloc_stall_ms - alloc_stall_assist_ms), 1),
        "satb_fallbacks": satb_fallbacks,
        "malformed_rows": malformed,
    }


class ProcStatSampler:
    """Cross-platform 1 Hz RSS & Linux `/proc/<pid>/stat` page-fault/CPU sampler."""

    def __init__(self, pid: int, interval_s: float = 1.0) -> None:
        self.pid = pid
        self.interval_s = max(0.2, interval_s)
        self._stop = threading.Event()
        self._lock = threading.Lock()
        self._minflt_rates: List[float] = []
        self._rss_samples: List[float] = []
        self._cpu_u_rates: List[float] = []
        self._cpu_s_rates: List[float] = []
        self._ticks_per_sec = float(os.sysconf("SC_CLK_TCK")) if hasattr(os, "sysconf") else 100.0
        self._thread = threading.Thread(target=self._run, daemon=True)

    def start(self) -> None:
        self._thread.start()

    def stop(self) -> None:
        self._stop.set()
        self._thread.join(timeout=2.0)

    def reset_window(self) -> None:
        with self._lock:
            self._minflt_rates.clear()
            self._rss_samples.clear()
            self._cpu_u_rates.clear()
            self._cpu_s_rates.clear()

    def snapshot_window(self) -> Dict[str, Any]:
        with self._lock:
            mf = list(self._minflt_rates)
            rs = list(self._rss_samples)
            cu = list(self._cpu_u_rates)
            cs = list(self._cpu_s_rates)
            self._minflt_rates.clear()
            self._rss_samples.clear()
            self._cpu_u_rates.clear()
            self._cpu_s_rates.clear()
        return {
            "minflt_peak_s": int(round(max(mf))) if mf else 0,
            "minflt_avg_s": int(round(sum(mf) / len(mf))) if mf else 0,
            "rss_min_mb": round(min(rs), 1) if rs else 0.0,
            "rss_max_mb": round(max(rs), 1) if rs else 0.0,
            "cpu_u_avg_pct": int(round(sum(cu) / len(cu))) if cu else 0,
            "cpu_s_avg_pct": int(round(sum(cs) / len(cs))) if cs else 0,
        }

    def _run(self) -> None:
        prev: Optional[Tuple[float, int, int, int]] = None
        proc_stat = Path(f"/proc/{self.pid}/stat")
        has_proc = proc_stat.exists()
        while not self._stop.is_set():
            rss = sample_rss_mb(self.pid)
            if has_proc:
                try:
                    raw = proc_stat.read_text(errors="replace")
                    rparen = raw.rfind(")")
                    if rparen < 0:
                        break
                    parts = raw[rparen + 2 :].split()
                    minflt = int(parts[7])
                    ut = int(parts[11])
                    st = int(parts[12])
                    now = time.monotonic()
                    if prev is not None:
                        dt = max(0.1, now - prev[0])
                        scale = 100.0 / max(1.0, self._ticks_per_sec)
                        with self._lock:
                            self._minflt_rates.append((minflt - prev[1]) / dt)
                            self._cpu_u_rates.append(((ut - prev[2]) / dt) * scale)
                            self._cpu_s_rates.append(((st - prev[3]) / dt) * scale)
                            if rss > 0.0:
                                self._rss_samples.append(rss)
                    elif rss > 0.0:
                        with self._lock:
                            self._rss_samples.append(rss)
                    prev = (now, minflt, ut, st)
                except (OSError, IndexError, ValueError):
                    break
            else:
                if rss <= 0.0:
                    # Non-Linux fallback: check process liveness before exiting loop.
                    try:
                        os.kill(self.pid, 0)
                    except OSError:
                        break
                else:
                    with self._lock:
                        self._rss_samples.append(rss)
            self._stop.wait(self.interval_s)


def run_self_test() -> None:
    """Deterministic unit verification of escalator state machine, parsers, and guards."""
    # 1. Stage duration >= 60s guard.
    assert validate_stage_duration(60) == 60
    assert validate_stage_duration(120) == 120
    try:
        validate_stage_duration(59, allow_short_stage=False)
        raise AssertionError("expected ValueError for stage_sec < 60")
    except ValueError:
        pass
    assert validate_stage_duration(5, allow_short_stage=True) == 5

    # 2. Unbounded coarse climb past 200% (1x -> 2x -> 3x -> 4x -> 5x fail)
    #    followed by exact +10% fine localization (4.1 -> 4.2 -> 4.3 -> 4.4 fail => 4.3x)
    #    and <= 99% recovery (< 1.0 ms STW pass).
    seen_calls: List[Tuple[str, float]] = []

    def probe_cliff_4_35(phase: str, mult: float) -> StepObservation:
        seen_calls.append((phase, round(mult, 3)))
        if phase == "RECOVERY":
            return StepObservation(
                phase=phase,
                multiplier=mult,
                target_rps=1000.0 * mult,
                achieved_rps=1000.0 * mult,
                p99_ms=4.2,
                stw_p99_ms=0.45,
                stw_max_ms=0.72,
                full_stw_count=0,
            )
        if mult <= 4.35:
            return StepObservation(
                phase=phase,
                multiplier=mult,
                target_rps=1000.0 * mult,
                achieved_rps=980.0 * mult,
                p99_ms=8.5,
                stw_p99_ms=0.52,
                stw_max_ms=0.88,
                full_stw_count=0,
            )
        return StepObservation(
            phase=phase,
            multiplier=mult,
            target_rps=1000.0 * mult,
            achieved_rps=600.0 * mult,
            p99_ms=45.0,
            stw_p99_ms=1.8,
            stw_max_ms=2.4,
            full_stw_count=1,
        )

    esc = CeilingEscalator(SloThresholds(recovery_ratio=0.95, recovery_stw_max_ms=1.0))
    res = esc.run(probe_cliff_4_35)
    assert res["coarse_pass_multiplier"] == 4.0, res
    assert res["first_coarse_failure"] == 5.0, res
    assert res["fine_ceiling_multiplier"] == 4.3, res
    assert res["first_fine_failure"] == 4.4, res
    assert res["recovery"]["executed"] is True, res
    assert res["recovery"]["passed"] is True, res
    assert math.isclose(res["recovery"]["multiplier"], 4.085, abs_tol=1e-6), res
    assert seen_calls == [
        ("COARSE", 1.0),
        ("COARSE", 2.0),
        ("COARSE", 3.0),
        ("COARSE", 4.0),
        ("COARSE", 5.0),
        ("FINE10", 4.1),
        ("FINE10", 4.2),
        ("FINE10", 4.3),
        ("FINE10", 4.4),
        ("RECOVERY", 4.085),
    ], seen_calls

    # 3. Destructive crash at 4x with restart_fn -> fine backoff 3.1..3.3 -> recovery fail (> 1 ms STW).
    restarts = [0]

    def probe_crash_at_4(phase: str, mult: float) -> StepObservation:
        if phase == "COARSE" and mult >= 4.0:
            return StepObservation(phase=phase, multiplier=mult, server_alive=False, errors=1)
        if phase == "RECOVERY":
            # Simulate failed recovery snap-back (max STW 1.45 ms > 1.0 ms).
            return StepObservation(
                phase=phase,
                multiplier=mult,
                target_rps=1000.0 * mult,
                achieved_rps=1000.0 * mult,
                stw_p99_ms=0.80,
                stw_max_ms=1.45,
                full_stw_count=0,
            )
        ok = mult <= 3.3
        return StepObservation(
            phase=phase,
            multiplier=mult,
            target_rps=1000.0 * mult,
            achieved_rps=(960.0 if ok else 500.0) * mult,
            p99_ms=9.0 if ok else 40.0,
            stw_p99_ms=0.50 if ok else 1.50,
            stw_max_ms=0.80 if ok else 2.20,
        )

    def fake_restart() -> bool:
        restarts[0] += 1
        return True

    res2 = esc.run(probe_crash_at_4, restart_fn=fake_restart)
    assert restarts[0] == 1, restarts
    assert res2["coarse_pass_multiplier"] == 3.0, res2
    assert res2["fine_ceiling_multiplier"] == 3.3, res2
    assert res2["first_fine_failure"] == 3.4, res2
    assert res2["recovery"]["executed"] is True and res2["recovery"]["passed"] is False, res2
    assert any("recovery_stw_max" in r for r in res2["recovery"]["reasons"]), res2

    # 4. Immediate 1x failure with allow_sub_1x_fine=False -> graceful 0.0x ceiling.
    esc_no_sub = CeilingEscalator(allow_sub_1x_fine=False)
    res3 = esc_no_sub.run(
        lambda ph, m: StepObservation(phase=ph, multiplier=m, errors=5, server_alive=True)
    )
    assert res3["coarse_pass_multiplier"] == 0.0, res3
    assert res3["fine_ceiling_multiplier"] == 0.0, res3
    assert res3["recovery"]["executed"] is False, res3

    # 5. Sub-1x fine localization when 1x fails due to SLO (cliff at 0.6x).
    res4 = CeilingEscalator().run(
        lambda ph, m: StepObservation(
            phase=ph,
            multiplier=m,
            target_rps=1000.0 * m,
            achieved_rps=(1000.0 if m <= 0.65 else 400.0) * m,
            stw_p99_ms=0.4,
            stw_max_ms=0.6,
        )
    )
    assert res4["coarse_pass_multiplier"] == 0.0, res4
    assert res4["fine_ceiling_multiplier"] == 0.6, res4
    assert res4["first_fine_failure"] == 0.7, res4
    assert res4["recovery"]["passed"] is True, res4

    # 6. 16M..12G RAM-bounded ladder filtering.
    all_labels = [row[0] for row in FULL_HEAP_LADDER]
    assert all_labels[0] == "16M" and all_labels[-1] == "12G" and len(all_labels) == 11
    run_8g, skip_8g = filter_heap_ladder_for_ram(all_labels, 8 * (1024 ** 3), ram_fraction=0.85)
    assert "4G" in run_8g and "8G" not in run_8g and "12G" not in run_8g
    assert [s["tier"] for s in skip_8g] == ["8G", "12G"]
    run_all, skip_none = filter_heap_ladder_for_ram(
        all_labels, 8 * (1024 ** 3), allow_oversubscribe=True
    )
    assert run_all == all_labels and not skip_none

    # 7. ghz JSON parser (OK + error distribution + ns->ms conversion).
    ghz_sample = json.dumps(
        {
            "count": 12000,
            "rps": 2000.45,
            "average": 1_500_000,
            "slowest": 18_250_000,
            "statusCodeDistribution": {"OK": 11997, "Unavailable": 3},
            "errorDistribution": {"rpc error: code = Unavailable": 3},
            "latencyDistribution": [
                {"percentage": 50, "latency": 1_100_000},
                {"percentage": 95, "latency": 3_200_000},
                {"percentage": 99, "latency": 6_400_000},
                {"percentage": 99.9, "latency": 12_800_000},
            ],
        }
    )
    gp = parse_ghz_json_output(ghz_sample)
    assert gp["parsed"] is True and gp["count"] == 12000 and gp["errors"] == 3, gp
    assert math.isclose(gp["p50_ms"], 1.1, abs_tol=1e-3), gp
    assert math.isclose(gp["p99_ms"], 6.4, abs_tol=1e-3), gp
    assert math.isclose(gp["p999_ms"], 12.8, abs_tol=1e-3), gp
    assert math.isclose(gp["max_ms"], 18.25, abs_tol=1e-3), gp
    assert parse_ghz_json_output("")["parsed"] is False

    # 8. Incremental GC_STATS_FILE delta parser across two stages.
    with tempfile.TemporaryDirectory() as td:
        csv_p = Path(td) / "gc.csv"
        csv_p.write_text(
            "event_type,phase,start_ns,ttsp_ns,work_ns,time_ns\n"
            "stw_pause,young_stw,1000,50000,300000,350000\n"
            "stw_pause,old_mark_stw,2000,60000,400000,460000\n"
            "alloc_stall,young_gc,3000,100000,2000000,5000000\n"
        )
        cur1, d1 = parse_gc_csv_delta(csv_p, 0)
        assert cur1 == 3 and d1["stw_events"] == 2 and d1["young_cnt"] == 1 and d1["old_cnt"] == 1, d1
        assert math.isclose(d1["stw_max_ms"], 0.46, abs_tol=1e-3), d1
        assert d1["alloc_stalls"] == 1 and math.isclose(d1["alloc_stall_wait_ms"], 3.0, abs_tol=1e-2), d1
        with csv_p.open("a") as fp:
            fp.write("stw_pause,full_stw,4000,80000,1200000,128")
        cur_mid, d_mid = parse_gc_csv_delta(csv_p, cur1)
        assert cur_mid == cur1 and d_mid["stw_events"] == 0, (cur_mid, d_mid)
        with csv_p.open("a") as fp:
            fp.write("0000\n")
        cur2, d2 = parse_gc_csv_delta(csv_p, cur_mid)
        assert cur2 == 4 and d2["stw_events"] == 1 and d2["full_stw_count"] == 1, d2
        assert math.isclose(d2["stw_max_ms"], 1.28, abs_tol=1e-3), d2

    print(
        "[PASS] bench/helix/lib/escalator.py self-test verified "
        "(>=60s guard, uncapped 1x..Nx -> +10% fine backoff, crash restart, "
        "<=99% recovery <1ms STW pass/fail, 16M..12G RAM filter, ghz JSON, GC CSV delta)."
    )


def main() -> int:
    if "--self-test" in sys.argv[1:]:
        run_self_test()
        return 0
    print("Usage: python3 bench/helix/lib/escalator.py --self-test")
    return 0


if __name__ == "__main__":
    sys.exit(main())
