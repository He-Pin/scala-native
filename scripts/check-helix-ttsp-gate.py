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
"""Helix GC Forensic STW/TTSP Diagnostic Analyzer & CI Regression Gate.

Modes:
  1. `--self-test`:
     Runs deterministic synthetic CSV + `[HELIX_DIAG_*]` classification and
     fail-closed regression-gate unit tests (zero external binaries needed;
     wired into `scripts/check-helix-static-gates.sh`).
  2. `--analyze-dir <dir>`:
     Parses all `*.gc.csv` and `*.stderr.log` artifacts in `<dir>`, correlates
     slow STW pauses with phase-matched `[HELIX_DIAG_STW/IY/FY/RY/IM/FM/FG/SATB]`
     forensic breakdowns, detects zero-CSet STW storms
     (`ANOMALY_ZERO_CSET_STORM`), and emits a ranked root-cause attribution
     table + optional JSON report.
  3. `--run-gate`:
     Executes repeatable multi-round gRPC stress scenes (`echo`, `nested`
     [`order`], `server_stream` [`stream`]) with `GC_HELIX_DIAG_STW_US`
     forensics enabled, enforces fail-closed STW p99 / `ttsp_max` / `work_max`
     / zero-`full_stw` / zero-storm / zero-crash / CRDT-telemetry red lines,
     and optionally compares against `--baseline-json` to block throughput or
     latency regressions on protected scenes (e.g. `echo_c32`).
"""

from collections import Counter, defaultdict
import argparse
import csv
import hashlib
import heapq
import json
import math
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Optional, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
BENCH_ROOT = REPO_ROOT / "bench" / "helix"
if str(BENCH_ROOT) not in sys.path:
    sys.path.append(str(BENCH_ROOT))
if str(BENCH_ROOT / "suites") not in sys.path:
    sys.path.append(str(BENCH_ROOT / "suites"))

from lib.common import (  # noqa: E402
    BENCH_EXIT_INCONCLUSIVE,
    check_quiet_host,
    find_stale_helix_binaries,
    parse_gc_stats_csv,
    parse_helix_memory_summary,
    parse_helix_skew_warnings,
    probe_host_cpu_budget,
    sanitize_helix_bench_env,
)


_KV_RE = re.compile(r"([A-Za-z0-9_]+)=([^\s\)\],;]+)")
_DIAG_TAG_RE = re.compile(r"\[(HELIX_DIAG_[A-Z0-9_]+)\]")
_RESERVED_KEYS: Set[str] = {"tag", "raw", "sub"}
_NUMERIC_DIAG_KEYS: Set[str] = {
    "total",
    "ttsp",
    "work",
    "preRel",
    "disarm",
    "wake",
    "post",
    "lock",
    "mach",
    "arm",
    "heavy",
    "poll",
    "maxStrag",
    "join",
    "evac",
    "rescue",
    "weak",
    "coOld",
    "reclaim",
    "roots",
    "prep",
    "cset",
    "retire",
    "regions",
    "wait",
    "emPin",
    "abort",
    "drains",
    "steals",
    "satb",
    "vt",
    "defer",
    "defCount",
    "fmUnits",
    "empty",
    "cycle",
    "cards",
    "copyKB",
    "promoKB",
    "partial",
    "fullScan",
    "pinY",
    "permPinOld",
    "old",
    "free",
    "resY",
    "survPm",
    "edenW",
    "yc",
    "totalPromoKB",
    "wall",
    "cpu",
    "youngWait",
    "oldWait",
    "assist",
    "spec",
    "skip",
    "res",
    "stwW",
    "wBuckets",
    "stalled",
    "chase",
}
_COMPATIBLE_SUB_TAGS: Dict[str, Set[str]] = {
    "young_stw": {"HELIX_DIAG_IY", "HELIX_DIAG_FY", "HELIX_DIAG_RY"},
    "old_mark_stw": {"HELIX_DIAG_IM", "HELIX_DIAG_FM"},
    "old_group_stw": {"HELIX_DIAG_FG"},
}
_FATAL_ANOMALY_PREFIXES: Tuple[str, ...] = (
    "NOT_READY",
    "CRASH",
    "LOADGEN_",
    "MISMATCHES",
    "SKEW_WARNS",
    "MISSING_GC_STATS",
)


def _parse_num(raw: str) -> Any:
    s = raw.strip().rstrip(",")
    scale = 1.0
    if s.endswith("ms"):
        s = s[:-2]
    elif s.endswith("us"):
        s = s[:-2]
        scale = 1e-3
    elif s.endswith("ns"):
        s = s[:-2]
        scale = 1e-6
    if "/" in s:
        parts = s.split("/", 1)
        try:
            return [int(parts[0]), int(parts[1])]
        except ValueError:
            return s
    try:
        if "." in s or scale != 1.0:
            v = float(s) * scale
            return v if math.isfinite(v) else raw
        return int(s)
    except ValueError:
        return s


def _as_float(val: Any, default: float = 0.0) -> float:
    if isinstance(val, (int, float)) and not isinstance(val, bool):
        f = float(val)
        return f if math.isfinite(f) else default
    if isinstance(val, str):
        parsed = _parse_num(val)
        if isinstance(parsed, (int, float)) and not isinstance(parsed, bool):
            f = float(parsed)
            return f if math.isfinite(f) else default
    return default


def _as_int(val: Any, default: int = 0) -> int:
    if isinstance(val, bool):
        return default
    if isinstance(val, int):
        return val
    if isinstance(val, float) and math.isfinite(val):
        return int(val)
    if isinstance(val, list) and val and isinstance(val[0], int):
        return val[0]
    if isinstance(val, str):
        try:
            return int(val.strip())
        except ValueError:
            return default
    return default


def _is_compatible_sub_diag(stw_ev: Dict[str, Any], sub_tag: str) -> bool:
    phase = str(stw_ev.get("phase", ""))
    allowed = _COMPATIBLE_SUB_TAGS.get(phase)
    if allowed is None:
        return False
    return sub_tag in allowed


MAX_STORED_DIAG_EVENTS = 64


def _empty_telemetry() -> Dict[str, Any]:
    return {
        "stw_count": 0,
        "first_act_zero": 0,
        "first_act_zero_armed": 0,
        "trap_armed": 0,
        "arm_sum_ms": 0.0,
        "arm_max_ms": 0.0,
        "heavy_sum_ms": 0.0,
        "heavy_max_ms": 0.0,
        "disarm_sum_ms": 0.0,
        "disarm_max_ms": 0.0,
        "poll_sum_ms": 0.0,
        "poll_max_ms": 0.0,
        "work_sum_ms": 0.0,
        "work_max_ms": 0.0,
        "em_pin_events": 0,
        "em_pin_max": 0,
        "rescue_sum_ms": 0.0,
        "rescue_max_ms": 0.0,
        "roots_max_ms": 0.0,
        "parallel_skew_events": 0,
        "card_scan_skew_events": 0,
        "skew_max_if": 0.0,
        "skew_max_worker_cards": 0,
        "yc_diag_count": 0,
        "yc_partial_count": 0,
        "yc_card_storm_count": 0,
        "yc_pinned_old_bloat_events": 0,
        "yc_reserve_pinch_events": 0,
        "yc_max_cards": 0,
        "yc_max_full_scan": 0,
        "yc_max_perm_pin_old": 0,
        "yc_max_cycle_ms": 0.0,
        "yc_count_max": 0,
        "yc_total_promo_kb_max": 0,
        "alloc_stall_count": 0,
        "alloc_stall_sum_ms": 0.0,
        "alloc_stall_max_ms": 0.0,
        "alloc_stall_young_wait_sum_ms": 0.0,
        "alloc_stall_old_wait_sum_ms": 0.0,
        "alloc_stall_assist_sum_ms": 0.0,
        "alloc_stall_throttled_events": 0,
        "join_oversubscribed_skipped_specials_events": 0,
        "csv_young_conc_p99_ms": 0.0,
        "csv_old_mark_p99_ms": 0.0,
        "csv_old_group_p99_ms": 0.0,
        "csv_alloc_stall_p99_ms": 0.0,
        "same_bucket_stack_events": 0,
        "stalled_thrash_events": 0,
        "stalled_max": 0,
        "crdt_diag_count": 0,
        "crdt_active_cards": 0,
        "crdt_1_2_cards": 0,
        "crdt_overflow_cards": 0,
        "crdt_max_build_rset_ms": 0.0,
    }


def _merge_telemetry(dst: Dict[str, Any], src: Dict[str, Any]) -> None:
    for k in (
        "stw_count",
        "first_act_zero",
        "first_act_zero_armed",
        "trap_armed",
        "em_pin_events",
        "parallel_skew_events",
        "card_scan_skew_events",
        "yc_diag_count",
        "yc_partial_count",
        "yc_card_storm_count",
        "yc_pinned_old_bloat_events",
        "yc_reserve_pinch_events",
        "alloc_stall_count",
        "alloc_stall_throttled_events",
        "join_oversubscribed_skipped_specials_events",
        "same_bucket_stack_events",
        "stalled_thrash_events",
        "crdt_diag_count",
        "crdt_active_cards",
        "crdt_1_2_cards",
        "crdt_overflow_cards",
    ):
        dst[k] = int(dst.get(k, 0)) + int(src.get(k, 0))
    for k in (
        "arm_sum_ms",
        "heavy_sum_ms",
        "disarm_sum_ms",
        "poll_sum_ms",
        "work_sum_ms",
        "rescue_sum_ms",
        "alloc_stall_sum_ms",
        "alloc_stall_young_wait_sum_ms",
        "alloc_stall_old_wait_sum_ms",
        "alloc_stall_assist_sum_ms",
    ):
        dst[k] = round(float(dst.get(k, 0.0)) + float(src.get(k, 0.0)), 6)
    for k in (
        "arm_max_ms",
        "heavy_max_ms",
        "disarm_max_ms",
        "poll_max_ms",
        "work_max_ms",
        "rescue_max_ms",
        "roots_max_ms",
        "skew_max_if",
        "yc_max_cycle_ms",
        "alloc_stall_max_ms",
        "csv_young_conc_p99_ms",
        "csv_old_mark_p99_ms",
        "csv_old_group_p99_ms",
        "csv_alloc_stall_p99_ms",
        "crdt_max_build_rset_ms",
    ):
        dst[k] = max(float(dst.get(k, 0.0)), float(src.get(k, 0.0)))
    for k in (
        "em_pin_max",
        "skew_max_worker_cards",
        "yc_max_cards",
        "yc_max_full_scan",
        "yc_max_perm_pin_old",
        "yc_count_max",
        "yc_total_promo_kb_max",
        "stalled_max",
    ):
        dst[k] = max(int(dst.get(k, 0)), int(src.get(k, 0)))


def parse_diag_stderr(
    stderr_path: Path, max_stored: int = MAX_STORED_DIAG_EVENTS
) -> Dict[str, Any]:
    """Parse `[HELIX_DIAG_*]` forensic lines in streaming O(1) bounded memory.

    Retains the top `max_stored` worst `total_ms` STW exemplars via a bounded
    min-heap while accumulating sub-component telemetry across every event.
    """
    worst_heap: List[Tuple[float, int, Dict[str, Any]]] = []
    seq_no = 0
    causes: Counter = Counter()
    telem = _empty_telemetry()
    stw_total = 0
    sub_total = 0
    satb_fallbacks = 0
    diag_parse_errors = 0
    if not stderr_path.exists():
        return {
            "stw_diags": [],
            "stw_diag_count": 0,
            "sub_diag_count": 0,
            "satb_fallback_count": 0,
            "diag_parse_errors": 0,
            "causes": causes,
            "telemetry": telem,
            "mem_summary": None,
        }

    pending_by_phase: Dict[str, Dict[str, Any]] = {}
    known_phases = {"young_stw", "old_mark_stw", "old_group_stw", "full_stw", "stw"}

    def _finalize_stw(ev: Dict[str, Any]) -> None:
        nonlocal seq_no
        cause = classify_diag_event(ev)
        causes[cause] += 1
        ev["cause"] = cause
        if cause == "WORK_STW_JOIN_OVERSUBSCRIBED_SKIPPED_SPECIALS":
            telem["join_oversubscribed_skipped_specials_events"] += 1

        arm_ms = _as_float(ev.get("arm", 0.0))
        heavy_ms = _as_float(ev.get("heavy", 0.0))
        disarm_ms = _as_float(ev.get("disarm", 0.0))
        poll_ms = _as_float(ev.get("poll", 0.0))
        work_ms = _as_float(ev.get("work", 0.0))
        total_ms = _as_float(ev.get("total", 0.0))
        first_act = _as_int(ev.get("firstAct", -1), -1)

        telem["stw_count"] += 1
        if arm_ms > 0.0:
            telem["trap_armed"] += 1
        if first_act == 0:
            telem["first_act_zero"] += 1
            if arm_ms > 0.0:
                telem["first_act_zero_armed"] += 1
        woke_cnt = _as_int(ev.get("woke", 0))
        woke_buckets = _as_int(ev.get("wBuckets", 0))
        if woke_cnt >= 2 and woke_buckets == 1:
            telem["same_bucket_stack_events"] += 1
            causes["SCHED_SAME_CPU_MUTATOR_STACKING"] += 1
        stalled_cnt = _as_int(ev.get("stalled", 0))
        if stalled_cnt > telem["stalled_max"]:
            telem["stalled_max"] = stalled_cnt
        if cause == "TTSP_STALLED_MUTATOR_THRASH":
            telem["stalled_thrash_events"] += 1
        telem["arm_sum_ms"] = round(telem["arm_sum_ms"] + arm_ms, 6)
        telem["arm_max_ms"] = max(telem["arm_max_ms"], arm_ms)
        telem["heavy_sum_ms"] = round(telem["heavy_sum_ms"] + heavy_ms, 6)
        telem["heavy_max_ms"] = max(telem["heavy_max_ms"], heavy_ms)
        telem["disarm_sum_ms"] = round(telem["disarm_sum_ms"] + disarm_ms, 6)
        telem["disarm_max_ms"] = max(telem["disarm_max_ms"], disarm_ms)
        telem["poll_sum_ms"] = round(telem["poll_sum_ms"] + poll_ms, 6)
        telem["poll_max_ms"] = max(telem["poll_max_ms"], poll_ms)
        telem["work_sum_ms"] = round(telem["work_sum_ms"] + work_ms, 6)
        telem["work_max_ms"] = max(telem["work_max_ms"], work_ms)

        sub = ev.get("sub") if isinstance(ev.get("sub"), dict) else {}
        if sub:
            em_pin = _as_int(sub.get("emPin", 0))
            rescue_ms = _as_float(sub.get("rescue", 0.0))
            roots_ms = _as_float(sub.get("roots", 0.0))
            if em_pin > 0:
                telem["em_pin_events"] += 1
                telem["em_pin_max"] = max(telem["em_pin_max"], em_pin)
            if rescue_ms > 0.0:
                telem["rescue_sum_ms"] = round(telem["rescue_sum_ms"] + rescue_ms, 6)
                telem["rescue_max_ms"] = max(telem["rescue_max_ms"], rescue_ms)
            if roots_ms > 0.0:
                telem["roots_max_ms"] = max(telem["roots_max_ms"], roots_ms)

        if max_stored > 0:
            seq_no += 1
            entry = (total_ms, -seq_no, ev)
            if len(worst_heap) < max_stored:
                heapq.heappush(worst_heap, entry)
            elif total_ms > worst_heap[0][0]:
                heapq.heapreplace(worst_heap, entry)

    mem_sections = {"Heap", "Heap Free", "Metadata", "GC Buffers", "Zones/Libc", "Process OS"}
    mem_block_lines: List[str] = []
    last_mem_summary: Optional[Dict[str, Any]] = None
    in_mem_block = False

    def _flush_mem_block() -> None:
        nonlocal last_mem_summary, mem_block_lines, in_mem_block
        if mem_block_lines:
            parsed_m = parse_helix_memory_summary("\n".join(mem_block_lines))
            if parsed_m is not None:
                last_mem_summary = parsed_m
            mem_block_lines = []
        in_mem_block = False

    with stderr_path.open("r", encoding="utf-8-sig", errors="replace") as fh:
        for raw_ln in fh:
            if "[Helix Memory Footprint]" in raw_ln:
                _flush_mem_block()
                mem_block_lines = [raw_ln.rstrip("\r\n")]
                in_mem_block = True
                continue
            if in_mem_block:
                if (
                    len(mem_block_lines) < 10
                    and ":" in raw_ln
                    and raw_ln.split(":", 1)[0].strip() in mem_sections
                ):
                    mem_block_lines.append(raw_ln.rstrip("\r\n"))
                    continue
                _flush_mem_block()
            if "skew detected" in raw_ln:
                sk = parse_helix_skew_warnings(raw_ln)
                if sk["parallel_count"] > 0:
                    telem["parallel_skew_events"] += sk["parallel_count"]
                    causes["ANOMALY_PARALLEL_SKEW"] += sk["parallel_count"]
                if sk["card_scan_count"] > 0:
                    telem["card_scan_skew_events"] += sk["card_scan_count"]
                    causes["ANOMALY_YOUNG_CARD_SCAN_SKEW"] += sk["card_scan_count"]
                if sk["max_if"] > telem["skew_max_if"]:
                    telem["skew_max_if"] = sk["max_if"]
                if sk["max_worker_cards"] > telem["skew_max_worker_cards"]:
                    telem["skew_max_worker_cards"] = sk["max_worker_cards"]
            m_tag = _DIAG_TAG_RE.search(raw_ln)
            if not m_tag:
                continue
            tag = m_tag.group(1)
            kv: Dict[str, Any] = {"tag": tag, "raw": raw_ln.strip()}
            for k, v in _KV_RE.findall(raw_ln):
                if k in _RESERVED_KEYS:
                    continue
                parsed = _parse_num(v)
                if k in _NUMERIC_DIAG_KEYS and isinstance(parsed, str):
                    diag_parse_errors += 1
                kv[k] = parsed
            if tag == "HELIX_DIAG_STW":
                stw_total += 1
                raw_ph = str(kv.get("phase", "stw"))
                phase = raw_ph if raw_ph in known_phases else "stw"
                if phase in pending_by_phase:
                    _finalize_stw(pending_by_phase.pop(phase))
                pending_by_phase[phase] = kv
            elif tag == "HELIX_DIAG_SATB":
                satb_fallbacks += 1
            elif tag == "HELIX_DIAG_CRDT":
                telem["crdt_diag_count"] += 1
                telem["crdt_active_cards"] += _as_int(kv.get("cards", 0))
                telem["crdt_1_2_cards"] += _as_int(kv.get("c1_2", 0))
                telem["crdt_overflow_cards"] += _as_int(kv.get("ovf", 0))
                telem["crdt_max_build_rset_ms"] = max(
                    telem["crdt_max_build_rset_ms"],
                    _as_float(kv.get("build_rset_ms", 0.0)),
                )
            elif tag == "HELIX_DIAG_YC":
                telem["yc_diag_count"] += 1
                cyc_ms = _as_float(kv.get("cycle", 0.0))
                cards = _as_int(kv.get("cards", 0))
                copy_kb = _as_int(kv.get("copyKB", 0))
                partial_flag = _as_int(kv.get("partial", 0))
                full_scan = _as_int(kv.get("fullScan", 0))
                perm_pin_old = _as_int(kv.get("permPinOld", 0))
                old_cnt = _as_int(kv.get("old", 0))
                telem["yc_max_cycle_ms"] = max(telem["yc_max_cycle_ms"], cyc_ms)
                telem["yc_max_cards"] = max(telem["yc_max_cards"], cards)
                telem["yc_max_full_scan"] = max(telem["yc_max_full_scan"], full_scan)
                telem["yc_max_perm_pin_old"] = max(
                    telem["yc_max_perm_pin_old"], perm_pin_old
                )
                telem["yc_count_max"] = max(
                    telem["yc_count_max"], _as_int(kv.get("yc", 0))
                )
                telem["yc_total_promo_kb_max"] = max(
                    telem["yc_total_promo_kb_max"],
                    _as_int(kv.get("totalPromoKB", 0)),
                )
                if partial_flag > 0:
                    telem["yc_partial_count"] += 1
                    causes["CONC_PARTIAL_YOUNG_CSET"] += 1
                if cards >= 4096 and copy_kb < 64:
                    telem["yc_card_storm_count"] += 1
                    causes["CONC_YOUNG_CARD_STORM"] += 1
                if perm_pin_old >= 8 and old_cnt > 0 and perm_pin_old * 4 >= old_cnt:
                    telem["yc_pinned_old_bloat_events"] += 1
                    causes["REGION_PERMANENT_PIN_OLD_BLOAT"] += 1
                free_r = _as_int(kv.get("free", -1))
                res_y = _as_int(kv.get("resY", 0))
                cset_cnt = _as_int(kv.get("cset", 0))
                if free_r >= 0 and res_y > 0 and free_r <= res_y + 8:
                    telem["yc_reserve_pinch_events"] += 1
                    causes["CONC_YOUNG_RESERVE_PINCH"] += 1
                if (
                    old_cnt > 0
                    and cset_cnt > 0
                    and cset_cnt <= 6
                    and cards >= 10000
                    and free_r > 24
                    and old_cnt * 2 >= (old_cnt + free_r + cset_cnt)
                ):
                    causes["CONC_OLD_DOMINATED_TINY_YOUNG_THRASH"] += 1
            elif tag == "HELIX_DIAG_STALL":
                wall_ms = _as_float(kv.get("wall", 0.0))
                young_wait_ms = _as_float(kv.get("youngWait", 0.0))
                old_wait_ms = _as_float(kv.get("oldWait", 0.0))
                assist_ms = _as_float(kv.get("assist", 0.0))
                stall_cause = str(kv.get("cause", ""))
                telem["alloc_stall_count"] += 1
                telem["alloc_stall_sum_ms"] = round(
                    telem["alloc_stall_sum_ms"] + wall_ms, 6
                )
                telem["alloc_stall_max_ms"] = max(
                    telem["alloc_stall_max_ms"], wall_ms
                )
                telem["alloc_stall_young_wait_sum_ms"] = round(
                    telem["alloc_stall_young_wait_sum_ms"] + young_wait_ms, 6
                )
                telem["alloc_stall_old_wait_sum_ms"] = round(
                    telem["alloc_stall_old_wait_sum_ms"] + old_wait_ms, 6
                )
                telem["alloc_stall_assist_sum_ms"] = round(
                    telem["alloc_stall_assist_sum_ms"] + assist_ms, 6
                )
                causes["MUTATOR_ALLOC_STALL"] += 1
                if (
                    wall_ms >= 5.0
                    and young_wait_ms >= 0.35 * wall_ms
                    and (stall_cause == "young_gc" or young_wait_ms >= 0.50 * wall_ms)
                ):
                    telem["alloc_stall_throttled_events"] += 1
                    causes["MUTATOR_STALL_ASSIST_THROTTLED"] += 1
            else:
                sub_total += 1
                for ph, cand in reversed(list(pending_by_phase.items())):
                    if "sub" not in cand and _is_compatible_sub_diag(cand, tag):
                        cand["sub"] = kv
                        del pending_by_phase[ph]
                        _finalize_stw(cand)
                        break

    _flush_mem_block()
    for cand in pending_by_phase.values():
        _finalize_stw(cand)

    exemplars = [item[2] for item in sorted(worst_heap, key=lambda x: (-x[0], -x[1]))]
    mem_summary = last_mem_summary

    return {
        "stw_diags": exemplars,
        "stw_diag_count": stw_total,
        "sub_diag_count": sub_total,
        "satb_fallback_count": satb_fallbacks,
        "diag_parse_errors": diag_parse_errors,
        "causes": causes,
        "telemetry": telem,
        "mem_summary": mem_summary,
    }


def classify_diag_event(ev: Dict[str, Any]) -> str:
    """Classify a single `[HELIX_DIAG_STW]` (+ attached sub-phase) into a root cause."""
    phase = str(ev.get("phase", "stw"))
    ttsp = _as_float(ev.get("ttsp", 0.0))
    work = _as_float(ev.get("work", 0.0))
    lock_ms = _as_float(ev.get("lock", 0.0))
    arm_ms = _as_float(ev.get("arm", 0.0))
    heavy_ms = _as_float(ev.get("heavy", 0.0))
    mach_ms = _as_float(ev.get("mach", 0.0))
    poll_ms = _as_float(ev.get("poll", 0.0))
    join_ms = _as_float(ev.get("join", 0.0))
    drains = _as_int(ev.get("drains", 0))
    steals = _as_int(ev.get("steals", 0))
    sub = ev.get("sub") if isinstance(ev.get("sub"), dict) else {}
    sub_tag = str(sub.get("tag", ""))

    if phase == "full_stw":
        return "WORK_FULL_STW_ESCALATION"

    if ttsp >= work and ttsp > 0.0:
        if lock_ms >= 0.05 and lock_ms >= 0.35 * ttsp:
            return "TTSP_MUTATOR_LOCK_CONTENTION"
        if (arm_ms + heavy_ms + mach_ms) >= 0.05 and (
            arm_ms + heavy_ms + mach_ms
        ) >= 0.45 * ttsp:
            return "TTSP_VM_ARM_OR_MEMBARRIER"
        if (drains > 0 or steals > 0) and poll_ms >= 0.35 * ttsp:
            return "TTSP_RECLAIM_CONTENTION_STRAGGLER"
        stalled = _as_int(ev.get("stalled", 0))
        first_act = _as_int(ev.get("firstAct", 0))
        if ttsp >= 0.50 and stalled >= 2 and first_act >= 2 and poll_ms >= 0.35 * ttsp:
            return "TTSP_STALLED_MUTATOR_THRASH"
        return "TTSP_POLL_STRAGGLER"

    if join_ms >= 0.40 and join_ms >= 0.40 * max(work, 0.001):
        spec_n = _as_int(sub.get("spec", 0))
        skip_n = _as_int(sub.get("skip", 0))
        if (
            sub_tag == "HELIX_DIAG_IY"
            and spec_n >= 1024
            and skip_n * 4 >= spec_n * 3
        ):
            return "WORK_STW_JOIN_OVERSUBSCRIBED_SKIPPED_SPECIALS"
        return "WORK_STW_HELPER_JOIN"

    if sub_tag in ("HELIX_DIAG_FY", "HELIX_DIAG_RY"):
        em_pin = _as_int(sub.get("emPin", 0))
        rescue_ms = _as_float(sub.get("rescue", 0.0))
        evac_ms = _as_float(sub.get("evac", 0.0))
        weak_ms = _as_float(sub.get("weak", 0.0))
        if em_pin > 0 or rescue_ms >= 0.40:
            return "WORK_YOUNG_EVAC_ABORT_RESCUE"
        if evac_ms >= 0.40:
            return "WORK_YOUNG_FINISH_EVAC"
        if weak_ms >= 0.08 and weak_ms >= 0.45 * max(work, 0.001):
            return "WORK_YOUNG_FINISH_SPECIAL_WEAK"
        return "WORK_YOUNG_FINISH_OTHER"

    if sub_tag == "HELIX_DIAG_IY":
        roots_ms = _as_float(sub.get("roots", 0.0))
        prep_ms = _as_float(sub.get("prep", 0.0))
        if roots_ms >= 0.40 or (roots_ms > prep_ms and roots_ms >= 0.05):
            return "WORK_INIT_YOUNG_ROOTS"
        return "WORK_INIT_YOUNG_PREP"

    if sub_tag == "HELIX_DIAG_FG":
        abort_st = _as_int(sub.get("abort", 0))
        rescue_ms = _as_float(sub.get("rescue", 0.0))
        if abort_st > 0 or rescue_ms >= 0.40:
            return "WORK_OLD_GROUP_ABORT_RESCUE"
        return "WORK_OLD_GROUP_FINISH"

    if sub_tag == "HELIX_DIAG_FM":
        vt_ms = _as_float(sub.get("vt", 0.0))
        if vt_ms >= 0.08 and vt_ms >= 0.45 * max(work, 0.001):
            return "WORK_FINAL_MARK_VT_STACKS"
        return "WORK_OLD_MARK_STW"

    if sub_tag == "HELIX_DIAG_IM" or phase == "old_mark_stw":
        return "WORK_OLD_MARK_STW"

    return "WORK_OTHER_STW"


def detect_zero_cset_storms(
    csv_path: Path,
    window_ns: int = 2_000_000,
    micro_pause_max_ns: int = 25_000,
    min_burst: int = 25,
    max_storm_p75_gap_ns: int = 75_000,
) -> Dict[str, Any]:
    """Detect bursts of >= min_burst tiny (<25us) `young_stw` pauses within 2ms
    whose trailing `min_burst` subwindow has p75 inter-pause gap <= 75us.

    Contract: a 2-pause productive Young GC cycle requires mutator TLAB refill
    + concurrent evacuation between STW pairs (~100-300us interval -> p75 gap
    >= 100us even on fast CPUs producing 26-30 micro-pauses/2ms), whereas a
    no-op `csetCount == 0` spin fires single-STW Init-Young pauses back-to-back
    every ~15-65us (>=25..87 STWs per 2ms, trailing p75 gap <= 75us even under
    preemption jitter or when preceded by normal pauses). Validates CSV header
    column indices when present.
    """
    micro_ts: List[int] = []
    if not csv_path.exists():
        return {
            "schema_valid": False,
            "parse_errors": 1,
            "storm_windows": 0,
            "max_burst_in_2ms": 0,
            "micro_young_pauses": 0,
        }

    saw_valid_header = False
    idx_type = -1
    idx_phase = -1
    idx_start = -1
    idx_total = -1
    parse_errors = 0
    stw_rows_seen = 0
    with csv_path.open("r", encoding="utf-8-sig", errors="replace") as f:
        for row in csv.reader(f):
            if not row or all(not cell.strip() for cell in row):
                continue
            if not saw_valid_header:
                col_map = {name.strip(): i for i, name in enumerate(row)}
                if {"event_type", "phase", "start_ns", "time_ns"} <= set(col_map):
                    saw_valid_header = True
                    idx_type = col_map["event_type"]
                    idx_phase = col_map["phase"]
                    idx_start = col_map["start_ns"]
                    idx_total = col_map["time_ns"]
                else:
                    return {
                        "schema_valid": False,
                        "parse_errors": 1,
                        "storm_windows": 0,
                        "max_burst_in_2ms": 0,
                        "micro_young_pauses": 0,
                    }
                continue
            need_len = max(idx_type, idx_phase, idx_start, idx_total) + 1
            if len(row) < need_len:
                parse_errors += 1
                continue
            ev_type = row[idx_type].strip()
            if ev_type != "stw_pause":
                continue
            stw_rows_seen += 1
            if row[idx_phase].strip() != "young_stw":
                continue
            try:
                start_ns = int(row[idx_start].strip())
                tot_ns = int(row[idx_total].strip())
            except ValueError:
                parse_errors += 1
                continue
            if 0 <= tot_ns <= micro_pause_max_ns:
                micro_ts.append(start_ns)

    if not saw_valid_header or parse_errors > 0:
        return {
            "schema_valid": False,
            "parse_errors": max(1, parse_errors),
            "stw_rows_seen": stw_rows_seen,
            "storm_windows": 0,
            "max_burst_in_2ms": 0,
            "micro_young_pauses": len(micro_ts),
        }

    micro_ts.sort()
    left = 0
    max_burst = 0
    storm_windows = 0
    last_counted_end = -1
    for right, ts in enumerate(micro_ts):
        while ts - micro_ts[left] > window_ns:
            left += 1
        cnt = right - left + 1
        if cnt > max_burst:
            max_burst = cnt
        if cnt >= min_burst and (
            last_counted_end < 0 or ts - last_counted_end > window_ns
        ):
            # Evaluate the trailing `min_burst` pauses inside `[left..right]`
            # (inclusive) so normal pre-storm pauses earlier in the 2ms window
            # cannot dilute `p75_gap` and mask a genuine spin burst.
            sub_left = right - min_burst + 1
            gaps = sorted(
                micro_ts[i + 1] - micro_ts[i] for i in range(sub_left, right)
            )
            p75_gap = gaps[int((len(gaps) - 1) * 0.75)] if gaps else 0
            if p75_gap <= max_storm_p75_gap_ns:
                storm_windows += 1
                last_counted_end = ts

    return {
        "schema_valid": True,
        "parse_errors": 0,
        "stw_rows_seen": stw_rows_seen,
        "storm_windows": storm_windows,
        "max_burst_in_2ms": max_burst,
        "micro_young_pauses": len(micro_ts),
    }


def _pct_ms(values_ms: List[float], pct: float) -> float:
    if not values_ms:
        return 0.0
    s = sorted(values_ms)
    idx = min(len(s) - 1, max(0, int(pct * (len(s) - 1))))
    return round(s[idx], 3)


def compute_csv_phase_breakdown(csv_path: Path) -> Dict[str, Any]:
    """Compute per-phase STW p99/max, concurrent Young duration, and stall wait/assist split."""
    empty: Dict[str, Any] = {
        "young_init_p99_ms": 0.0,
        "young_finish_p99_ms": 0.0,
        "young_conc_p50_ms": 0.0,
        "young_conc_p99_ms": 0.0,
        "young_conc_max_ms": 0.0,
        "old_mark_count": 0,
        "old_mark_p99_ms": 0.0,
        "old_mark_max_ms": 0.0,
        "old_group_count": 0,
        "old_group_p99_ms": 0.0,
        "old_group_max_ms": 0.0,
        "alloc_stall_count": 0,
        "alloc_stall_p99_ms": 0.0,
        "alloc_stall_sum_ms": 0.0,
        "alloc_stall_assist_sum_ms": 0.0,
        "alloc_stall_wait_sum_ms": 0.0,
    }
    if not csv_path.exists():
        return empty
    young_rows: List[Tuple[int, int]] = []
    old_mark_ms: List[float] = []
    old_group_ms: List[float] = []
    stall_ms: List[float] = []
    stall_assist_ms = 0.0
    stall_sum_ms = 0.0
    with csv_path.open("r", encoding="utf-8-sig", errors="replace") as fh:
        reader = csv.DictReader(fh)
        if not reader.fieldnames or "event_type" not in reader.fieldnames:
            return empty
        for row in reader:
            et = (row.get("event_type") or "").strip()
            ph = (row.get("phase") or "").strip()
            try:
                start_ns = int((row.get("start_ns") or "0").strip())
                work_ns = int((row.get("work_ns") or "0").strip())
                time_ns = int((row.get("time_ns") or "0").strip())
            except ValueError:
                continue
            if et == "stw_pause":
                if ph == "young_stw":
                    young_rows.append((start_ns, time_ns))
                elif ph == "old_mark_stw":
                    old_mark_ms.append(time_ns / 1e6)
                elif ph == "old_group_stw":
                    old_group_ms.append(time_ns / 1e6)
            elif et == "alloc_stall":
                t_ms = time_ns / 1e6
                a_ms = min(t_ms, max(0.0, work_ns / 1e6))
                stall_ms.append(t_ms)
                stall_sum_ms += t_ms
                stall_assist_ms += a_ms

    init_ms: List[float] = []
    fin_ms: List[float] = []
    conc_ms: List[float] = []
    for i in range(0, len(young_rows) - 1, 2):
        s_a, t_a = young_rows[i]
        s_b, t_b = young_rows[i + 1]
        c_ms = (s_b - (s_a + t_a)) / 1e6
        if 0.0 <= c_ms < 10_000.0:
            init_ms.append(t_a / 1e6)
            fin_ms.append(t_b / 1e6)
            conc_ms.append(c_ms)

    return {
        "young_init_p99_ms": _pct_ms(init_ms, 0.99),
        "young_finish_p99_ms": _pct_ms(fin_ms, 0.99),
        "young_conc_p50_ms": _pct_ms(conc_ms, 0.50),
        "young_conc_p99_ms": _pct_ms(conc_ms, 0.99),
        "young_conc_max_ms": round(max(conc_ms), 3) if conc_ms else 0.0,
        "old_mark_count": len(old_mark_ms),
        "old_mark_p99_ms": _pct_ms(old_mark_ms, 0.99),
        "old_mark_max_ms": round(max(old_mark_ms), 3) if old_mark_ms else 0.0,
        "old_group_count": len(old_group_ms),
        "old_group_p99_ms": _pct_ms(old_group_ms, 0.99),
        "old_group_max_ms": round(max(old_group_ms), 3) if old_group_ms else 0.0,
        "alloc_stall_count": len(stall_ms),
        "alloc_stall_p99_ms": _pct_ms(stall_ms, 0.99),
        "alloc_stall_sum_ms": round(stall_sum_ms, 3),
        "alloc_stall_assist_sum_ms": round(stall_assist_ms, 3),
        "alloc_stall_wait_sum_ms": round(max(0.0, stall_sum_ms - stall_assist_ms), 3),
    }


def analyze_artifact_pair(csv_path: Path, stderr_path: Path) -> Dict[str, Any]:
    gc_stats = parse_gc_stats_csv(csv_path, "helix")
    diag = parse_diag_stderr(stderr_path)
    storms = detect_zero_cset_storms(csv_path)
    phase_bd = compute_csv_phase_breakdown(csv_path)
    causes: Counter = Counter(diag["causes"])
    classified_events: List[Dict[str, Any]] = []

    for ev in diag["stw_diags"]:
        classified_events.append(
            {
                "cause": ev.get("cause", classify_diag_event(ev)),
                "phase": ev.get("phase"),
                "total_ms": ev.get("total"),
                "ttsp_ms": ev.get("ttsp"),
                "work_ms": ev.get("work"),
                "raw": ev.get("raw"),
                "sub_raw": (ev.get("sub") or {}).get("raw")
                if isinstance(ev.get("sub"), dict)
                else None,
            }
        )
    if not storms.get("schema_valid", False):
        causes["ANOMALY_STORM_SCHEMA_INVALID"] += 1
    if diag.get("diag_parse_errors", 0) > 0:
        causes["ANOMALY_DIAG_PARSE_ERROR"] += diag["diag_parse_errors"]
    if storms["storm_windows"] > 0:
        causes["ANOMALY_ZERO_CSET_STORM"] += storms["storm_windows"]

    telem = diag.get("telemetry", _empty_telemetry())
    telem["csv_young_conc_p99_ms"] = max(
        float(telem.get("csv_young_conc_p99_ms", 0.0)),
        float(phase_bd["young_conc_p99_ms"]),
    )
    telem["csv_old_mark_p99_ms"] = max(
        float(telem.get("csv_old_mark_p99_ms", 0.0)),
        float(phase_bd["old_mark_p99_ms"]),
    )
    telem["csv_old_group_p99_ms"] = max(
        float(telem.get("csv_old_group_p99_ms", 0.0)),
        float(phase_bd["old_group_p99_ms"]),
    )
    telem["csv_alloc_stall_p99_ms"] = max(
        float(telem.get("csv_alloc_stall_p99_ms", 0.0)),
        float(phase_bd["alloc_stall_p99_ms"]),
    )

    return {
        "tag": csv_path.name[: -len(".gc.csv")]
        if csv_path.name.endswith(".gc.csv")
        else csv_path.stem,
        "stderr_present": stderr_path.exists(),
        "gc_stats": gc_stats,
        "phase_breakdown": phase_bd,
        "storms": storms,
        "stw_diag_count": diag["stw_diag_count"],
        "diag_parse_errors": diag["diag_parse_errors"],
        "satb_fallbacks": max(
            int(gc_stats.get("satb_fallbacks", 0)),
            int(diag["satb_fallback_count"]),
        ),
        "yc_count": max(
            int(gc_stats.get("yc_count", 0)),
            int(telem.get("yc_count_max", 0)),
        ),
        "total_promoted_bytes": max(
            int(gc_stats.get("total_promoted_bytes", 0)),
            int(telem.get("yc_total_promo_kb_max", 0)) * 1024,
        ),
        "causes": dict(causes),
        "telemetry": telem,
        "mem_summary": diag.get("mem_summary"),
        "events": classified_events,
    }


def aggregate_run_items(label: str, items: List[Dict[str, Any]]) -> Dict[str, Any]:
    global_causes: Counter = Counter()
    global_telem = _empty_telemetry()
    for item in items:
        for k, v in item["causes"].items():
            global_causes[k] += v
        if isinstance(item.get("telemetry"), dict):
            _merge_telemetry(global_telem, item["telemetry"])
    return {
        "dir": label,
        "run_count": len(items),
        "cause_ranking": dict(global_causes.most_common()),
        "telemetry": global_telem,
        "runs": items,
    }


def analyze_directory(target_dir: Path) -> Dict[str, Any]:
    csv_files = sorted(target_dir.glob("*.gc.csv"))
    if not csv_files:
        for cand in sorted(target_dir.glob("*.csv")):
            lname = cand.name.lower()
            if lname.startswith(("commix_", "immix_", "boehm_")):
                continue
            try:
                with cand.open("r", encoding="utf-8-sig", errors="replace") as f:
                    hdr = f.readline()
            except OSError:
                continue
            if ("event_type" in hdr and "phase" in hdr) or (
                "helix" in lname
                and (
                    (target_dir / f"{cand.stem}.stderr.log").exists()
                    or (target_dir / f"{cand.stem}_stderr.log").exists()
                )
            ):
                csv_files.append(cand)
    per_run: List[Dict[str, Any]] = []
    for csv_p in csv_files:
        base = (
            csv_p.name[: -len(".gc.csv")]
            if csv_p.name.endswith(".gc.csv")
            else csv_p.stem
        )
        cand_bases = [base]
        for suf in ("_gc", "_stats", ".gc", ".stats"):
            if base.endswith(suf) and len(base) > len(suf):
                cand_bases.append(base[: -len(suf)])
        err_p = target_dir / f"{base}.stderr.log"
        for cb in cand_bases:
            found = False
            for ext in (".stderr.log", "_stderr.log"):
                cand_err = target_dir / f"{cb}{ext}"
                if cand_err.exists():
                    err_p = cand_err
                    found = True
                    break
            if found:
                break
        per_run.append(analyze_artifact_pair(csv_p, err_p))
    return aggregate_run_items(str(target_dir), per_run)


def print_analysis_summary(report: Dict[str, Any]) -> None:
    print(f"=== HELIX STW/TTSP FORENSIC REPORT ({report['dir']}) ===")
    print(f"Runs analyzed: {report['run_count']}")
    telem = report.get("telemetry")
    if isinstance(telem, dict) and telem.get("stw_count", 0) > 0:
        n = telem["stw_count"]
        fa0 = telem.get("first_act_zero", 0)
        fa0_arm = telem.get("first_act_zero_armed", 0)
        fa0_skip_pct = 100.0 * (fa0 - fa0_arm) / max(1, fa0) if fa0 > 0 else 0.0
        arm_pct = 100.0 * telem.get("trap_armed", 0) / max(1, n)
        print(
            f"Telemetry ({n} slow STWs): trap_armed={telem.get('trap_armed', 0)}/{n} ({arm_pct:.1f}%) "
            f"firstAct0_skip={fa0 - fa0_arm}/{fa0} ({fa0_skip_pct:.1f}%) "
            f"arm_sum={telem.get('arm_sum_ms', 0.0):.2f}ms heavy_sum={telem.get('heavy_sum_ms', 0.0):.2f}ms "
            f"poll_max={telem.get('poll_max_ms', 0.0):.3f}ms work_max={telem.get('work_max_ms', 0.0):.3f}ms "
            f"roots_max={telem.get('roots_max_ms', 0.0):.3f}ms "
            f"emPin={telem.get('em_pin_events', 0)}(max={telem.get('em_pin_max', 0)},rescue_max={telem.get('rescue_max_ms', 0.0):.3f}ms)"
            + (
                f" sameBucketStack={telem.get('same_bucket_stack_events', 0)}"
                if telem.get("same_bucket_stack_events", 0) > 0
                else ""
            )
        )
    if isinstance(telem, dict) and (
        telem.get("parallel_skew_events", 0) > 0 or telem.get("card_scan_skew_events", 0) > 0
    ):
        print(
            f"Skew Telemetry: parallel={telem.get('parallel_skew_events', 0)} "
            f"card_scan={telem.get('card_scan_skew_events', 0)} "
            f"max_IF={telem.get('skew_max_if', 0.0):.2f} "
            f"max_worker_cards={telem.get('skew_max_worker_cards', 0)}"
        )
    if isinstance(telem, dict) and (
        telem.get("yc_diag_count", 0) > 0 or telem.get("alloc_stall_count", 0) > 0
    ):
        print(
            f"Concurrent / Region Hygiene Telemetry: yc_anomalies={telem.get('yc_diag_count', 0)} "
            f"(partial={telem.get('yc_partial_count', 0)}, card_storm={telem.get('yc_card_storm_count', 0)}, "
            f"pinned_old_bloat={telem.get('yc_pinned_old_bloat_events', 0)}, "
            f"reserve_pinch={telem.get('yc_reserve_pinch_events', 0)}, "
            f"max_cards={telem.get('yc_max_cards', 0)}, max_fullScan={telem.get('yc_max_full_scan', 0)}, "
            f"max_permPinOld={telem.get('yc_max_perm_pin_old', 0)}, "
            f"max_cycle={telem.get('yc_max_cycle_ms', 0.0):.3f}ms) "
            f"alloc_stalls={telem.get('alloc_stall_count', 0)} "
            f"(sum={telem.get('alloc_stall_sum_ms', 0.0):.2f}ms, "
            f"max={telem.get('alloc_stall_max_ms', 0.0):.3f}ms, "
            f"youngWait={telem.get('alloc_stall_young_wait_sum_ms', 0.0):.2f}ms, "
            f"assist={telem.get('alloc_stall_assist_sum_ms', 0.0):.2f}ms, "
            f"throttled={telem.get('alloc_stall_throttled_events', 0)})"
        )
    ranking = report.get("cause_ranking", {})
    if ranking:
        print("\nRanked Root-Cause Attribution:")
        for cause, cnt in ranking.items():
            print(f"  - {cause:34s}: {cnt}")
    else:
        print("\nRanked Root-Cause Attribution: (0 slow-STW / storm events detected)")

    print("\nPer-Run Metrics & Top Worst Forensic Hits:")
    for item in report["runs"]:
        gs = item["gc_stats"]
        st = item["storms"]
        pb = item.get("phase_breakdown") if isinstance(item.get("phase_breakdown"), dict) else {}
        pb_extra = ""
        if pb:
            parts = []
            if pb.get("young_conc_p99_ms", 0.0) > 0.0:
                parts.append(f"concY_p99={pb['young_conc_p99_ms']:.2f}ms")
            if pb.get("old_mark_count", 0) > 0:
                parts.append(f"om_p99={pb['old_mark_p99_ms']:.3f}ms")
            if pb.get("old_group_count", 0) > 0:
                parts.append(f"og_p99={pb['old_group_p99_ms']:.3f}ms")
            if pb.get("alloc_stall_count", 0) > 0:
                parts.append(
                    f"stall={pb['alloc_stall_count']}(p99={pb['alloc_stall_p99_ms']:.2f}ms,"
                    f"wait={pb['alloc_stall_wait_sum_ms']:.0f}ms/assist={pb['alloc_stall_assist_sum_ms']:.0f}ms)"
                )
            if parts:
                pb_extra = " " + " ".join(parts)
        c_str = ", ".join(f"{k}:{v}" for k, v in item["causes"].items()) or "clean"
        print(
            f"  {item['tag']:38s} | events={gs['stw_events']:5d} "
            f"p99={gs['p99_stw_ms']:6.3f}ms max={gs['max_stw_ms']:7.3f}ms "
            f"ttsp_max={gs['max_ttsp_ms']:6.3f}ms work_max={gs['max_work_ms']:7.3f}ms "
            f"crdt={gs['crdt_cnt']:3d} full={gs['full_stw_count']} "
            f"2ms_micro_burst={st['max_burst_in_2ms']:3d}{pb_extra} | {c_str}"
        )
        for ev in item["events"][:2]:
            print(f"      -> [{ev['cause']}] {ev['raw']}")
            if ev.get("sub_raw"):
                print(f"         {ev['sub_raw']}")


def compare_reports(
    before_data: Dict[str, Any], after_data: Dict[str, Any]
) -> str:
    """Format a concise side-by-side A/B diff between two gate or forensic JSON reports."""
    lines: List[str] = ["=== HELIX A/B COMPARISON REPORT ==="]
    b_scenes = before_data.get("scenes") if isinstance(before_data.get("scenes"), dict) else {}
    a_scenes = after_data.get("scenes") if isinstance(after_data.get("scenes"), dict) else {}
    if b_scenes and a_scenes:
        common = [k for k in b_scenes if k in a_scenes]
        lines.append("\nScenes (Median / Worst):")
        for sc in common:
            bs = b_scenes[sc].get("summary", {})
            as_ = a_scenes[sc].get("summary", {})
            bq = _as_float(bs.get("qps_med"), 0.0)
            aq = _as_float(as_.get("qps_med"), 0.0)
            dq = ((aq - bq) / bq * 100.0) if bq > 0.0 else 0.0
            lines.append(
                f"  {sc:14s} | QPS {bq:8.1f} -> {aq:8.1f} ({dq:+5.1f}%) | "
                f"p99 {_as_float(bs.get('stw_p99_ms_med')):.3f}->{_as_float(as_.get('stw_p99_ms_med')):.3f}ms | "
                f"max {_as_float(bs.get('stw_max_ms_med')):.3f}->{_as_float(as_.get('stw_max_ms_med')):.3f}ms | "
                f"ttsp {_as_float(bs.get('ttsp_max_ms_med')):.3f}->{_as_float(as_.get('ttsp_max_ms_med')):.3f}ms | "
                f"work {_as_float(bs.get('work_max_ms_med')):.3f}->{_as_float(as_.get('work_max_ms_med')):.3f}ms | "
                f"full {_as_int(bs.get('full_stw_total'))}->{_as_int(as_.get('full_stw_total'))}"
            )

    b_rank = (
        before_data.get("forensic_summary", {}).get("cause_ranking")
        if isinstance(before_data.get("forensic_summary"), dict)
        else before_data.get("cause_ranking")
    ) or {}
    a_rank = (
        after_data.get("forensic_summary", {}).get("cause_ranking")
        if isinstance(after_data.get("forensic_summary"), dict)
        else after_data.get("cause_ranking")
    ) or {}
    all_causes = sorted(
        set(b_rank.keys()) | set(a_rank.keys()),
        key=lambda k: -(int(b_rank.get(k, 0)) + int(a_rank.get(k, 0))),
    )
    if all_causes:
        lines.append("\nRoot-Cause Attribution Delta:")
        for c in all_causes:
            bv = int(b_rank.get(c, 0))
            av = int(a_rank.get(c, 0))
            lines.append(f"  - {c:34s}: {bv:5d} -> {av:5d} ({av - bv:+d})")

    b_t = (
        before_data.get("forensic_summary", {}).get("telemetry")
        if isinstance(before_data.get("forensic_summary"), dict)
        else before_data.get("telemetry")
    )
    a_t = (
        after_data.get("forensic_summary", {}).get("telemetry")
        if isinstance(after_data.get("forensic_summary"), dict)
        else after_data.get("telemetry")
    )
    if isinstance(b_t, dict) and isinstance(a_t, dict):
        lines.append(
            "\nSub-Component Telemetry Delta:\n"
            f"  arm_sum_ms={b_t.get('arm_sum_ms', 0.0):.2f}->{a_t.get('arm_sum_ms', 0.0):.2f} "
            f"heavy_sum_ms={b_t.get('heavy_sum_ms', 0.0):.2f}->{a_t.get('heavy_sum_ms', 0.0):.2f} "
            f"poll_max_ms={b_t.get('poll_max_ms', 0.0):.3f}->{a_t.get('poll_max_ms', 0.0):.3f} "
            f"work_max_ms={b_t.get('work_max_ms', 0.0):.3f}->{a_t.get('work_max_ms', 0.0):.3f} "
            f"emPin={b_t.get('em_pin_events', 0)}->{a_t.get('em_pin_events', 0)}"
        )
        if any(
            int(t.get(k, 0)) > 0
            for t in (b_t, a_t)
            for k in ("yc_diag_count", "alloc_stall_count")
        ):
            lines.append(
                f"  yc_partial={b_t.get('yc_partial_count', 0)}->{a_t.get('yc_partial_count', 0)} "
                f"card_storm={b_t.get('yc_card_storm_count', 0)}->{a_t.get('yc_card_storm_count', 0)} "
                f"pin_old_bloat={b_t.get('yc_pinned_old_bloat_events', 0)}->{a_t.get('yc_pinned_old_bloat_events', 0)} "
                f"reserve_pinch={b_t.get('yc_reserve_pinch_events', 0)}->{a_t.get('yc_reserve_pinch_events', 0)} "
                f"alloc_stalls={b_t.get('alloc_stall_count', 0)}->{a_t.get('alloc_stall_count', 0)} "
                f"(sum={b_t.get('alloc_stall_sum_ms', 0.0):.2f}->{a_t.get('alloc_stall_sum_ms', 0.0):.2f}ms)"
            )
    return "\n".join(lines)


def _check_finite_metric(
    failures: List[str],
    key: str,
    field_name: str,
    summ: Dict[str, Any],
    allow_negative: bool = False,
) -> Optional[float]:
    if field_name not in summ:
        failures.append(f"{key}: missing required summary field '{field_name}'")
        return None
    raw = summ[field_name]
    if isinstance(raw, bool) or not isinstance(raw, (int, float)):
        failures.append(f"{key}: non-numeric '{field_name}'={raw!r}")
        return None
    val = float(raw)
    if not math.isfinite(val) or (not allow_negative and val < 0.0):
        failures.append(f"{key}: invalid/non-finite '{field_name}'={raw!r}")
        return None
    return val


def evaluate_gate(
    scene_summaries: Dict[str, Dict[str, Any]],
    run_analyses: Dict[str, List[Dict[str, Any]]],
    args: argparse.Namespace,
    baseline_data: Optional[Dict[str, Any]] = None,
    current_meta: Optional[Dict[str, Any]] = None,
) -> List[str]:
    failures: List[str] = []
    if not scene_summaries:
        return ["vacuous gate run: scene_summaries is empty (0 scenes executed)"]

    old_crdt_stw_total = 0
    for key, summ in scene_summaries.items():
        qps_med = _check_finite_metric(
            failures, key, "qps_med", summ, allow_negative=True
        )
        p99_med = _check_finite_metric(failures, key, "stw_p99_ms_med", summ)
        stw_worst = _check_finite_metric(failures, key, "stw_max_ms_worst", summ)
        ttsp_med = _check_finite_metric(failures, key, "ttsp_max_ms_med", summ)
        ttsp_worst = _check_finite_metric(failures, key, "ttsp_max_ms_worst", summ)
        work_med = _check_finite_metric(failures, key, "work_max_ms_med", summ)
        work_worst = _check_finite_metric(failures, key, "work_max_ms_worst", summ)
        err_tot = _check_finite_metric(failures, key, "errors_total", summ)
        full_tot = _check_finite_metric(failures, key, "full_stw_total", summ)
        mismatch_tot = _check_finite_metric(failures, key, "mismatches_total", summ)
        skew_tot = _check_finite_metric(failures, key, "skew_warns_total", summ)

        if qps_med is not None and qps_med <= 0.0:
            failures.append(f"{key}: qps_med={qps_med:.1f} <= 0 (server/loadgen failure)")
        if err_tot is not None and err_tot > 0:
            failures.append(f"{key}: loadgen errors_total={int(err_tot)} > 0")
        if mismatch_tot is not None and mismatch_tot > 0:
            failures.append(
                f"{key}: payload mismatches_total={int(mismatch_tot)} > 0"
            )
        if skew_tot is not None and skew_tot > 0:
            failures.append(
                f"{key}: GC skew_warns_total={int(skew_tot)} > 0"
            )
        if summ.get("fatal_anomalies"):
            failures.append(
                f"{key}: fatal round anomalies={summ['fatal_anomalies']}"
            )
        if (
            p99_med is not None
            and args.max_stw_p99_ms > 0
            and p99_med > args.max_stw_p99_ms
        ):
            failures.append(
                f"{key}: median STW p99 {p99_med:.3f}ms > {args.max_stw_p99_ms:.3f}ms"
            )
        if (
            ttsp_med is not None
            and args.max_ttsp_ms > 0
            and ttsp_med > args.max_ttsp_ms
        ):
            failures.append(
                f"{key}: median ttsp_max {ttsp_med:.3f}ms > {args.max_ttsp_ms:.3f}ms"
            )
        if (
            ttsp_worst is not None
            and args.max_ttsp_worst_ms > 0
            and ttsp_worst > args.max_ttsp_worst_ms
        ):
            failures.append(
                f"{key}: worst ttsp_max {ttsp_worst:.3f}ms > {args.max_ttsp_worst_ms:.3f}ms"
            )
        if (
            work_med is not None
            and args.max_work_ms > 0
            and work_med > args.max_work_ms
        ):
            failures.append(
                f"{key}: median work_max {work_med:.3f}ms > {args.max_work_ms:.3f}ms"
            )
        if (
            work_worst is not None
            and args.max_work_worst_ms > 0
            and work_worst > args.max_work_worst_ms
        ):
            failures.append(
                f"{key}: worst work_max {work_worst:.3f}ms > {args.max_work_worst_ms:.3f}ms"
            )
        if (
            stw_worst is not None
            and args.max_stw_worst_ms > 0.0
            and stw_worst > args.max_stw_worst_ms
        ):
            failures.append(
                f"{key}: worst STW max {stw_worst:.3f}ms > {args.max_stw_worst_ms:.3f}ms"
            )
        if args.forbid_full_stw and full_tot is not None and full_tot > 0:
            failures.append(f"{key}: full_stw_total={int(full_tot)} > 0")

        ra_list = run_analyses.get(key)
        if not ra_list:
            failures.append(
                f"{key}: missing per-round GC CSV analysis (fail-closed)"
            )
            continue
        for ra in ra_list:
            rtag = ra.get("tag", "?")
            gs = ra.get("gc_stats")
            st_info = ra.get("storms")
            if not isinstance(gs, dict) or not gs.get("exists", False) or gs.get("stw_events", 0) <= 0:
                failures.append(
                    f"{key} ({rtag}): missing or empty GC stats CSV"
                )
            if not isinstance(st_info, dict) or not st_info.get("schema_valid", False):
                failures.append(
                    f"{key} ({rtag}): malformed GC CSV schema/rows"
                )
            if ra.get("diag_parse_errors", 0) > 0:
                failures.append(
                    f"{key} ({rtag}): malformed HELIX_DIAG numeric tokens ({ra.get('diag_parse_errors')})"
                )
            if (
                isinstance(st_info, dict)
                and args.forbid_zero_cset_storm
                and st_info.get("storm_windows", 0) > 0
            ):
                failures.append(
                    f"{key} ({rtag}): zero-CSet STW storm detected "
                    f"(max_burst_in_2ms={st_info.get('max_burst_in_2ms', '?')})"
                )
            phases_obj = gs.get("phases", {}) if isinstance(gs, dict) else {}
            crdt_stw_obj = (
                phases_obj.get("old_crdt_stw", {})
                if isinstance(phases_obj, dict)
                else {}
            )
            raw_crdt_cnt = (
                crdt_stw_obj.get("count", 0)
                if isinstance(crdt_stw_obj, dict)
                else -1
            )
            if (
                isinstance(raw_crdt_cnt, bool)
                or not isinstance(raw_crdt_cnt, (int, float))
                or not math.isfinite(float(raw_crdt_cnt))
                or float(raw_crdt_cnt) < 0
            ):
                failures.append(
                    f"{key} ({rtag}): invalid old_crdt_stw count={raw_crdt_cnt!r}"
                )
            else:
                old_crdt_stw_total += int(raw_crdt_cnt)

    if old_crdt_stw_total > 0:
        failures.append(
            f"old_crdt_stw count={old_crdt_stw_total} > 0 "
            "(must be concurrent_phase,old_crdt)"
        )

    if baseline_data is not None:
        base_scenes = baseline_data.get("scenes")
        if not isinstance(base_scenes, dict) or not base_scenes:
            failures.append(
                "baseline_json missing non-empty 'scenes' dictionary"
            )
        else:
            base_meta = baseline_data.get("meta")
            if not getattr(args, "allow_meta_mismatch", False):
                if not isinstance(base_meta, dict) or not isinstance(
                    current_meta, dict
                ):
                    failures.append(
                        "baseline_json or current run missing required 'meta' dictionary"
                    )
                else:
                    for mk in ("heap", "nprocs"):
                        if mk not in base_meta or mk not in current_meta:
                            failures.append(
                                f"missing required meta.{mk} in baseline or current run"
                            )
                        elif (
                            str(base_meta[mk]).upper()
                            != str(current_meta[mk]).upper()
                        ):
                            failures.append(
                                f"baseline meta.{mk}={base_meta[mk]!r} mismatches "
                                f"current meta.{mk}={current_meta[mk]!r}"
                            )
            protected = [
                s.strip() for s in args.protect_scenes.split(",") if s.strip()
            ]
            for pkey in protected:
                if pkey not in scene_summaries:
                    failures.append(
                        f"protected scene '{pkey}' was not executed in current run"
                    )
                    continue
                if pkey not in base_scenes:
                    failures.append(
                        f"protected scene '{pkey}' missing from baseline_json"
                    )
                    continue
                cur_qps = _as_float(scene_summaries[pkey].get("qps_med"), -1.0)
                base_qps = _as_float(
                    base_scenes[pkey].get("summary", {}).get("qps_med"), -1.0
                )
                if base_qps <= 0.0:
                    failures.append(
                        f"{pkey}: invalid baseline qps_med={base_qps}"
                    )
                elif cur_qps < base_qps * args.min_qps_ratio:
                    failures.append(
                        f"{pkey}: QPS {cur_qps:.1f} regressed below "
                        f"{args.min_qps_ratio:.2f}x of baseline {base_qps:.1f}"
                    )
    return failures


def _detect_macho_archs(bin_path: Path) -> List[str]:
    if sys.platform != "darwin" or not bin_path.exists():
        return []
    lipo = subprocess.run(
        ["/usr/bin/lipo", "-archs", str(bin_path)],
        check=True,
        capture_output=True,
        text=True,
    )
    archs = [a.strip() for a in lipo.stdout.split() if a.strip()]
    if not archs:
        raise RuntimeError(f"lipo -archs returned no architectures for {bin_path}")
    cs = subprocess.run(
        ["/usr/bin/codesign", "-dv", str(bin_path)],
        check=False,
        capture_output=True,
        text=True,
    )
    cs_info = (cs.stdout or "") + "\n" + (cs.stderr or "")
    if cs.returncode != 0 and "not signed at all" not in cs_info:
        raise RuntimeError(
            f"codesign -dv failed on {bin_path} (rc={cs.returncode}): {cs_info.strip()}"
        )
    if "flags=" in cs_info and (
        "(runtime)" in cs_info
        or "library-validation" in cs_info
        or "restrict" in cs_info
    ):
        raise RuntimeError(
            f"Target binary {bin_path} has hardened/restricted code signature; "
            "dyld would strip DYLD_INSERT_LIBRARIES"
        )
    otool = subprocess.run(
        ["/usr/bin/otool", "-l", str(bin_path)],
        check=True,
        capture_output=True,
        text=True,
    )
    if "__RESTRICT" in otool.stdout or "__restrict" in otool.stdout:
        raise RuntimeError(
            f"Target binary {bin_path} contains __RESTRICT segment/section; "
            "dyld would strip DYLD_INSERT_LIBRARIES"
        )
    return archs


def ensure_macos_nprocs_shim(
    work_dir: Path, target_bin: Path, expected_nprocs: int, prev_dyld: str = ""
) -> Path:
    shim_code = (
        "#include <stdlib.h>\n"
        "#include <unistd.h>\n"
        "__attribute__((used))\n"
        "long helix_gate_sysconf(int name) {\n"
        "    if (name == _SC_NPROCESSORS_ONLN || name == _SC_NPROCESSORS_CONF) {\n"
        "        const char *env = getenv(\"GC_NPROCS\");\n"
        "        if (env != NULL) {\n"
        "            long v = strtol(env, NULL, 10);\n"
        "            if (v >= 1 && v <= 1024) return v;\n"
        "        }\n"
        "    }\n"
        "    return sysconf(name);\n"
        "}\n"
        "__attribute__((used, section(\"__DATA,__interpose\")))\n"
        "static struct { const void *repl; const void *orig; } interpose_sc[] = {\n"
        "    { (const void *)helix_gate_sysconf, (const void *)sysconf }\n"
        "};\n"
    )
    probe_code = (
        "#include <stdio.h>\n"
        "#include <unistd.h>\n"
        "int main(void) {\n"
        "    printf(\"%ld %ld\\n\", sysconf(_SC_NPROCESSORS_ONLN), sysconf(_SC_PAGESIZE));\n"
        "    return 0;\n"
        "}\n"
    )
    archs = _detect_macho_archs(target_bin)
    arch_tag = "_".join(archs)
    arch_flags: List[str] = []
    for a in archs:
        arch_flags.extend(["-arch", a])
    digest = hashlib.sha256(
        (shim_code + ":" + probe_code + ":" + arch_tag).encode("utf-8")
    ).hexdigest()[:12]
    shim_dir = work_dir / "nprocs_shim"
    shim_dir.mkdir(parents=True, exist_ok=True)
    dylib = shim_dir / f"libnprocs_shim_{arch_tag}_{digest}.dylib"
    src = shim_dir / f"nprocs_shim_{digest}.{os.getpid()}.c"
    src.write_text(shim_code)
    tmp_dylib = shim_dir / f"libnprocs_shim_{arch_tag}_{digest}.{os.getpid()}.tmp.dylib"
    build_env = {**os.environ, "TMPDIR": str(shim_dir)}
    try:
        subprocess.run(
            ["clang", "-dynamiclib", "-O2", *arch_flags, str(src), "-o", str(tmp_dylib)],
            check=True,
            env=build_env,
        )
        tmp_dylib.replace(dylib)
    finally:
        src.unlink(missing_ok=True)

    # Verify fail-closed across the host-executed slice and exact DYLD chain
    # using both `expected_nprocs`, a distinct sentinel `!= host_cores`, and a
    # non-nprocs `_SC_PAGESIZE` call proving non-recursive fallback to libSystem.
    probe_src = shim_dir / f"nprocs_probe_{digest}.{os.getpid()}.c"
    probe_bin = shim_dir / f"nprocs_probe_{arch_tag}_{digest}"
    tmp_probe = shim_dir / f"nprocs_probe_{arch_tag}_{digest}.{os.getpid()}.tmp"
    probe_src.write_text(probe_code)
    try:
        subprocess.run(
            ["clang", "-O2", *arch_flags, str(probe_src), "-o", str(tmp_probe)],
            check=True,
            env=build_env,
        )
        tmp_probe.replace(probe_bin)
    finally:
        probe_src.unlink(missing_ok=True)

    full_dyld = f"{prev_dyld}:{dylib}" if prev_dyld else str(dylib)
    host_cores = os.cpu_count() or 0
    sentinel = 777 if host_cores != 777 else 778
    for check_val in (expected_nprocs, sentinel):
        probe_env = {
            **os.environ,
            "GC_NPROCS": str(check_val),
            "DYLD_INSERT_LIBRARIES": full_dyld,
        }
        probe_res = subprocess.run(
            [str(probe_bin)],
            check=True,
            capture_output=True,
            text=True,
            env=probe_env,
        )
        toks = probe_res.stdout.strip().split()
        observed = int(toks[0]) if len(toks) == 2 else -1
        page_sz = int(toks[1]) if len(toks) == 2 else -1
        if observed != check_val or page_sz <= 0:
            raise RuntimeError(
                f"sysconf interposition verification failed: expected {check_val}, "
                f"observed={observed}, pagesize={page_sz} (archs={arch_tag})"
            )
    return dylib


def ensure_linux_nprocs_shim(
    work_dir: Path, target_bin: Optional[Path], expected_nprocs: int, prev_preload: str = ""
) -> Path:
    """Build & fail-closed verify an LD_PRELOAD shim capping sysconf + sched_getaffinity."""
    shim_code = (
        "#define _GNU_SOURCE\n"
        "#include <dlfcn.h>\n"
        "#include <sched.h>\n"
        "#include <stdlib.h>\n"
        "#include <string.h>\n"
        "#include <unistd.h>\n"
        "static long helix_gate_target_nprocs(void) {\n"
        "    const char *env = getenv(\"GC_NPROCS\");\n"
        "    if (env != NULL) {\n"
        "        long v = strtol(env, NULL, 10);\n"
        "        if (v >= 1 && v <= 1024) return v;\n"
        "    }\n"
        "    return 0;\n"
        "}\n"
        "long sysconf(int name) {\n"
        "    if (name == _SC_NPROCESSORS_ONLN || name == _SC_NPROCESSORS_CONF) {\n"
        "        long v = helix_gate_target_nprocs();\n"
        "        if (v > 0) return v;\n"
        "    }\n"
        "    long (*real_sysconf)(int) = (long (*)(int))dlsym(RTLD_NEXT, \"sysconf\");\n"
        "    return real_sysconf ? real_sysconf(name) : -1L;\n"
        "}\n"
        "int sched_getaffinity(pid_t pid, size_t cpusetsize, cpu_set_t *mask) {\n"
        "    long v = helix_gate_target_nprocs();\n"
        "    if (v > 0 && mask != NULL && (pid == 0 || pid == getpid())) {\n"
        "        memset(mask, 0, cpusetsize);\n"
        "        long max_bits = (long)(cpusetsize * 8U);\n"
        "        if (v > max_bits) v = max_bits;\n"
        "        for (long i = 0; i < v; i++) {\n"
        "            CPU_SET_S((size_t)i, cpusetsize, mask);\n"
        "        }\n"
        "        return 0;\n"
        "    }\n"
        "    int (*real_getaff)(pid_t, size_t, cpu_set_t *) =\n"
        "        (int (*)(pid_t, size_t, cpu_set_t *))dlsym(RTLD_NEXT, \"sched_getaffinity\");\n"
        "    return real_getaff ? real_getaff(pid, cpusetsize, mask) : -1;\n"
        "}\n"
    )
    probe_code = (
        "#define _GNU_SOURCE\n"
        "#include <sched.h>\n"
        "#include <stdio.h>\n"
        "#include <unistd.h>\n"
        "int main(void) {\n"
        "    cpu_set_t set;\n"
        "    CPU_ZERO(&set);\n"
        "    int aff = (sched_getaffinity(0, sizeof(set), &set) == 0) ? CPU_COUNT(&set) : -1;\n"
        "    printf(\"%ld %d %ld\\n\", sysconf(_SC_NPROCESSORS_ONLN), aff, sysconf(_SC_PAGESIZE));\n"
        "    return 0;\n"
        "}\n"
    )
    cc = (
        os.environ.get("CC")
        or shutil.which("clang")
        or shutil.which("gcc")
        or shutil.which("cc")
    )
    if not cc:
        raise RuntimeError("No C compiler (clang/gcc/cc) found to build Linux nprocs shim")
    if target_bin is not None and target_bin.exists():
        readelf = shutil.which("readelf")
        if readelf:
            relf = subprocess.run(
                [readelf, "-l", str(target_bin)],
                check=False,
                capture_output=True,
                text=True,
            )
            if relf.returncode == 0 and "INTERP" not in relf.stdout:
                raise RuntimeError(
                    f"Target binary {target_bin} is statically linked (no PT_INTERP); "
                    "LD_PRELOAD cannot interpose sysconf/sched_getaffinity "
                    "(rerun with --no-interpose-sysconf)"
                )

    digest = hashlib.sha256((shim_code + ":" + probe_code).encode("utf-8")).hexdigest()[:12]
    shim_dir = work_dir / "nprocs_shim"
    shim_dir.mkdir(parents=True, exist_ok=True)
    so_path = shim_dir / f"libnprocs_shim_linux_{digest}.so"
    src = shim_dir / f"nprocs_shim_linux_{digest}.{os.getpid()}.c"
    tmp_so = shim_dir / f"libnprocs_shim_linux_{digest}.{os.getpid()}.tmp.so"
    src.write_text(shim_code)
    build_env = {**os.environ, "TMPDIR": str(shim_dir)}
    try:
        subprocess.run(
            [cc, "-shared", "-fPIC", "-O2", str(src), "-ldl", "-o", str(tmp_so)],
            check=True,
            env=build_env,
        )
        tmp_so.replace(so_path)
    finally:
        src.unlink(missing_ok=True)

    probe_src = shim_dir / f"nprocs_probe_linux_{digest}.{os.getpid()}.c"
    probe_bin = shim_dir / f"nprocs_probe_linux_{digest}"
    tmp_probe = shim_dir / f"nprocs_probe_linux_{digest}.{os.getpid()}.tmp"
    probe_src.write_text(probe_code)
    try:
        subprocess.run(
            [cc, "-O2", str(probe_src), "-o", str(tmp_probe)],
            check=True,
            env=build_env,
        )
        tmp_probe.replace(probe_bin)
    finally:
        probe_src.unlink(missing_ok=True)

    full_preload = f"{prev_preload}:{so_path}" if prev_preload else str(so_path)
    host_cores = os.cpu_count() or 0
    sentinel = 17 if host_cores != 17 else 18
    for check_val in (expected_nprocs, sentinel):
        probe_env = {
            **os.environ,
            "GC_NPROCS": str(check_val),
            "LD_PRELOAD": full_preload,
        }
        probe_res = subprocess.run(
            [str(probe_bin)],
            check=True,
            capture_output=True,
            text=True,
            env=probe_env,
        )
        toks = probe_res.stdout.strip().split()
        obs_sc = int(toks[0]) if len(toks) == 3 else -1
        obs_aff = int(toks[1]) if len(toks) == 3 else -1
        page_sz = int(toks[2]) if len(toks) == 3 else -1
        if obs_sc != check_val or obs_aff != check_val or page_sz <= 0:
            raise RuntimeError(
                f"Linux nprocs interposition verification failed: expected {check_val}, "
                f"sysconf={obs_sc}, sched_getaffinity={obs_aff}, pagesize={page_sz}"
            )
    return so_path


_HEAP_RE = re.compile(r"^([0-9]+(?:\.[0-9]+)?)\s*(K|KB|M|MB|G|GB)$", re.IGNORECASE)


def _parse_heap_mb(heap_str: str) -> int:
    m = _HEAP_RE.match(heap_str.strip())
    if not m:
        raise ValueError(
            f"Invalid --heap value {heap_str!r} (expected <num>[K|M|G], e.g. '128M')"
        )
    val = float(m.group(1))
    unit = m.group(2).upper()
    if val <= 0:
        raise ValueError(f"--heap must be > 0 (got {heap_str!r})")
    if unit in ("G", "GB"):
        return max(1, int(val * 1024))
    if unit in ("M", "MB"):
        return max(1, int(val))
    return max(1, int(val // 1024))


def run_live_gate(args: argparse.Namespace) -> int:
    import stress  # noqa: E402

    if args.rounds < 1:
        print("ERROR: --rounds must be >= 1", file=sys.stderr)
        return 2
    if args.warmup < 0 or args.duration < 1:
        print("ERROR: --warmup must be >= 0 and --duration >= 1", file=sys.stderr)
        return 2
    if args.nprocs < 0 or args.nprocs > 1024:
        print("ERROR: --nprocs must be in [0, 1024]", file=sys.stderr)
        return 2
    scenes = [s.strip() for s in args.scenes.split(",") if s.strip()]
    try:
        concs = [int(c.strip()) for c in args.concurrencies.split(",") if c.strip()]
        heap_mb = _parse_heap_mb(args.heap)
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    if not scenes or not concs or any(c < 1 for c in concs):
        print(
            "ERROR: --scenes and --concurrencies must be non-empty positive lists",
            file=sys.stderr,
        )
        return 2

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
            f"WARNING: noisy host detected ({quiet_reason}); "
            f"pass --require-quiet-host to enforce exit {BENCH_EXIT_INCONCLUSIVE}.",
            file=sys.stderr,
        )

    baseline_data = None
    if args.baseline_json:
        try:
            baseline_data = json.loads(Path(args.baseline_json).read_text())
        except Exception as exc:
            print(f"ERROR: invalid --baseline-json: {exc}", file=sys.stderr)
            return 2

    out_dir = Path(args.work_dir).resolve()
    target_root = (REPO_ROOT / "target").resolve()
    if not str(out_dir).startswith(str(target_root) + os.sep) and out_dir != target_root:
        print(
            f"ERROR: --work-dir must reside under {target_root} (got {out_dir})",
            file=sys.stderr,
        )
        return 2

    if args.binary:
        helix_bin = Path(args.binary).expanduser().resolve()
    else:
        try:
            helix_bin = stress.find_native_bin("grpcHelix")
        except FileNotFoundError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 2
    if not (helix_bin.is_file() and os.access(helix_bin, os.X_OK)):
        print(
            f"ERROR: missing executable grpcHelix binary: {helix_bin}",
            file=sys.stderr,
        )
        return 2
    _, stale_bins = find_stale_helix_binaries(REPO_ROOT, [("grpcHelix", helix_bin)])
    if stale_bins:
        if args.strict_freshness:
            print(
                f"ERROR: stale Helix binary detected ({', '.join(stale_bins)}); "
                "relink before running gate.",
                file=sys.stderr,
            )
            return 2
        print(
            f"WARNING: stale Helix binary detected ({', '.join(stale_bins)}).",
            file=sys.stderr,
        )
    out_dir.mkdir(parents=True, exist_ok=True)

    if args.preserve_helix_env:
        scrubbed_env: List[str] = []
    else:
        _, scrubbed_env = sanitize_helix_bench_env(os.environ)
        if scrubbed_env:
            print(
                f"[env-hygiene] scrubbing ambient GC_HELIX_* vars ({', '.join(scrubbed_env)}) "
                "from gate subprocesses; pass --preserve-helix-env to retain."
            )

    extra_env: Dict[str, str] = {
        "GC_HELIX_DIAG_STW_US": str(args.diag_us),
    }
    interposed = False
    if args.nprocs > 0:
        extra_env["GC_NPROCS"] = str(args.nprocs)
        if args.interpose_sysconf and sys.platform == "darwin":
            prev_dyld = os.environ.get("DYLD_INSERT_LIBRARIES", "").strip()
            shim = ensure_macos_nprocs_shim(
                REPO_ROOT / "target" / "Debug", helix_bin, args.nprocs, prev_dyld
            )
            extra_env["DYLD_INSERT_LIBRARIES"] = (
                f"{prev_dyld}:{shim}" if prev_dyld else str(shim)
            )
            interposed = True
        elif args.interpose_sysconf and sys.platform.startswith("linux"):
            prev_preload = os.environ.get("LD_PRELOAD", "").strip()
            shim = ensure_linux_nprocs_shim(
                REPO_ROOT / "target" / "Debug", helix_bin, args.nprocs, prev_preload
            )
            extra_env["LD_PRELOAD"] = (
                f"{prev_preload}:{shim}" if prev_preload else str(shim)
            )
            interposed = True

    sess, blob = (16384, 2048) if heap_mb > 64 else (4096, 1024)

    scene_summaries: Dict[str, Dict[str, Any]] = {}
    all_rounds: Dict[str, Any] = {}
    run_analyses: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    flat_analyses: List[Dict[str, Any]] = []

    for mode in scenes:
        for c in concs:
            key = f"{mode}_c{c}"
            rounds = []
            fatal_anoms: List[str] = []
            for r_idx in range(1, args.rounds + 1):
                res = stress.run_grpc_round(
                    gc="helix",
                    bin_path=helix_bin,
                    mode=mode,
                    concurrency=c,
                    conns=4,
                    heap_size=args.heap,
                    sessions=sess,
                    blob_size=blob,
                    warmup_s=args.warmup,
                    duration_s=args.duration,
                    round_idx=r_idx,
                    run_dir=out_dir,
                    extra_env=extra_env,
                    max_stw_threshold_ms=20.0,
                    preserve_helix_env=args.preserve_helix_env,
                )
                rounds.append(res)
                for anom in res.get("anomalies", []):
                    if anom.startswith(_FATAL_ANOMALY_PREFIXES):
                        fatal_anoms.append(f"r{r_idx}:{anom}")
                tag = f"helix_{mode}_c{c}_{args.heap}_r{r_idx}"
                ra = analyze_artifact_pair(
                    out_dir / f"{tag}.gc.csv", out_dir / f"{tag}.stderr.log"
                )
                run_analyses[key].append(ra)
                flat_analyses.append(ra)
                gs = res["gc_stats"]
                ld = res["load"]
                print(
                    f"[GATE] {key:18s} r{r_idx} | QPS={ld.get('qps', 0.0):8.1f} "
                    f"STW_p99={gs['p99_stw_ms']:6.3f}ms STW_max={gs['max_stw_ms']:6.3f}ms "
                    f"ttsp_max={gs['max_ttsp_ms']:6.3f}ms work_max={gs['max_work_ms']:6.3f}ms "
                    f"crdt={gs['crdt_cnt']:3d} burst2ms={ra['storms']['max_burst_in_2ms']:3d} "
                    f"err={ld.get('errors', 0)}",
                    flush=True,
                )
            summ = {
                "qps_med": round(
                    statistics.median([r["load"].get("qps", 0.0) for r in rounds]), 1
                ),
                "stw_p99_ms_med": round(
                    statistics.median([r["gc_stats"]["p99_stw_ms"] for r in rounds]), 3
                ),
                "stw_max_ms_med": round(
                    statistics.median([r["gc_stats"]["max_stw_ms"] for r in rounds]), 3
                ),
                "stw_max_ms_worst": round(
                    max([r["gc_stats"]["max_stw_ms"] for r in rounds]), 3
                ),
                "ttsp_max_ms_med": round(
                    statistics.median([r["gc_stats"]["max_ttsp_ms"] for r in rounds]), 3
                ),
                "ttsp_max_ms_worst": round(
                    max([r["gc_stats"]["max_ttsp_ms"] for r in rounds]), 3
                ),
                "work_max_ms_med": round(
                    statistics.median([r["gc_stats"]["max_work_ms"] for r in rounds]), 3
                ),
                "work_max_ms_worst": round(
                    max([r["gc_stats"]["max_work_ms"] for r in rounds]), 3
                ),
                "crdt_cnt_med": round(
                    statistics.median([r["gc_stats"]["crdt_cnt"] for r in rounds]), 1
                ),
                "full_stw_total": sum(
                    r["gc_stats"]["full_stw_count"] for r in rounds
                ),
                "errors_total": sum(r["load"].get("errors", 0) for r in rounds),
                "mismatches_total": sum(
                    r["load"].get("mismatches", 0) for r in rounds
                ),
                "skew_warns_total": sum(
                    r.get("skew_warns", 0) for r in rounds
                ),
                "fatal_anomalies": fatal_anoms,
            }
            scene_summaries[key] = summ
            all_rounds[key] = {"summary": summ, "rounds": rounds}
            print(f"==> [GATE MEDIAN] {key:18s} | {json.dumps(summ)}", flush=True)

    dir_analysis = aggregate_run_items(str(out_dir), flat_analyses)
    print_analysis_summary(dir_analysis)

    current_meta = {
        "heap": args.heap,
        "nprocs": args.nprocs,
        "sysconf_interposed": interposed,
        "rounds": args.rounds,
        "warmup_s": args.warmup,
        "duration_s": args.duration,
        "diag_us": args.diag_us,
        "host_cpu_budget": cpu_budget,
        "quiet_host": {"is_quiet": is_quiet, **quiet_details},
        "scrubbed_helix_env": scrubbed_env,
    }

    failures = evaluate_gate(
        scene_summaries, run_analyses, args, baseline_data, current_meta
    )
    payload = {
        "meta": current_meta,
        "scenes": all_rounds,
        "forensics": dir_analysis,
        "gate_passed": len(failures) == 0,
        "gate_failures": failures,
    }
    if args.out:
        out_p = Path(args.out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(payload, indent=2))
        print(f"Gate report written to {out_p}")

    if failures:
        print("\n[HELIX_TTSP_GATE] FAIL:")
        for fl in failures:
            print(f"  - {fl}")
        return 1
    print("\n[HELIX_TTSP_GATE] PASS (0 violations)")
    return 0


def run_self_test() -> int:
    tmp_base = REPO_ROOT / "target" / "Debug"
    tmp_base.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(
        dir=str(tmp_base), prefix="ttsp_gate_selftest_"
    ) as td:
        tdir = Path(td)
        csv_p = tdir / "helix_server_stream_c8_128M_r1.gc.csv"
        err_p = tdir / "helix_server_stream_c8_128M_r1.stderr.log"

        rows = ["event_type,phase,start_ns,ttsp_ns,work_ns,time_ns"]
        # 40 micro-pauses in 1ms (25us apart) -> must trigger ANOMALY_ZERO_CSET_STORM
        for i in range(40):
            ts = 1_000_000_000 + i * 25_000
            rows.append(f"stw_pause,young_stw,{ts},1000,5000,6000")
        rows.append("stw_pause,young_stw,2000000000,3099000,49000,3148000")
        rows.append("stw_pause,young_stw,3000000000,180000,40000,220000")
        rows.append("stw_pause,young_stw,4000000000,4000,6756000,6760000")
        rows.append("stw_pause,old_mark_stw,5000000000,15000,1900000,1915000")
        rows.append("concurrent_phase,old_crdt,6000000000,0,420000,420000")
        csv_p.write_text("\n".join(rows) + "\n")

        # Include an out-of-order `[HELIX_DIAG_IM]` after a `young_stw` line to
        # verify phase-compatible sub-event matching prevents cross-phase theft.
        err_p.write_text(
            "[HELIX_DIAG_STW] phase=young_stw total=3.148ms ttsp=3.099ms work=0.049ms "
            "(preRel=0.048 disarm=0.001 wake=0.000 post=0.000 woke=1 | lock=0.002 mach=0.001 "
            "arm=0.003 heavy=0.001 poll=3.077 firstAct=3/5 yields=4 maxStrag=1.540 | stwW=1 join=0.000 concW=0 drains=0 steals=0)\n"
            "[HELIX_DIAG_STW] phase=young_stw total=0.220ms ttsp=0.180ms work=0.040ms "
            "(preRel=0.038 disarm=0.002 wake=0.000 post=0.000 woke=2 | lock=0.120 mach=0.001 "
            "arm=0.003 heavy=0.001 poll=0.055 firstAct=1/5 yields=1)\n"
            "[HELIX_DIAG_STW] phase=young_stw total=6.760ms ttsp=0.004ms work=6.756ms "
            "(preRel=6.753 disarm=0.003 wake=0.000 post=0.001 woke=0 | lock=0.000 mach=0.001 "
            "arm=0.002 heavy=0.000 poll=0.001 firstAct=0/5 yields=0 | stwW=1 join=0.000)\n"
            "[HELIX_DIAG_STW] phase=old_mark_stw total=1.915ms ttsp=0.015ms work=1.900ms "
            "(preRel=1.895 disarm=0.005 wake=0.000 post=0.001 woke=0 | lock=0.001 mach=0.000 "
            "arm=0.003 heavy=0.001 poll=0.010 firstAct=1/5 yields=1 | stwW=2 join=1.780)\n"
            "[HELIX_DIAG_IM] total=1.895ms retire=0.010ms regions=0.020ms roots=1.865ms committed=512\n"
            "[HELIX_DIAG_FY] total=6.753ms evac=0.000ms rescue=5.650ms weak=0.001ms "
            "coOld=0.000ms reclaim=1.102ms coRun=0 emPin=54 reclaimed=0 cset=54 free0=0 freeEnd=0\n"
            "[HELIX_DIAG_SATB] fallback=1 wait=0.253ms unacked=1 unmgdPending=1 passes=1\n"
        )

        rep = analyze_directory(tdir)
        causes = rep["cause_ranking"]
        assert causes.get("TTSP_POLL_STRAGGLER") == 1, f"bad poll straggler: {causes}"
        assert (
            causes.get("TTSP_MUTATOR_LOCK_CONTENTION") == 1
        ), f"bad sub-0.25ms lock contention: {causes}"
        assert (
            causes.get("WORK_YOUNG_EVAC_ABORT_RESCUE") == 1
        ), f"bad phase-matched evac abort: {causes}"
        assert causes.get("WORK_STW_HELPER_JOIN") == 1, f"bad helper join: {causes}"
        assert causes.get("ANOMALY_ZERO_CSET_STORM") == 1, f"bad storm: {causes}"
        assert rep["runs"][0]["satb_fallbacks"] == 1
        assert rep["runs"][0]["gc_stats"]["crdt_cnt"] == 1

        # Verify productive 2-pause Young GC pairs (26 micro-pauses in <2ms
        # separated by 130us mutator intervals) do NOT false-positive as a
        # back-to-back zero-CSet spin storm.
        prod_csv = tdir / "productive_pairs.gc.csv"
        prod_rows = ["event_type,phase,start_ns,ttsp_ns,work_ns,time_ns"]
        for pair in range(13):
            base_ns = 1_000_000_000 + pair * 150_000
            prod_rows.append(f"stw_pause,young_stw,{base_ns},1000,3000,4000")
            prod_rows.append(
                f"stw_pause,young_stw,{base_ns + 20_000},1000,5000,6000"
            )
        prod_csv.write_text("\n".join(prod_rows) + "\n")
        prod_st = detect_zero_cset_storms(prod_csv)
        assert (
            prod_st["max_burst_in_2ms"] == 26 and prod_st["storm_windows"] == 0
        ), f"productive Young GC pairs false-positived as storm: {prod_st}"

        # Verify a genuine 25-pause 30us spin burst immediately preceded by 9
        # normal 130us pauses inside the same 2ms window IS still caught.
        mixed_csv = tdir / "normal_then_storm.gc.csv"
        mixed_rows = ["event_type,phase,start_ns,ttsp_ns,work_ns,time_ns"]
        cur_ns = 1_000_000_000
        for _ in range(9):
            mixed_rows.append(f"stw_pause,young_stw,{cur_ns},1000,3000,4000")
            cur_ns += 130_000
        for _ in range(25):
            mixed_rows.append(f"stw_pause,young_stw,{cur_ns},1000,3000,4000")
            cur_ns += 30_000
        mixed_csv.write_text("\n".join(mixed_rows) + "\n")
        mixed_st = detect_zero_cset_storms(mixed_csv)
        assert (
            mixed_st["storm_windows"] >= 1
        ), f"storm preceded by normal pauses escaped detection: {mixed_st}"

        # Verify a jittered spin storm (20us base with 20% 90us scheduling
        # spikes) IS still caught.
        jitter_csv = tdir / "jittered_storm.gc.csv"
        jitter_rows = ["event_type,phase,start_ns,ttsp_ns,work_ns,time_ns"]
        cur_ns = 1_000_000_000
        for idx in range(26):
            jitter_rows.append(f"stw_pause,young_stw,{cur_ns},1000,3000,4000")
            cur_ns += 90_000 if (idx % 5 == 4) else 20_000
        jitter_csv.write_text("\n".join(jitter_rows) + "\n")
        jitter_st = detect_zero_cset_storms(jitter_csv)
        assert (
            jitter_st["storm_windows"] >= 1
        ), f"jittered zero-CSet storm escaped detection: {jitter_st}"

        # Verify fail-closed gate evaluator across clean + EVERY failure mode
        ns = argparse.Namespace(
            max_stw_p99_ms=1.5,
            max_stw_worst_ms=5.0,
            max_ttsp_ms=2.0,
            max_ttsp_worst_ms=3.5,
            max_work_ms=2.0,
            max_work_worst_ms=3.5,
            forbid_full_stw=True,
            forbid_zero_cset_storm=True,
            protect_scenes="echo_c32",
            min_qps_ratio=0.95,
            allow_meta_mismatch=False,
        )
        cur_meta = {"heap": "128M", "nprocs": 2}
        base = {
            "meta": {"heap": "128M", "nprocs": 2},
            "scenes": {"echo_c32": {"summary": {"qps_med": 1000.0}}},
        }
        clean_ra = {
            "echo_c32": [
                {
                    "tag": "helix_echo_c32_128M_r1",
                    "gc_stats": {"exists": True, "stw_events": 42, "phases": {}},
                    "storms": {
                        "schema_valid": True,
                        "storm_windows": 0,
                        "max_burst_in_2ms": 4,
                    },
                }
            ]
        }
        clean_summ = {
            "echo_c32": {
                "qps_med": 1050.0,
                "stw_p99_ms_med": 0.12,
                "stw_max_ms_med": 0.40,
                "stw_max_ms_worst": 0.55,
                "ttsp_max_ms_med": 0.09,
                "ttsp_max_ms_worst": 0.15,
                "work_max_ms_med": 0.35,
                "work_max_ms_worst": 0.52,
                "full_stw_total": 0,
                "errors_total": 0,
                "mismatches_total": 0,
                "skew_warns_total": 0,
                "fatal_anomalies": [],
            }
        }
        assert evaluate_gate(clean_summ, clean_ra, ns, base, cur_meta) == []

        # 1. Vacuous empty summary MUST fail closed
        assert evaluate_gate({}, {}, ns) != []
        # 2. Missing run_analyses MUST fail closed
        assert evaluate_gate(clean_summ, {}, ns, base, cur_meta) != []
        # 3. Server crash / zero QPS / fatal anomaly MUST fail closed
        crashed = {
            "echo_c32": dict(
                clean_summ["echo_c32"],
                qps_med=0.0,
                fatal_anomalies=["r1:CRASH(rc=-11)"],
            )
        }
        err_crash = evaluate_gate(crashed, clean_ra, ns)
        assert any("qps_med" in e for e in err_crash) and any(
            "fatal round anomalies" in e for e in err_crash
        ), err_crash
        # 4. NaN metric MUST fail closed (never silently pass `nan > max`)
        nan_summ = {
            "echo_c32": dict(clean_summ["echo_c32"], stw_p99_ms_med=float("nan"))
        }
        assert any(
            "non-finite" in e
            for e in evaluate_gate(nan_summ, clean_ra, ns, base, cur_meta)
        )
        # 5. Each threshold breach MUST fail closed
        for fld, bad_val, sub_msg in [
            ("stw_p99_ms_med", 1.9, "median STW p99"),
            ("stw_max_ms_worst", 6.2, "worst STW max"),
            ("ttsp_max_ms_med", 2.5, "median ttsp_max"),
            ("ttsp_max_ms_worst", 4.0, "worst ttsp_max"),
            ("work_max_ms_med", 2.5, "median work_max"),
            ("work_max_ms_worst", 4.0, "worst work_max"),
            ("full_stw_total", 1, "full_stw_total"),
            ("errors_total", 2, "errors_total"),
            ("mismatches_total", 1, "mismatches_total"),
            ("skew_warns_total", 1, "skew_warns_total"),
        ]:
            bad_s = {"echo_c32": dict(clean_summ["echo_c32"], **{fld: bad_val})}
            errs = evaluate_gate(bad_s, clean_ra, ns, base, cur_meta)
            assert any(sub_msg in e for e in errs), (fld, errs)
        # 6. Storm & old_crdt_stw in run_analyses MUST fail closed
        storm_ra = {
            "echo_c32": [
                {
                    "tag": "helix_echo_c32_128M_r1",
                    "gc_stats": {
                        "exists": True,
                        "stw_events": 42,
                        "phases": {"old_crdt_stw": {"count": 1}},
                    },
                    "storms": {
                        "schema_valid": True,
                        "storm_windows": 2,
                        "max_burst_in_2ms": 58,
                    },
                }
            ]
        }
        errs_st = evaluate_gate(clean_summ, storm_ra, ns, base, cur_meta)
        assert any("zero-CSet STW storm" in e for e in errs_st) and any(
            "old_crdt_stw" in e for e in errs_st
        ), errs_st
        # 7. QPS regression, missing protected scene, & meta mismatch MUST fail closed
        regressed_summ = {
            "echo_c32": dict(clean_summ["echo_c32"], qps_med=900.0)
        }
        errs_qps = evaluate_gate(regressed_summ, clean_ra, ns, base, cur_meta)
        assert len(errs_qps) == 1 and "regressed" in errs_qps[0], errs_qps
        bad_meta = {"heap": "64M", "nprocs": 2}
        assert any(
            "mismatches" in e
            for e in evaluate_gate(clean_summ, clean_ra, ns, base, bad_meta)
        )
        missing_prot_base = {
            "meta": {"heap": "128M", "nprocs": 2},
            "scenes": {"echo_c8": {"summary": {"qps_med": 1000.0}}},
        }
        assert any(
            "missing from baseline_json" in e
            for e in evaluate_gate(
                clean_summ, clean_ra, ns, missing_prot_base, cur_meta
            )
        )

        # 8. Malformed CSV header & bounded streaming event retention MUST hold
        bad_csv = tdir / "bad_header.gc.csv"
        bad_csv.write_text("col_a,col_b\n1,2\n")
        bad_st = detect_zero_cset_storms(bad_csv)
        assert not bad_st["schema_valid"], bad_st
        bad_ra = {
            "echo_c32": [
                {
                    "tag": "bad_header",
                    "gc_stats": {"exists": True, "stw_events": 1, "phases": {}},
                    "storms": bad_st,
                }
            ]
        }
        assert any(
            "malformed GC CSV schema" in e
            for e in evaluate_gate(clean_summ, bad_ra, ns, base, cur_meta)
        )
        big_err = tdir / "big_diag.stderr.log"
        big_err.write_text(
            "[HELIX_DIAG_STW] phase=young_stw total=2.000ms ttsp=1.900ms work=0.100ms "
            "(arm=0.000 heavy=0.000 poll=1.890 firstAct=0/2)\n"
            * 100
            + "[HELIX_DIAG_STW] phase=young_stw total=18.500ms ttsp=0.050ms work=18.450ms "
            "(arm=0.030 heavy=0.000 poll=0.010 firstAct=1/2)\n"
            + "[HELIX_DIAG_FY] total=18.440ms evac=0.001ms rescue=12.100ms weak=0.010ms "
            "coOld=0.000ms reclaim=6.329ms emPin=42\n"
        )
        big_diag = parse_diag_stderr(big_err)
        assert big_diag["stw_diag_count"] == 101
        assert big_diag["causes"]["TTSP_POLL_STRAGGLER"] == 100
        assert big_diag["causes"]["WORK_YOUNG_EVAC_ABORT_RESCUE"] == 1
        assert len(big_diag["stw_diags"]) == MAX_STORED_DIAG_EVENTS
        # Worst-K heap MUST surface the late 18.5ms tail spike as exemplar #0.
        assert _as_float(big_diag["stw_diags"][0].get("total")) == 18.5
        telem = big_diag["telemetry"]
        assert telem["first_act_zero"] == 100 and telem["first_act_zero_armed"] == 0
        assert telem["trap_armed"] == 1
        assert telem["em_pin_events"] == 1 and telem["em_pin_max"] == 42
        assert abs(telem["rescue_max_ms"] - 12.1) < 1e-6

        cmp_txt = compare_reports(
            {
                "scenes": {"echo_c32": {"summary": clean_summ["echo_c32"]}},
                "forensic_summary": {
                    "cause_ranking": {"TTSP_VM_ARM_OR_MEMBARRIER": 100},
                    "telemetry": {"arm_sum_ms": 10.0, "heavy_sum_ms": 5.0},
                },
            },
            {
                "scenes": {
                    "echo_c32": {
                        "summary": dict(clean_summ["echo_c32"], qps_med=1150.0)
                    }
                },
                "forensic_summary": {
                    "cause_ranking": {"TTSP_VM_ARM_OR_MEMBARRIER": 20},
                    "telemetry": {"arm_sum_ms": 2.0, "heavy_sum_ms": 0.0},
                },
            },
        )
        assert "+9.5%" in cmp_txt and "-80" in cmp_txt, cmp_txt

        # 8b. Verify parallel + Young card-scan work skew & [Helix Memory Footprint] parsing.
        sk_csv = tdir / "skew_mem.gc.csv"
        sk_csv.write_text(
            "event_type,phase,start_ns,ttsp_ns,work_ns,time_ns\n"
            "stw_pause,young_stw,1000000000,10000,20000,30000\n"
        )
        sk_err = tdir / "skew_mem.stderr.log"
        sk_err.write_text(
            "[ScalaNative GC|Warning] Helix GC: Young card-scan work skew detected "
            "(IF=3.42, workers=8, maxWorkerCards=18939, totalCards=44300)\n"
            "[ScalaNative GC|Warning] Helix GC: OldMark parallel skew detected "
            "(workIF=2.85, bytesIF=1.90, workers=4)\n"
            "[Helix Memory Footprint]\n"
            "  Heap       : reserved=12884901888 B (12288.0 MiB) committed=11475615744 B (10944.0 MiB) used=11442061312 B (10912.0 MiB)\n"
            "  Heap Free  : dirty=16777216 B (16.0 MiB) muzzy=0 B clean=16777216 B (16.0 MiB)\n"
            "  Metadata   : total=137494528 B (131.1 MiB) regions=98304 B (96.0 KiB) cards=25165824 B (24.0 MiB) bitmaps=6291456 B (6.0 MiB) rsets=0 B other=105938944 B (101.0 MiB)\n"
            "  GC Buffers : runtime=480160 B (468.9 KiB) (peak=481280 B (470.0 KiB)) diagnostics=0 B (peak=0 B)\n"
            "  Zones/Libc : zones=0 claimed=0 B reserved=0 B libcUsed=17301504 B (16.5 MiB) libcCommitted=25165824 B (24.0 MiB)\n"
            "  Process OS : rss=2527404032 B (2410.3 MiB) peakRss=3756412928 B (3582.4 MiB) threadStacks=12582912 B (12.0 MiB) otherNative=0 B\n"
            "[Helix Memory Footprint]\n"
        )
        sk_ra = analyze_artifact_pair(sk_csv, sk_err)
        assert sk_ra["causes"].get("ANOMALY_YOUNG_CARD_SCAN_SKEW") == 1, sk_ra["causes"]
        assert sk_ra["causes"].get("ANOMALY_PARALLEL_SKEW") == 1, sk_ra["causes"]
        assert sk_ra["telemetry"]["card_scan_skew_events"] == 1, sk_ra["telemetry"]
        assert sk_ra["telemetry"]["parallel_skew_events"] == 1, sk_ra["telemetry"]
        assert sk_ra["telemetry"]["skew_max_if"] == 3.42, sk_ra["telemetry"]
        assert sk_ra["telemetry"]["skew_max_worker_cards"] == 18939, sk_ra["telemetry"]
        ms = sk_ra["mem_summary"]
        assert ms is not None and ms["heap_used_bytes"] == 11442061312, ms
        assert ms["heap_free_clean_bytes"] == 16777216, ms
        assert ms["runtime_buffers_bytes"] == 480160 and ms["runtime_buffers_peak_bytes"] == 481280, ms
        assert ms["process_rss_bytes"] == 2527404032 and ms["other_native_bytes"] == 0, ms

        # 8c. Verify [HELIX_DIAG_FM] parsing and sub-0.40ms [HELIX_DIAG_IY]
        #     roots-vs-prep attribution.
        fm_err = tdir / "fm_iy.stderr.log"
        fm_err.write_text(
            "[HELIX_DIAG_STW] phase=old_mark_stw total=0.420ms ttsp=0.002ms work=0.418ms "
            "(preRel=0.418 disarm=0.000 wake=0.000 post=0.000 woke=0 | arm=0.000 heavy=0.000 poll=0.001 firstAct=0/4)\n"
            "[HELIX_DIAG_FM] total=0.415ms satb=0.010ms vt=0.002ms weak=0.003ms "
            "regions=0.030ms defer=0.370ms fmUnits=2 defCount=640 empty=640 committed=1024\n"
            "[HELIX_DIAG_STW] phase=young_stw total=0.230ms ttsp=0.010ms work=0.220ms "
            "(preRel=0.220 disarm=0.000 wake=0.000 post=0.000 woke=2 | arm=0.000 heavy=0.000 poll=0.009 firstAct=0/8)\n"
            "[HELIX_DIAG_IY] total=0.218ms prep=0.008ms roots=0.205ms cset=0.005ms\n"
            "[HELIX_DIAG_STW] phase=young_stw total=0.250ms ttsp=0.010ms work=0.240ms "
            "(preRel=0.240 disarm=0.000 wake=0.000 post=0.000 woke=2 | arm=0.000 heavy=0.000 poll=0.009 firstAct=0/8)\n"
            "[HELIX_DIAG_IY] total=0.238ms prep=0.180ms roots=0.054ms cset=0.004ms\n"
        )
        fm_diag = parse_diag_stderr(fm_err)
        assert fm_diag["diag_parse_errors"] == 0, fm_diag
        assert fm_diag["causes"].get("WORK_OLD_MARK_STW") == 1, fm_diag["causes"]
        assert fm_diag["causes"].get("WORK_INIT_YOUNG_ROOTS") == 1, fm_diag["causes"]
        assert fm_diag["causes"].get("WORK_INIT_YOUNG_PREP") == 1, fm_diag["causes"]
        fm_sub = [e["sub"] for e in fm_diag["stw_diags"] if e.get("sub", {}).get("tag") == "HELIX_DIAG_FM"]
        assert len(fm_sub) == 1 and fm_sub[0]["defCount"] == 640 and abs(fm_sub[0]["defer"] - 0.37) < 1e-6, fm_sub

        # 8d. Verify [HELIX_DIAG_YC] concurrent Young cycle & region-hygiene
        #     diagnostics (partial CSet, card storm, permanent-pin Old bloat,
        #     reserve pinch) plus [HELIX_DIAG_STALL] and *.csv fallback.
        yc_err = tdir / "yc_hygiene.stderr.log"
        yc_err.write_text(
            "[HELIX_DIAG_STW] phase=young_stw total=0.260ms ttsp=0.220ms work=0.040ms "
            "(preRel=0.030 disarm=0.010 wake=0.000 post=0.000 woke=2 wBuckets=1 | "
            "arm=0.015 heavy=0.000 poll=0.200 firstAct=2/4 yields=1 maxStrag=0.190)\n"
            "[HELIX_DIAG_STW] phase=young_stw total=0.180ms ttsp=0.140ms work=0.040ms "
            "(preRel=0.030 disarm=0.010 wake=0.000 post=0.000 woke=2 wBuckets=2 | "
            "arm=0.015 heavy=0.000 poll=0.120 firstAct=2/4 yields=1 maxStrag=0.110)\n"
            "[HELIX_DIAG_YC] cycle=9.210ms cards=20071 copyKB=2 promoKB=0 "
            "cset=201 partial=1 fullScan=37 pinY=1 permPinOld=67 old=131 "
            "free=140 resY=66 survPm=8 edenW=200\n"
            "[HELIX_DIAG_YC] cycle=8.450ms cards=128 copyKB=120 promoKB=0 "
            "cset=310 partial=0 fullScan=0 pinY=0 permPinOld=3 old=64 "
            "free=72 resY=72 survPm=4 edenW=150\n"
            "[HELIX_DIAG_STALL] cause=young_evac wall=4.500ms cpu=0.120ms "
            "free=14 res=66 old=131 young=240\n"
        )
        yc_diag = parse_diag_stderr(yc_err)
        assert yc_diag["diag_parse_errors"] == 0, yc_diag
        assert yc_diag["sub_diag_count"] == 0, yc_diag
        assert yc_diag["causes"].get("CONC_PARTIAL_YOUNG_CSET") == 1, yc_diag["causes"]
        assert yc_diag["causes"].get("CONC_YOUNG_CARD_STORM") == 1, yc_diag["causes"]
        assert yc_diag["causes"].get("REGION_PERMANENT_PIN_OLD_BLOAT") == 1, yc_diag["causes"]
        assert yc_diag["causes"].get("CONC_YOUNG_RESERVE_PINCH") == 1, yc_diag["causes"]
        assert yc_diag["causes"].get("MUTATOR_ALLOC_STALL") == 1, yc_diag["causes"]
        assert yc_diag["causes"].get("SCHED_SAME_CPU_MUTATOR_STACKING") == 1, yc_diag["causes"]
        yc_t = yc_diag["telemetry"]
        assert yc_t["same_bucket_stack_events"] == 1, yc_t
        assert yc_t["yc_diag_count"] == 2 and yc_t["yc_partial_count"] == 1, yc_t
        assert yc_t["yc_card_storm_count"] == 1 and yc_t["yc_pinned_old_bloat_events"] == 1, yc_t
        assert yc_t["yc_reserve_pinch_events"] == 1, yc_t
        assert yc_t["yc_max_cards"] == 20071 and yc_t["yc_max_full_scan"] == 37, yc_t
        assert yc_t["yc_max_perm_pin_old"] == 67 and abs(yc_t["yc_max_cycle_ms"] - 9.21) < 1e-6, yc_t
        assert yc_t["alloc_stall_count"] == 1 and abs(yc_t["alloc_stall_max_ms"] - 4.5) < 1e-6, yc_t

        # Mixed A/B benchmark directory fallback (*.csv without *.gc.csv suffix)
        ab_dir = tdir / "ab_mixed"
        ab_dir.mkdir()
        (ab_dir / "commix_128M.csv").write_text("collection_type,time_ns\nminor,500000\n")
        (ab_dir / "helix_128M.csv").write_text(
            "event_type,phase,start_ns,ttsp_ns,work_ns,time_ns\n"
            "stw_pause,young_stw,1000000000,10000,20000,30000\n"
            "satb_fallback,old_mark_predrain,1000050000,1,0,41000\n"
            "gc_summary,young_gc,1000100000,145,67371008,1\n"
        )
        (ab_dir / "helix_128M.stderr.log").write_text(
            yc_err.read_text()
            + "[HELIX_DIAG_SATB] fallback=1 wait=0.041ms unacked=1 unmgdPending=0 passes=1\n"
        )
        (ab_dir / "grpc_helix_stats.csv").write_text(
            "event_type,phase,start_ns,ttsp_ns,work_ns,time_ns\n"
            "stw_pause,young_stw,2000000000,10000,20000,30000\n"
        )
        (ab_dir / "grpc_helix_stderr.log").write_text(
            "[HELIX_DIAG_SATB] fallback=1 wait=0.041ms unacked=1 unmgdPending=0 passes=1\n"
            "[HELIX_DIAG_YC] cycle=9.100ms cards=120 copyKB=64 promoKB=32 "
            "cset=16 partial=0 fullScan=0 pinY=0 permPinOld=0 old=40 "
            "free=200 resY=32 survPm=250 edenW=500 yc=88 totalPromoKB=4096\n"
        )
        ab_rep = analyze_directory(ab_dir)
        assert ab_rep["run_count"] == 2, ab_rep
        by_tag = {r["tag"]: r for r in ab_rep["runs"]}
        assert "helix_128M" in by_tag and "grpc_helix_stats" in by_tag, by_tag
        assert by_tag["helix_128M"]["satb_fallbacks"] == 1, by_tag["helix_128M"]
        assert by_tag["helix_128M"]["yc_count"] == 145, by_tag["helix_128M"]
        assert by_tag["helix_128M"]["total_promoted_bytes"] == 67371008, by_tag["helix_128M"]
        assert by_tag["grpc_helix_stats"]["satb_fallbacks"] == 1, by_tag["grpc_helix_stats"]
        assert by_tag["grpc_helix_stats"]["yc_count"] == 88, by_tag["grpc_helix_stats"]
        assert by_tag["grpc_helix_stats"]["total_promoted_bytes"] == 4096 * 1024, by_tag["grpc_helix_stats"]
        assert ab_rep["telemetry"]["yc_reserve_pinch_events"] == 1, ab_rep["telemetry"]

        # 8e. Verify Finish-Young special/weak bottleneck, Final-Mark VT stack
        #     trace bottleneck, and Old-dominated tiny-Young card-thrash causes.
        r10_err = tdir / "r10_forensic.stderr.log"
        r10_err.write_text(
            "[HELIX_DIAG_STW] phase=young_stw total=0.199ms ttsp=0.003ms work=0.196ms "
            "(preRel=0.195 disarm=0.000 wake=0.000 post=0.001 woke=2 | arm=0.000 heavy=0.000 poll=0.002 firstAct=0/4)\n"
            "[HELIX_DIAG_FY] total=0.195ms evac=0.001ms rescue=0.003ms weak=0.172ms coOld=0.000ms reclaim=0.019ms emPin=0\n"
            "[HELIX_DIAG_STW] phase=old_mark_stw total=0.224ms ttsp=0.001ms work=0.223ms "
            "(preRel=0.223 disarm=0.000 wake=0.000 post=0.000 woke=0 | arm=0.000 heavy=0.000 poll=0.001 firstAct=0/4)\n"
            "[HELIX_DIAG_FM] total=0.223ms satb=0.000ms vt=0.164ms weak=0.059ms regions=0.000ms defer=0.000ms\n"
            "[HELIX_DIAG_YC] cycle=4.225ms cards=64296 copyKB=37 promoKB=0 cset=4 partial=0 fullScan=2 pinY=2 permPinOld=2 old=951 free=65 resY=0 survPm=49 edenW=200\n"
        )
        r10_diag = parse_diag_stderr(r10_err)
        assert r10_diag["diag_parse_errors"] == 0, r10_diag
        assert r10_diag["causes"].get("WORK_YOUNG_FINISH_SPECIAL_WEAK") == 1, r10_diag["causes"]
        assert r10_diag["causes"].get("WORK_FINAL_MARK_VT_STACKS") == 1, r10_diag["causes"]
        assert r10_diag["causes"].get("CONC_OLD_DOMINATED_TINY_YOUNG_THRASH") == 1, r10_diag["causes"]

        # 8f. Verify TTSP_STALLED_MUTATOR_THRASH triggers when stalled mutators
        #     bounce back into Managed (`stalled>=2 && firstAct>=2 && ttsp>=0.5ms`),
        #     and does NOT trigger when stalled mutators stay Unmanaged (`firstAct=0`).
        r11_err = tdir / "r11_stalled_thrash.stderr.log"
        r11_err.write_text(
            "[HELIX_DIAG_STW] phase=young_stw total=2.010ms ttsp=1.950ms work=0.060ms "
            "(preRel=0.055 disarm=0.005 wake=0.000 post=0.000 woke=18 | arm=0.015 heavy=0.002 "
            "poll=1.920 firstAct=18/34 yields=12 maxStrag=1.900 | stwW=2 join=0.000 concW=0 "
            "drains=0 steals=0 | stalled=24 chase=1 free=12/512)\n"
            "[HELIX_DIAG_STW] phase=young_stw total=0.720ms ttsp=0.680ms work=0.040ms "
            "(preRel=0.038 disarm=0.002 wake=0.000 post=0.000 woke=0 | arm=0.000 heavy=0.001 "
            "poll=0.675 firstAct=0/34 yields=1 maxStrag=0.670 | stwW=2 join=0.000 concW=0 "
            "drains=0 steals=0 | stalled=24 chase=1 free=12/512)\n"
        )
        r11_diag = parse_diag_stderr(r11_err)
        assert r11_diag["diag_parse_errors"] == 0, r11_diag
        assert r11_diag["causes"].get("TTSP_STALLED_MUTATOR_THRASH") == 1, r11_diag["causes"]
        assert r11_diag["causes"].get("TTSP_POLL_STRAGGLER") == 1, r11_diag["causes"]
        assert r11_diag["telemetry"]["stalled_thrash_events"] == 1, r11_diag["telemetry"]
        assert r11_diag["telemetry"]["stalled_max"] == 24, r11_diag["telemetry"]

        # 8g. Verify MUTATOR_STALL_ASSIST_THROTTLED,
        #     WORK_STW_JOIN_OVERSUBSCRIBED_SKIPPED_SPECIALS, and CSV per-phase breakdown.
        r12_err = tdir / "r12_stall_and_vt_join.stderr.log"
        r12_err.write_text(
            "[HELIX_DIAG_STW] phase=young_stw total=1.266ms ttsp=0.006ms work=1.260ms "
            "(preRel=1.259 disarm=0.001 wake=0.000 post=0.001 woke=3 wBuckets=2 | "
            "lock=0.001 mach=0.000 arm=0.000 heavy=0.000 poll=0.004 firstAct=0/7 "
            "yields=0 maxStrag=0.000 | stwW=4 join=0.809 concW=0 drains=0 steals=0 "
            "stalled=0 chase=0 free=303/1024)\n"
            "[HELIX_DIAG_IY] total=1.259ms prep=0.037ms roots=1.175ms cset=0.047ms "
            "csetCount=479 free=303 maxCSet=396 spec=20481 skip=19744 res=482 "
            "stkKB=9 custKB=20 specKB=171 dynKB=14 dyn=0.169ms partial=0 fullScan=35 "
            "edenW=150 weighted=1\n"
            "[HELIX_DIAG_STW] phase=young_stw total=1.100ms ttsp=0.005ms work=1.095ms "
            "(preRel=1.094 disarm=0.001 wake=0.000 post=0.000 woke=3 | arm=0.000 "
            "heavy=0.000 poll=0.004 firstAct=0/7 | stwW=4 join=0.700 concW=0)\n"
            "[HELIX_DIAG_IY] total=1.090ms prep=0.020ms roots=1.050ms cset=0.020ms "
            "spec=20481 skip=0 res=0\n"
            "[HELIX_DIAG_STALL] cause=young_gc wall=29.150ms cpu=10.412ms "
            "youngWait=14.692ms oldWait=0.000ms assist=14.426ms minReg=1 free=86/1024\n"
            "[HELIX_DIAG_STALL] cause=young_gc wall=12.500ms cpu=12.100ms "
            "youngWait=0.200ms oldWait=0.000ms assist=12.200ms minReg=1 free=86/1024\n"
        )
        r12_csv = tdir / "r12_stall_and_vt_join.gc.csv"
        r12_csv.write_text(
            "event_type,phase,start_ns,ttsp_ns,work_ns,time_ns\n"
            "stw_pause,young_stw,1000000000,5000,95000,100000\n"
            "stw_pause,young_stw,1050100000,4000,146000,150000\n"
            "stw_pause,old_mark_stw,1060000000,3000,2997000,3000000\n"
            "stw_pause,old_group_stw,1070000000,2000,1798000,1800000\n"
            "alloc_stall,young_gc,1020000000,10000000,14000000,29000000\n"
        )
        r12_pair = analyze_artifact_pair(r12_csv, r12_err)
        assert r12_pair["diag_parse_errors"] == 0, r12_pair
        assert (
            r12_pair["causes"].get("WORK_STW_JOIN_OVERSUBSCRIBED_SKIPPED_SPECIALS") == 1
        ), r12_pair["causes"]
        assert r12_pair["causes"].get("WORK_STW_HELPER_JOIN") == 1, r12_pair["causes"]
        assert (
            r12_pair["causes"].get("MUTATOR_STALL_ASSIST_THROTTLED") == 1
        ), r12_pair["causes"]
        r12_t = r12_pair["telemetry"]
        assert r12_t["alloc_stall_throttled_events"] == 1, r12_t
        assert r12_t["join_oversubscribed_skipped_specials_events"] == 1, r12_t
        assert abs(r12_t["alloc_stall_young_wait_sum_ms"] - 14.892) < 1e-4, r12_t
        assert abs(r12_t["alloc_stall_assist_sum_ms"] - 26.626) < 1e-4, r12_t
        r12_pb = r12_pair["phase_breakdown"]
        assert abs(r12_pb["young_conc_p99_ms"] - 50.0) < 1e-3, r12_pb
        assert abs(r12_pb["old_mark_p99_ms"] - 3.0) < 1e-3, r12_pb
        assert abs(r12_pb["old_group_p99_ms"] - 1.8) < 1e-3, r12_pb
        assert abs(r12_pb["alloc_stall_p99_ms"] - 29.0) < 1e-3, r12_pb
        assert abs(r12_pb["alloc_stall_wait_sum_ms"] - 15.0) < 1e-3, r12_pb

        # 9. On Linux, verify LD_PRELOAD sysconf + sched_getaffinity shim live
        if sys.platform.startswith("linux") and (
            os.environ.get("CC")
            or shutil.which("clang")
            or shutil.which("gcc")
            or shutil.which("cc")
        ):
            so_p = ensure_linux_nprocs_shim(tdir, None, 2, "")
            assert so_p.exists() and so_p.stat().st_size > 0, so_p

    print("[check-helix-ttsp-gate] SELF-TEST PASS")
    return 0


def build_arg_parser() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(
        description="Helix GC Forensic STW/TTSP Diagnostic Analyzer & CI Regression Gate"
    )
    ap.add_argument(
        "--self-test", action="store_true", help="Run deterministic unit self-test"
    )
    ap.add_argument(
        "--analyze-dir",
        default="",
        help="Analyze existing *.gc.csv + *.stderr.log dir",
    )
    ap.add_argument(
        "--compare-json",
        nargs=2,
        metavar=("BEFORE_JSON", "AFTER_JSON"),
        default=None,
        help="Compare two gate or forensic JSON reports side by side",
    )
    ap.add_argument("--run-gate", action="store_true", help="Run live gRPC stress gate")
    ap.add_argument(
        "--work-dir",
        default=str(REPO_ROOT / "target" / "Debug" / "helix_ttsp_gate_run"),
        help="Output directory under target/ for live gate runs",
    )
    ap.add_argument("--binary", default="", help="Explicit path to grpchelix binary")
    ap.add_argument("--scenes", default="echo,nested,server_stream")
    ap.add_argument("--concurrencies", default="8,32")
    ap.add_argument("--heap", default="128M")
    ap.add_argument("--nprocs", type=int, default=2)
    ap.add_argument(
        "--interpose-sysconf",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Interpose OS CPU count (macOS sysconf / Linux sysconf + sched_getaffinity) to match --nprocs",
    )
    ap.add_argument("--rounds", type=int, default=3)
    ap.add_argument("--warmup", type=int, default=5)
    ap.add_argument("--duration", type=int, default=60)
    ap.add_argument("--diag-us", type=int, default=1000)
    ap.add_argument("--max-stw-p99-ms", type=float, default=1.5)
    ap.add_argument("--max-stw-worst-ms", type=float, default=5.0)
    ap.add_argument("--max-ttsp-ms", type=float, default=1.5)
    ap.add_argument("--max-ttsp-worst-ms", type=float, default=3.0)
    ap.add_argument("--max-work-ms", type=float, default=1.5)
    ap.add_argument("--max-work-worst-ms", type=float, default=3.0)
    ap.add_argument(
        "--forbid-full-stw",
        action=argparse.BooleanOptionalAction,
        default=True,
    )
    ap.add_argument(
        "--forbid-zero-cset-storm",
        action=argparse.BooleanOptionalAction,
        default=True,
    )
    ap.add_argument(
        "--baseline-json",
        default="",
        help="Baseline JSON report for non-regression check",
    )
    ap.add_argument(
        "--allow-meta-mismatch",
        action="store_true",
        default=False,
        help="Allow comparing against a baseline JSON with different heap/nprocs meta",
    )
    ap.add_argument("--protect-scenes", default="echo_c32")
    ap.add_argument("--min-qps-ratio", type=float, default=0.95)
    ap.add_argument(
        "--require-quiet-host",
        action="store_true",
        help=f"Abort with exit {BENCH_EXIT_INCONCLUSIVE} (INCONCLUSIVE) when host load ratio exceeds --max-quiet-load-ratio",
    )
    ap.add_argument("--max-quiet-load-ratio", type=float, default=0.35)
    ap.add_argument(
        "--preserve-helix-env",
        action="store_true",
        help="Keep ambient GC_HELIX_* env vars instead of scrubbing them",
    )
    ap.add_argument(
        "--strict-freshness",
        action="store_true",
        help="Fail fast (rc=2) if target grpcHelix binary is older than gc/helix sources",
    )
    ap.add_argument("--out", default="", help="Optional JSON output report path")
    return ap


def main() -> int:
    ap = build_arg_parser()
    args = ap.parse_args()
    if args.self_test:
        return run_self_test()
    if args.compare_json:
        b_data = json.loads(Path(args.compare_json[0]).read_text(encoding="utf-8"))
        a_data = json.loads(Path(args.compare_json[1]).read_text(encoding="utf-8"))
        print(compare_reports(b_data, a_data))
        return 0
    if args.analyze_dir:
        rep = analyze_directory(Path(args.analyze_dir).resolve())
        print_analysis_summary(rep)
        if args.out:
            out_p = Path(args.out)
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(json.dumps(rep, indent=2))
        return 0
    if args.run_gate:
        return run_live_gate(args)
    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())
