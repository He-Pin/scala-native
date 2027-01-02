#!/usr/bin/env python3
"""
Helix GC Microarchitectural Roofline & Cache-Line False-Sharing Gate.

Catches hardware-level scaling bottlenecks invisible to logical safety & work-span
models (MESI HITM false sharing on hot concurrent fields/card tables, and DRAM
bandwidth saturation / pthread-wakeup oversubscription in `maxUsefulThreadsForTask`).

Three verification gates:
  Gate A — Self-Test (Broken Microarchitecture Rejection):
    Confirms the gate rejects:
      1. Non-64B-aligned or oversized (>64) card fine batch (MESI HITM / skew)
      2. Unpadded adjacent hot write fields sharing a hardware cache line
      3. Oversubscribed pure-BW thread formula (128 cards/worker on OldMergeCards)

  Gate B — Static C Source + Compiled Host `offsetof` Cache-Line Isolation Audit:
    - Parses Helix C headers/sources for card-batch alignment & `_Alignas` guards
    - Compiles & runs a small C ABI verifier strictly under
      `target/Debug/formal-runs/roofline/` (with `TMPDIR` pinned there so clang
      never writes temp `.o` files into `/tmp` or `/var/folders`) asserting exact
      `sizeof` and `offsetof` separation >= `HELIX_CACHE_LINE_SIZE` across all
      hot concurrent `HelixHeap` pools, cursors, copier stripes, and
      `HelixWorkerMetrics` slots.

  Gate C — Analytical Roofline DRAM Bandwidth & Saturation Model:
    - Derives exact per-MiB DRAM byte traffic directly from Helix header constants
      (`HELIX_CARD_SHIFT`, `HELIX_BITMAP_GRANULARITY_SHIFT`, `HELIX_SPAN_SHIFT`)
      for all 7 parallel phases across 3 hardware profiles (`Apple_M4_10C`,
      `Cloud_16C_DDR4`, `Server_64C_DDR5`).
    - Cross-checks ALL parsed `HelixWorkers.c` `maxUsefulThreadsForTask` formulas
      (`YoungEvac`, `OldMark`/`FullMark`, `OldBuildRSet`/`OldUpdateRefs`,
      `OldMergeCards`, `ReclaimRegions`) against hardware saturation `P_sat` and
      OS condvar wakeup latency.
"""

from __future__ import annotations

import math
import os
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HELIX_DIR = os.path.join(
    REPO_ROOT, "nativelib", "src", "main", "resources", "scala-native", "gc", "helix"
)
GC_DIR = os.path.join(
    REPO_ROOT, "nativelib", "src", "main", "resources", "scala-native", "gc"
)
NATIVELIB_INC = os.path.join(
    REPO_ROOT, "nativelib", "src", "main", "resources", "scala-native"
)
RUN_DIR = os.path.join(REPO_ROOT, "target", "Debug", "formal-runs", "roofline")


def _read_text(path: str) -> str:
    with open(path, "r", encoding="utf-8") as f:
        return f.read()


def _extract_c_uint_macro(text: str, macro: str) -> int:
    m = re.search(
        rf"#define\s+{re.escape(macro)}\s+\(\([^)]+\)\s*(\d+)U?\)|"
        rf"#define\s+{re.escape(macro)}\s+(\d+)U?",
        text,
    )
    if not m:
        raise AssertionError(f"Could not find macro {macro} in Helix header")
    val = m.group(1) or m.group(2)
    return int(val)


def _strip_c_comments(src: str) -> str:
    """Remove C `/* ... */` and `// ...` comments without splicing tokens,
    preserving string/char literals and exact line count."""

    def _repl(m: re.Match[str]) -> str:
        tok = m.group(0)
        if tok[0] in ('"', "'"):
            return tok
        newlines = tok.count("\n")
        return (" " + "\n" * newlines) if newlines > 0 else " "

    return re.sub(
        r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|/\*.*?\*/|//[^\n]*',
        _repl,
        src,
        flags=re.S,
    )


def _extract_c_function_body(src: str, func_name: str) -> str:
    """Extract a C function body by balanced braces (resilient to nested blocks)."""
    m = re.search(rf"\b{re.escape(func_name)}\s*\([^)]*\)\s*\{{", src, re.S)
    if not m:
        raise AssertionError(f"Could not locate C function `{func_name}`")
    depth = 1
    i = m.end()
    n = len(src)
    while i < n and depth > 0:
        ch = src[i]
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
        i += 1
    if depth != 0:
        raise AssertionError(f"Unbalanced braces in C function `{func_name}`")
    return src[m.end() : i - 1]


def _extract_case_block(src: str, case_header_regex: str) -> str:
    m = re.search(case_header_regex, src)
    if not m:
        raise AssertionError(f"Could not locate case block matching {case_header_regex}")
    rest = src[m.end() :]
    m_end = re.search(r"\n\s*(?:case\s+HELIX_TASK_|default\s*:)", rest)
    return rest[: m_end.start()] if m_end else rest


def _check_card_batch_alignment(
    fine_batch: int, clear_batch: int, merge_batches: List[int]
) -> None:
    # 1 byte per card -> 64 cards = 64B cache line (matching both x86_64/ARM64
    # cache-line boundary and formal Layer-2 Two-Gear fineBatch <= 64 bound);
    # 128 cards = 128B Apple Silicon coherence granule for bulk clear/merge.
    assert fine_batch > 0 and (fine_batch % 64) == 0 and fine_batch <= 64, (
        f"HELIX_CARD_FINE_BATCH={fine_batch} must be 64 (multiple of 64B card "
        "cache line and <= 64 Two-Gear span bound)!"
    )
    assert clear_batch > 0 and (clear_batch % 128) == 0, (
        f"HELIX_CARD_CSET_CLEAR_BATCH={clear_batch} is not a 128B granule multiple!"
    )
    for mb in merge_batches:
        assert mb > 0 and (mb % 128) == 0, (
            f"OldMergeCards batch={mb} is not a 128B granule multiple!"
        )


def _check_offset_isolation(
    extents: Dict[str, Tuple[int, int]], cache_line: int
) -> None:
    """Verify every probed hot concurrent field is cache-line aligned AND its
    entire `[off, off + size)` byte extent occupies strictly disjoint hardware
    cache lines from every other probed field (catching both unaligned sharing
    and multi-line struct extent overlap)."""
    ordered = sorted(extents.items(), key=lambda kv: kv[1][0])
    for name, (off, sz) in ordered:
        assert sz > 0, f"Invalid zero size for `{name}`"
        assert (off % cache_line) == 0, (
            f"Hot concurrent field `{name}` offset={off} is NOT aligned to "
            f"HELIX_CACHE_LINE_SIZE={cache_line}!"
        )
    for i in range(len(ordered) - 1):
        n0, (o0, s0) = ordered[i]
        n1, (o1, _s1) = ordered[i + 1]
        end_line0 = (o0 + s0 - 1) // cache_line
        start_line1 = o1 // cache_line
        assert start_line1 > end_line0, (
            f"False sharing detected: `{n0}` [{o0}..{o0 + s0}) (endLine={end_line0}) "
            f"overlaps `{n1}` [{o1}..{o1 + _s1}) (startLine={start_line1}) on "
            f"{cache_line}B hardware cache lines!"
        )


def _check_merge_cards_wakeup_policy(
    cards_per_worker: int,
    max_threads_cap: int,
    small_heap_bytes: int,
    card_shift: int,
    per_core_bw_gbps: float,
    wake_latency_us: float,
) -> None:
    """Reject policies that wake multiple OS threads for sub-wakeup card merges."""
    small_cards = small_heap_bytes >> card_shift
    threads_woken = min(
        max(1, (small_cards + cards_per_worker - 1) // cards_per_worker),
        max_threads_cap,
    )
    # 3 byte tables scanned (drainCards + snapCards + deltaSnapCards) = 3 bytes/card
    bytes_read = small_cards * 3.0
    single_core_us = (bytes_read / (per_core_bw_gbps * 1e9)) * 1e6
    if single_core_us < wake_latency_us:
        assert threads_woken == 1, (
            f"Oversubscription detected: OldMergeCards on {small_heap_bytes // (1 << 20)}MB heap "
            f"takes {single_core_us:.1f}us (< wake={wake_latency_us:.0f}us) on 1 core, "
            f"but cards_per_worker={cards_per_worker} wakes {threads_woken} threads!"
        )
    assert max_threads_cap <= 16, (
        f"OldMergeCards pure DRAM-BW cap={max_threads_cap} > 16 oversubscribes DRAM bus!"
    )


@dataclass(frozen=True)
class ParsedHelixGeometry:
    cache_line: int
    card_shift: int
    granule_shift: int
    span_shift: int
    max_gc_threads: int
    fine_batch: int
    young_cards_per_worker: int
    rset_cards_per_worker: int
    rset_max_cap: int
    updref_cards_per_worker: int
    merge_cards_per_worker: int
    merge_max_cap: int
    mark_mib_per_worker: int
    reclaim_mib_per_worker: int
    reclaim_max_cap: int
    preclear_mib_per_worker: int
    preclear_max_cap: int


# =============================================================================
# Gate A: Self-Test (Broken Microarchitecture Rejection)
# =============================================================================
def run_gate_a_self_test() -> None:
    print("=== [Roofline Gate A] Self-Test (False Sharing & Oversubscription Rejection) ===")
    const_h = _read_text(os.path.join(HELIX_DIR, "HelixConstants.h"))
    parsed_card_shift = _extract_c_uint_macro(const_h, "HELIX_CARD_SHIFT")

    # 1. Broken card batch (48 cards = non-64B multiple, or 128 > 64 span bound) MUST be caught
    for bad_fine in (48, 128):
        caught = False
        try:
            _check_card_batch_alignment(bad_fine, 1024, [1024, 8192])
        except AssertionError:
            caught = True
        assert caught, f"Self-test 1 failed: did not reject bad fine_batch={bad_fine}!"
    print("  [Self-Test 1 PASS] Caught non-64B (48) and >64-span (128) card fine batches.")

    # 2a. Broken adjacent unpadded active pools (unaligned offset=280) MUST be caught
    caught_align = False
    try:
        _check_offset_isolation(
            {"activeYoungPool": (256, 24), "activeOldCopyPool": (280, 24)},
            cache_line=64,
        )
    except AssertionError as e:
        assert "NOT aligned" in str(e)
        caught_align = True
    assert caught_align, "Self-test 2a failed: did not reject unaligned adjacent active pools!"

    # 2b. Aligned multi-line extent overlap (`[256..384)` overlaps cursor at `320`)
    # MUST pass start-alignment and be caught specifically by the extent-overlap check!
    caught_overlap = False
    try:
        _check_offset_isolation(
            {"activeYoungPool": (256, 128), "taskCursor": (320, 8)},
            cache_line=64,
        )
    except AssertionError as e:
        assert "False sharing detected" in str(e)
        caught_overlap = True
    assert caught_overlap, "Self-test 2b failed: did not reject aligned multi-line extent overlap!"
    print("  [Self-Test 2 PASS] Caught both unaligned adjacent pools (280%64!=0) and aligned multi-line overlap ([256..384) vs 320).")

    # 3. Legacy OldMergeCards 128 cards/worker waking 64 threads on 12 MB heap MUST be caught
    caught_wake = False
    try:
        _check_merge_cards_wakeup_policy(
            cards_per_worker=128,
            max_threads_cap=64,
            small_heap_bytes=12 << 20,
            card_shift=parsed_card_shift,
            per_core_bw_gbps=30.0,
            wake_latency_us=25.0,
        )
    except AssertionError:
        caught_wake = True
    assert caught_wake, "Self-test 3 failed: did not reject legacy 128-card OldMergeCards wakeup!"
    print("  [Self-Test 3 PASS] Caught legacy 128-card OldMergeCards pthread wakeup storm on 12MB heap.")


# =============================================================================
# Gate B: Static Source + Compiled Host `offsetof` Cache-Line Isolation Audit
# =============================================================================
def run_gate_b_cache_line_audit() -> ParsedHelixGeometry:
    print("\n=== [Roofline Gate B] Static Source + Compiled Host Cache-Line ABI Audit ===")
    const_h = _read_text(os.path.join(HELIX_DIR, "HelixConstants.h"))
    heap_h = _read_text(os.path.join(HELIX_DIR, "HelixHeap.h"))
    region_h = _read_text(os.path.join(HELIX_DIR, "HelixRegion.h"))
    old_evac_c = _read_text(os.path.join(HELIX_DIR, "HelixOldEvac.c"))
    workers_c = _read_text(os.path.join(HELIX_DIR, "HelixWorkers.c"))

    card_shift = _extract_c_uint_macro(const_h, "HELIX_CARD_SHIFT")
    max_gc_threads = _extract_c_uint_macro(const_h, "HELIX_MAX_GC_THREADS")
    fine_batch = _extract_c_uint_macro(const_h, "HELIX_CARD_FINE_BATCH")
    clear_batch = _extract_c_uint_macro(const_h, "HELIX_CARD_CSET_CLEAR_BATCH")

    old_evac_clean = _strip_c_comments(old_evac_c)
    merge_fn_body = _extract_c_function_body(old_evac_clean, "helix_workerOldMergeCards")
    if re.search(r"\bHelixFj_ClaimOwn\s*\(", merge_fn_body) and re.search(
        r"\bHelixFj_TryStealHalfNuma\s*\(", merge_fn_body
    ):
        # Two-Gear + ForkJoin path: pin enum `HELIX_OLD_MERGE_QUANTUM_CARDS ==
        # (1U << HELIX_OLD_MERGE_QUANTUM_SHIFT)` with non-octal shift bounds,
        # verify quantum stride, reject unaudited prefix/postfix/compound
        # mutations, and verify EVERY `maxClaim` assignment plus nonzero floor.
        u_sfx = r"(?:[uU](?:[lL]{1,2})?|[lL]{1,2}[uU]?)?"
        m_enum = re.search(
            rf"enum\s*\{{\s*HELIX_OLD_MERGE_QUANTUM_SHIFT\s*=\s*([1-9]\d*){u_sfx}\s*,\s*"
            rf"HELIX_OLD_MERGE_QUANTUM_CARDS\s*=\s*\(\s*1{u_sfx}\s*<<\s*HELIX_OLD_MERGE_QUANTUM_SHIFT\s*\)\s*\}}\s*;",
            old_evac_clean,
        )
        assert m_enum, (
            "Could not verify HELIX_OLD_MERGE_QUANTUM_CARDS == (1U << HELIX_OLD_MERGE_QUANTUM_SHIFT) enum in HelixOldEvac.c"
        )
        q_shift = int(m_enum.group(1))
        assert 7 <= q_shift <= 20, (
            f"HELIX_OLD_MERGE_QUANTUM_SHIFT={q_shift} out of safe range [7..20]"
        )
        q_cards = 1 << q_shift
        q_body = _extract_c_function_body(old_evac_clean, "processOldMergeCardsQuantum")
        assert re.search(
            r"\bcEnd\s*=\s*cStart\s*\+\s*HELIX_OLD_MERGE_QUANTUM_CARDS\s*;", q_body
        ), "processOldMergeCardsQuantum must compute cEnd = cStart + HELIX_OLD_MERGE_QUANTUM_CARDS"
        assert not re.search(
            r"(?:\+\+|--)\s*maxClaim\b|\bmaxClaim\s*(?:<<=|>>=|[-+&|*/^%]=|\+\+|--)",
            merge_fn_body,
        ), "Prefix/postfix/compound mutations on maxClaim in helix_workerOldMergeCards are forbidden"
        all_claim_assigns = re.findall(
            r"\bmaxClaim\s*(?<![!<>=+\-&|*/^%])=(?!=)\s*([^;]+);", merge_fn_body
        )
        assert all_claim_assigns, (
            "Could not locate ForkJoin maxClaim assignments in helix_workerOldMergeCards"
        )
        has_masked_q = False
        claim_consts: List[int] = []
        for rhs in all_claim_assigns:
            rhs_s = rhs.strip()
            m_num = re.match(rf"^(?:\(\s*size_t\s*\)\s*)?([1-9]\d*|0){u_sfx}$", rhs_s)
            if m_num:
                claim_consts.append(int(m_num.group(1)))
            else:
                is_exact_q = bool(
                    re.match(
                        r"^(?:\(\s*size_t\s*\)\s*)?HELIX_OLD_MERGE_QUANTUM_CARDS$",
                        rhs_s,
                    )
                )
                is_masked_q = bool(
                    re.match(
                        rf"^(?:\(\s*size_t\s*\)\s*)?(?:\([^();|^?:,]+\)|[A-Za-z_]\w*)\s*&\s*~\s*\(\s*(?:\(\s*size_t\s*\)\s*)?HELIX_OLD_MERGE_QUANTUM_CARDS\s*-\s*1{u_sfx}\s*\)$",
                        rhs_s,
                    )
                )
                assert is_exact_q or is_masked_q, (
                    f"Unaligned dynamic maxClaim assignment in helix_workerOldMergeCards: {rhs_s}"
                )
                if is_masked_q:
                    has_masked_q = True
        if has_masked_q:
            assert re.search(
                r"if\s*\(\s*maxClaim\s*<\s*HELIX_OLD_MERGE_QUANTUM_CARDS\s*\)\s*\{\s*maxClaim\s*=\s*HELIX_OLD_MERGE_QUANTUM_CARDS\s*;\s*\}",
                merge_fn_body,
            ), "Masked dynamic maxClaim must be guarded by nonzero floor `if (maxClaim < HELIX_OLD_MERGE_QUANTUM_CARDS)`"
        merge_batches = [q_cards] + claim_consts
    else:
        m_merge = re.search(
            r"\btotalCards\s*>=\s*\d+U?\s*\?\s*(\d+)U?\s*:\s*(\d+)U?",
            merge_fn_body,
            re.S,
        )
        if m_merge:
            merge_batches = [int(m_merge.group(1)), int(m_merge.group(2))]
        else:
            batch_assigns = re.findall(r"\b\w*batch\w*\s*=", merge_fn_body, re.I)
            assert len(batch_assigns) == 1, (
                f"Expected exactly 1 batch constant in helix_workerOldMergeCards, found {batch_assigns}"
            )
            m_const = re.search(
                r"\bconst\s+size_t\s+batch\s*=\s*(\d+)[uU]?\s*;", merge_fn_body
            )
            assert m_const, "Could not locate batch sizes in helix_workerOldMergeCards"
            merge_batches = [int(m_const.group(1))]
    _check_card_batch_alignment(fine_batch, clear_batch, merge_batches)

    # Verify compile-time guards in headers
    assert re.search(
        r"_Static_assert\s*\(\s*sizeof\s*\(\s*HelixRegion\s*\)\s*==\s*64", region_h
    ), "Missing sizeof(HelixRegion) == 64 _Static_assert in HelixRegion.h!"
    assert re.search(
        r"sizeof\s*\(\s*HelixWorkerMetrics\s*\)\s*%\s*HELIX_CACHE_LINE_SIZE", heap_h
    ), "Missing HelixWorkerMetrics cache-line padding _Static_assert in HelixHeap.h!"
    assert re.search(
        r"sizeof\s*\(\s*HelixActiveRegionPool\s*\)\s*%\s*HELIX_CACHE_LINE_SIZE", heap_h
    ), "Missing HelixActiveRegionPool cache-line padding _Static_assert in HelixHeap.h!"
    assert re.search(
        r"sizeof\s*\(\s*HelixMediumSuperPool\s*\)\s*%\s*HELIX_CACHE_LINE_SIZE", heap_h
    ), "Missing HelixMediumSuperPool cache-line padding _Static_assert in HelixHeap.h!"
    assert re.search(
        r"sizeof\s*\(\s*HelixHotFreeMag\s*\)\s*%\s*HELIX_CACHE_LINE_SIZE", heap_h
    ), "Missing HelixHotFreeMag cache-line padding _Static_assert in HelixHeap.h!"

    # Parse every thread-scaling case block strictly inside maxUsefulThreadsForTask
    max_useful_body = _extract_c_function_body(workers_c, "maxUsefulThreadsForTask")
    rset_blk = _extract_case_block(max_useful_body, r"case\s+HELIX_TASK_OLD_BUILD_RSET:")
    m_rset = re.search(r"\+\s*(\d+)U?\)\s*/\s*(\d+)U?", rset_blk)
    m_rcap = re.search(r"t\s*>\s*(\d+)\s*\?\s*(\d+)\s*:\s*t", rset_blk)
    assert m_rset and int(m_rset.group(1)) == int(m_rset.group(2)) - 1, (
        "Could not parse exact ceil divisor in OLD_BUILD_RSET"
    )
    assert m_rcap and int(m_rcap.group(1)) == int(m_rcap.group(2)), (
        "Could not parse thread cap in OLD_BUILD_RSET"
    )
    rset_cards_per_worker = int(m_rset.group(2))
    rset_max_cap = int(m_rcap.group(1))

    updref_blk = _extract_case_block(max_useful_body, r"case\s+HELIX_TASK_OLD_UPDATE_REFS:")
    m_upd = re.search(r"\+\s*(\d+)U?\)\s*/\s*(\d+)U?", updref_blk)
    assert m_upd and int(m_upd.group(1)) == int(m_upd.group(2)) - 1, (
        "Could not parse exact ceil divisor in OLD_UPDATE_REFS"
    )
    updref_cards_per_worker = int(m_upd.group(2))

    merge_blk = _extract_case_block(max_useful_body, r"case\s+HELIX_TASK_OLD_MERGE_CARDS:")
    m_mdiv = re.search(r"\+\s*(\d+)U?\)\s*/\s*(\d+)U?", merge_blk)
    m_mcap = re.search(r"t\s*>\s*(\d+)\s*\?\s*(\d+)\s*:\s*t", merge_blk)
    assert m_mdiv and int(m_mdiv.group(1)) == int(m_mdiv.group(2)) - 1, (
        "Could not parse exact ceil divisor in OLD_MERGE_CARDS"
    )
    assert m_mcap and int(m_mcap.group(1)) == int(m_mcap.group(2)), (
        "Could not parse thread cap in OLD_MERGE_CARDS"
    )
    merge_cards_per_worker = int(m_mdiv.group(2))
    merge_max_cap = int(m_mcap.group(1))

    young_blk = _extract_case_block(max_useful_body, r"case\s+HELIX_TASK_YOUNG_EVAC:")
    m_ydiv = re.search(r"\+\s*(\d+)U?\)\s*/\s*(\d+)U?", young_blk)
    assert m_ydiv and int(m_ydiv.group(1)) == int(m_ydiv.group(2)) - 1, (
        "Could not parse exact ceil divisor in YOUNG_EVAC"
    )
    young_cards_per_worker = int(m_ydiv.group(2))

    reclaim_blk = _extract_case_block(max_useful_body, r"case\s+HELIX_TASK_RECLAIM_REGIONS:")
    m_rec = re.search(
        r"stepBytes\s*=\s*\(\s*size_t\s*\)\s*(\d+)U?\s*\*\s*1024U?\s*\*\s*1024U?",
        reclaim_blk,
    )
    m_recceil = re.search(
        r"\(\s*\w+\s*\+\s*stepBytes\s*-\s*1U?\s*\)\s*/\s*stepBytes",
        reclaim_blk,
    )
    m_reccap = re.search(r"t\s*>\s*(\d+)\s*\?\s*(\d+)\s*:\s*t", reclaim_blk)
    assert m_rec, "Could not parse byte-weighted stepBytes in RECLAIM_REGIONS"
    assert m_recceil, "Could not verify exact ceil(bytes / stepBytes) in RECLAIM_REGIONS"
    assert m_reccap and int(m_reccap.group(1)) == int(m_reccap.group(2)), (
        "Could not parse thread cap in RECLAIM_REGIONS"
    )
    reclaim_mib_per_worker = int(m_rec.group(1))
    reclaim_max_cap = int(m_reccap.group(1))

    preclear_blk = _extract_case_block(
        max_useful_body, r"case\s+HELIX_TASK_OLD_PRECLEAR_METADATA:"
    )
    m_pc = re.search(
        r"stepBytes\s*=\s*\(\s*size_t\s*\)\s*(\d+)U?\s*\*\s*1024U?\s*\*\s*1024U?",
        preclear_blk,
    )
    m_pcceil = re.search(
        r"\(\s*\w+\s*\+\s*stepBytes\s*-\s*1U?\s*\)\s*/\s*stepBytes",
        preclear_blk,
    )
    m_pccap = re.search(r"t\s*>\s*(\d+)\s*\?\s*(\d+)\s*:\s*t", preclear_blk)
    assert m_pc, "Could not parse byte-weighted stepBytes in OLD_PRECLEAR_METADATA"
    assert m_pcceil, "Could not verify exact ceil(bytes / stepBytes) in OLD_PRECLEAR_METADATA"
    assert m_pccap and int(m_pccap.group(1)) == int(m_pccap.group(2)), (
        "Could not parse thread cap in OLD_PRECLEAR_METADATA"
    )
    preclear_mib_per_worker = int(m_pc.group(1))
    preclear_max_cap = int(m_pccap.group(1))

    mark_blk = _extract_case_block(
        max_useful_body, r"case\s+HELIX_TASK_OLD_MARK:\s*case\s+HELIX_TASK_FULL_MARK:"
    )
    m_mark = re.search(
        r"/\s*\(\s*(\d+)U?\s*\*\s*1024U?\s*\*\s*1024U?\s*\)", mark_blk
    )
    assert m_mark, "Could not parse MiB/worker divisor in OLD_MARK/FULL_MARK"
    mark_mib_per_worker = int(m_mark.group(1))

    # Compile & run exact host C `offsetof` verifier strictly inside target/Debug/
    # (pinning TMPDIR to RUN_DIR so clang never writes temp `.o` into /var/folders).
    os.makedirs(RUN_DIR, exist_ok=True)
    c_src = os.path.join(RUN_DIR, "check_offsets.c")
    bin_name = "check_offsets.exe" if sys.platform == "win32" else "check_offsets"
    bin_path = os.path.join(RUN_DIR, bin_name)
    with open(c_src, "w", encoding="utf-8") as f:
        f.write(
            r"""
#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include "HelixHeap.h"
#include "HelixCollectorInternal.h"

int main(void) {
    printf("CACHE_LINE=%zu\n", (size_t)HELIX_CACHE_LINE_SIZE);
    printf("GRANULE_SHIFT=%zu\n", (size_t)HELIX_BITMAP_GRANULARITY_SHIFT);
    printf("SPAN_SHIFT=%zu\n", (size_t)HELIX_SPAN_SHIFT);
    printf("SIZE_BARRIER_STATE=%zu\n", sizeof(HelixBarrierState));
    printf("SIZE_REGION=%zu\n", sizeof(HelixRegion));
    printf("SIZE_MUTATOR=%zu\n", sizeof(HelixMutatorThread));
    printf("SIZE_WORKER_METRICS=%zu\n", sizeof(HelixWorkerMetrics));
    printf("SIZE_ACTIVE_POOL=%zu\n", sizeof(HelixActiveRegionPool));
    printf("SIZE_MEDIUM_POOL=%zu\n", sizeof(HelixMediumSuperPool));
    printf("SIZE_HOT_FREE_MAG=%zu\n", sizeof(HelixHotFreeMag));
    printf("SIZE_COPIER_STRIPE=%zu\n", sizeof(HelixEvacCopierStripe));
#define PROBE_FIELD(f) \
    printf("EXT_%s=%zu,%zu\n", #f, offsetof(HelixHeap, f), sizeof(((HelixHeap *)0)->f))
    PROBE_FIELD(heapCommittedBytes);
    PROBE_FIELD(regionLock);
    PROBE_FIELD(freeRegionCount);
    PROBE_FIELD(youngRegionCount);
    PROBE_FIELD(oldRegionCount);
    PROBE_FIELD(hotFreeMag);
    PROBE_FIELD(activeYoungPool);
    PROBE_FIELD(activeOldCopyPool);
    PROBE_FIELD(activeOldLeafCopyPool);
    PROBE_FIELD(activeSurvivorCopyPool);
    PROBE_FIELD(activePinnedPool);
    PROBE_FIELD(activeRawPtrPool);
    PROBE_FIELD(activeMediumPool);
    PROBE_FIELD(activeMediumLeafPool);
    PROBE_FIELD(decayChurnSketch);
    PROBE_FIELD(gcCycleLock);
    PROBE_FIELD(phase);
    PROBE_FIELD(youngGcCount);
    PROBE_FIELD(mediumSuperRegionAllocs);
    PROBE_FIELD(hasRecycledRegions);
    PROBE_FIELD(youngPromotedBytes);
    PROBE_FIELD(directOldAllocBytes);
    PROBE_FIELD(youngAllocatedRegions);
    PROBE_FIELD(promotionRateBps);
    PROBE_FIELD(workerSignalEpoch);
    PROBE_FIELD(runningWorkersHint);
    PROBE_FIELD(workerSlots);
    PROBE_FIELD(evacCopierStripes);
    PROBE_FIELD(evacAbortState);
    PROBE_FIELD(youngAssistInFlight);
    PROBE_FIELD(specialPendingHead);
    PROBE_FIELD(specialDrainStatus);
    PROBE_FIELD(specialObjectsLock);
    PROBE_FIELD(oldCardHotSketch);
    PROBE_FIELD(oldMarkWorkingWorkers);
    PROBE_FIELD(youngEvacWorkingWorkers);
    PROBE_FIELD(taskCursor);
    PROBE_FIELD(oldPhase4Cursor);
    PROBE_FIELD(oldPreclearCursor);
    PROBE_FIELD(youngCardCursor);
    PROBE_FIELD(workerMetrics);
    PROBE_FIELD(taskSkewReports);
    PROBE_FIELD(bgInitState);
#undef PROBE_FIELD
#define PROBE_GROUP(g, ty, f) \
    printf("GRP_%s:%s=%zu,%zu\n", g, #f, offsetof(ty, f), sizeof(((ty *)0)->f))
    PROBE_GROUP("Mutator", HelixMutatorThread, tlab);
    PROBE_GROUP("Mutator", HelixMutatorThread, state);
    PROBE_GROUP("Mutator", HelixMutatorThread, satbAckEpoch);
    PROBE_GROUP("ActivePool", HelixActiveRegionPool, slots);
    PROBE_GROUP("ActivePool", HelixActiveRegionPool, stripeRefillMask);
    PROBE_GROUP("HotFreeMag", HelixHotFreeMag, slots);
    PROBE_GROUP("HotFreeMag", HelixHotFreeMag, head);
    PROBE_GROUP("HotFreeMag", HelixHotFreeMag, tail);
    printf("APOOL_STRIPE_COUNT=%zu,%zu\n",
           offsetof(HelixActiveRegionPool, stripeCount),
           sizeof(((HelixActiveRegionPool *)0)->stripeCount));
    PROBE_GROUP("StwRootScan", HelixStwRootScanState, committed);
    PROBE_GROUP("StwRootScan", HelixStwRootScanState, mutatorCursor);
    PROBE_GROUP("StwRootScan", HelixStwRootScanState, customRootCursor);
    PROBE_GROUP("StwRootScan", HelixStwRootScanState, specialCursor);
    PROBE_GROUP("StwRootScan", HelixStwRootScanState, rangeChunkCursor);
    PROBE_GROUP("StwRootScan", HelixStwRootScanState, specialYoungSkipped);
    PROBE_GROUP("StwRescue", HelixStwRescueState, regionIds);
    PROBE_GROUP("StwRescue", HelixStwRescueState, cursor);
    PROBE_GROUP("StwRescue", HelixStwRescueState, pinnedNewRegion);
    PROBE_GROUP("StwScrub", HelixStwScrubState, regionIds);
    PROBE_GROUP("StwScrub", HelixStwScrubState, cursor);
    PROBE_GROUP("StwPrune", HelixStwPruneSpecialsState, entries);
    PROBE_GROUP("StwPrune", HelixStwPruneSpecialsState, cursor);
    PROBE_GROUP("StwTraceVt", HelixStwTraceVtState, trace);
    PROBE_GROUP("StwTraceVt", HelixStwTraceVtState, specialCursor);
    PROBE_GROUP("StwTraceVt", HelixStwTraceVtState, vtSkipped);
    PROBE_GROUP("StwFinalMark", HelixStwFinalMarkRegionsState, committed);
    PROBE_GROUP("StwFinalMark", HelixStwFinalMarkRegionsState, cursor);
    PROBE_GROUP("StwFinalMark", HelixStwFinalMarkRegionsState, reclaimCount);
#undef PROBE_GROUP
    return 0;
}
"""
        )

    cc = (
        os.environ.get("CC")
        or shutil.which("clang")
        or shutil.which("gcc")
        or "cc"
    )
    run_env = dict(os.environ)
    run_env["TMPDIR"] = RUN_DIR

    def _run_abi_probe(
        override_cl: Optional[int],
    ) -> Tuple[
        Dict[str, int],
        Dict[str, Tuple[int, int]],
        Dict[str, Dict[str, Tuple[int, int]]],
    ]:
        cmd = [
            cc,
            "-std=c11",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wno-unused-function",
            "-DSCALANATIVE_GC_HELIX",
            "-DSCALANATIVE_MULTITHREADING_ENABLED",
            f"-I{NATIVELIB_INC}",
            f"-I{GC_DIR}",
            f"-I{HELIX_DIR}",
        ]
        if override_cl is not None:
            cmd.append(f"-DHELIX_CACHE_LINE_SIZE={override_cl}")
        cmd.extend([c_src, "-o", bin_path])
        subprocess.run(cmd, check=True, env=run_env)
        out = subprocess.check_output([bin_path], text=True, env=run_env)
        vals_map: Dict[str, int] = {}
        heap_extents: Dict[str, Tuple[int, int]] = {}
        group_extents: Dict[str, Dict[str, Tuple[int, int]]] = {}
        apool_sc: Optional[Tuple[int, int]] = None
        for line in out.strip().splitlines():
            k, v = line.split("=", 1)
            k = k.strip()
            v = v.strip()
            if k.startswith("EXT_"):
                off_s, sz_s = v.split(",", 1)
                heap_extents[k[4:]] = (int(off_s), int(sz_s))
            elif k.startswith("GRP_"):
                grp, fld = k[4:].split(":", 1)
                off_s, sz_s = v.split(",", 1)
                group_extents.setdefault(grp, {})[fld] = (int(off_s), int(sz_s))
            elif k == "APOOL_STRIPE_COUNT":
                off_s, sz_s = v.split(",", 1)
                apool_sc = (int(off_s), int(sz_s))
            else:
                vals_map[k] = int(v)

        cur_cl = vals_map["CACHE_LINE"]
        if override_cl is not None:
            assert cur_cl == override_cl, (
                f"Expected override HELIX_CACHE_LINE_SIZE={override_cl}, got {cur_cl}"
            )
        assert cur_cl in (32, 64, 128, 256), f"Unexpected HELIX_CACHE_LINE_SIZE={cur_cl}"
        g_shift = vals_map["GRANULE_SHIFT"]
        s_shift = vals_map["SPAN_SHIFT"]
        assert g_shift in (3, 4), f"Unexpected HELIX_BITMAP_GRANULARITY_SHIFT={g_shift}"
        assert s_shift == 10 + g_shift, (
            f"Unexpected HELIX_SPAN_SHIFT={s_shift} for granule_shift={g_shift}"
        )
        assert vals_map["SIZE_BARRIER_STATE"] <= 64
        assert vals_map["SIZE_REGION"] == 64
        assert (vals_map["SIZE_MUTATOR"] % cur_cl) == 0
        assert (vals_map["SIZE_WORKER_METRICS"] % cur_cl) == 0
        assert (vals_map["SIZE_ACTIVE_POOL"] % cur_cl) == 0
        assert (vals_map["SIZE_MEDIUM_POOL"] % cur_cl) == 0
        assert (vals_map["SIZE_HOT_FREE_MAG"] % cur_cl) == 0
        assert (vals_map["SIZE_COPIER_STRIPE"] % cur_cl) == 0
        _check_offset_isolation(heap_extents, cache_line=cur_cl)
        for grp_name, grp_map in group_extents.items():
            _check_offset_isolation(grp_map, cache_line=cur_cl)
        assert apool_sc is not None
        refill_off = group_extents["ActivePool"]["stripeRefillMask"][0]
        assert (refill_off // cur_cl) > ((apool_sc[0] + apool_sc[1] - 1) // cur_cl), (
            f"HelixActiveRegionPool.stripeCount {apool_sc} shares {cur_cl}B line with stripeRefillMask@{refill_off}"
        )
        return vals_map, heap_extents, group_extents

    vals, hot_extents, group_extents = _run_abi_probe(None)
    cl = vals["CACHE_LINE"]
    granule_shift = vals["GRANULE_SHIFT"]
    span_shift = vals["SPAN_SHIFT"]
    # Also verify multi-CPU compile-time cache-line profiles (64B x86/ARM64/RISC-V,
    # 128B Apple Silicon/POWER64, 256B IBM Z s390x) stay strictly isolated.
    tested_cls = [cl]
    for alt_cl in (64, 128, 256):
        if alt_cl != cl:
            _run_abi_probe(alt_cl)
            tested_cls.append(alt_cl)

    profiles_str = "/".join(str(x) for x in sorted(tested_cls)) + "B"
    print(
        f"  [Gate B PASS] Host ABI verified (cacheLine={cl}B, multi-CPU profiles={profiles_str}, "
        f"sizeof(HelixRegion)=64B, sizeof(HelixMutatorThread)={vals['SIZE_MUTATOR']}B, "
        f"sizeof(HelixWorkerMetrics)={vals['SIZE_WORKER_METRICS']}B, "
        f"sizeof(HelixActiveRegionPool)={vals['SIZE_ACTIVE_POOL']}B, "
        f"{len(hot_extents)} HelixHeap extents + {len(group_extents)} struct groups strictly isolated; "
        f"fineBatch={fine_batch}, mergeBatches={merge_batches})."
    )
    return ParsedHelixGeometry(
        cache_line=cl,
        card_shift=card_shift,
        granule_shift=granule_shift,
        span_shift=span_shift,
        max_gc_threads=max_gc_threads,
        fine_batch=fine_batch,
        young_cards_per_worker=young_cards_per_worker,
        rset_cards_per_worker=rset_cards_per_worker,
        rset_max_cap=rset_max_cap,
        updref_cards_per_worker=updref_cards_per_worker,
        merge_cards_per_worker=merge_cards_per_worker,
        merge_max_cap=merge_max_cap,
        mark_mib_per_worker=mark_mib_per_worker,
        reclaim_mib_per_worker=reclaim_mib_per_worker,
        reclaim_max_cap=reclaim_max_cap,
        preclear_mib_per_worker=preclear_mib_per_worker,
        preclear_max_cap=preclear_max_cap,
    )


# =============================================================================
# Gate C: Analytical Roofline DRAM Bandwidth & Thread-Saturation Model
# =============================================================================
@dataclass(frozen=True)
class HardwareProfile:
    name: str
    cores: int
    peak_dram_bw_gbps: float
    per_core_stream_bw_gbps: float
    per_core_chase_bw_gbps: float  # effective DRAM BW under pointer-chasing MLP
    wake_latency_us: float


@dataclass(frozen=True)
class PhaseTrafficModel:
    name: str
    bytes_per_mb_heap: float
    is_latency_bound: bool


HARDWARE_PROFILES: List[HardwareProfile] = [
    HardwareProfile("Apple_M4_10C", 10, 120.0, 30.0, 8.5, 25.0),
    HardwareProfile("Cloud_16C_DDR4", 16, 68.0, 16.0, 4.5, 30.0),
    HardwareProfile("Server_64C_DDR5", 64, 280.0, 22.0, 5.5, 35.0),
]


def _build_phase_models(geom: ParsedHelixGeometry) -> List[PhaseTrafficModel]:
    """Derive exact per-MiB metadata traffic from parsed Helix header shifts."""
    mib = float(1 << 20)
    card_bytes_per_mib = mib / float(1 << geom.card_shift)            # 1B / card
    bitmap_bytes_per_mib = mib / float((1 << geom.granule_shift) * 8) # 1 bit / granule
    crdt_bytes_per_mib = card_bytes_per_mib * 4.0                     # 4B / card
    rset_bytes_per_mib = card_bytes_per_mib / 8.0                     # 1 bit / card
    span_state_per_mib = (mib / float(1 << geom.span_shift)) * 2.0    # 2B / span
    return [
        PhaseTrafficModel(
            "YoungEvac (25% surv)",
            bytes_per_mb_heap=card_bytes_per_mib + bitmap_bytes_per_mib + 0.25 * 2.0 * mib,
            is_latency_bound=True,
        ),
        PhaseTrafficModel(
            "OldMark (GreenTea 8K)",
            bytes_per_mb_heap=2.0 * bitmap_bytes_per_mib + span_state_per_mib + 0.40 * mib,
            is_latency_bound=True,
        ),
        PhaseTrafficModel(
            "OldBuildRSet (CRDT)",
            bytes_per_mb_heap=crdt_bytes_per_mib + 16.0 * rset_bytes_per_mib + 16_384.0,
            is_latency_bound=False,
        ),
        PhaseTrafficModel(
            "OldEvacGroup (50% live)",
            bytes_per_mb_heap=2.0 * bitmap_bytes_per_mib + 0.50 * 2.0 * mib,
            is_latency_bound=True,
        ),
        PhaseTrafficModel(
            "OldUpdateRefs (15% dirty)",
            bytes_per_mb_heap=rset_bytes_per_mib + 2.0 * card_bytes_per_mib + 0.15 * 0.5 * mib,
            is_latency_bound=True,
        ),
        PhaseTrafficModel(
            "OldMergeCards (SIMD)",
            bytes_per_mb_heap=3.0 * card_bytes_per_mib + 0.25 * card_bytes_per_mib,
            is_latency_bound=False,
        ),
        PhaseTrafficModel(
            "ReclaimRegions (zero)",
            bytes_per_mb_heap=3.0 * bitmap_bytes_per_mib
            + card_bytes_per_mib
            + crdt_bytes_per_mib
            + span_state_per_mib,
            is_latency_bound=False,
        ),
        PhaseTrafficModel(
            "OldPreclearMeta (zero)",
            bytes_per_mb_heap=2.0 * bitmap_bytes_per_mib
            + 4.0 * card_bytes_per_mib
            + crdt_bytes_per_mib
            + span_state_per_mib,
            is_latency_bound=False,
        ),
    ]


def run_gate_c_roofline(geom: ParsedHelixGeometry) -> None:
    print("\n=== [Roofline Gate C] Analytical DRAM Bandwidth & Saturation Core Model ===")
    phases = _build_phase_models(geom)
    header = (
        f"  {'Profile':<17} {'Phase':<25} | {'B/MiB':>8} {'Class':<10} "
        f"| {'P_sat':>5} {'1GB_ms':>7}"
    )
    print(header)
    print("  " + "-" * (len(header) - 2))

    # Cross-check parsed scaling formulas across all 3 hardware profiles
    assert geom.young_cards_per_worker == 4096, (
        f"Unexpected YOUNG_EVAC card floor={geom.young_cards_per_worker}"
    )
    assert geom.rset_cards_per_worker >= 16384, (
        f"OldBuildRSet BW-bound divisor={geom.rset_cards_per_worker} < 16384 "
        "wakes pthreads on tiny <8MB CRDT scans!"
    )
    assert geom.updref_cards_per_worker >= 4096, (
        f"OldUpdateRefs divisor={geom.updref_cards_per_worker} < 4096 "
        "wakes pthreads on tiny <2MB heaps!"
    )
    assert 16 <= geom.reclaim_mib_per_worker <= 64, (
        f"ReclaimRegions byte step={geom.reclaim_mib_per_worker}MiB outside [16..64]MiB!"
    )
    assert 32 <= geom.preclear_mib_per_worker <= 128, (
        f"OldPreclearMeta byte step={geom.preclear_mib_per_worker}MiB outside [32..128]MiB!"
    )

    for prof in HARDWARE_PROFILES:
        _check_merge_cards_wakeup_policy(
            cards_per_worker=geom.merge_cards_per_worker,
            max_threads_cap=geom.merge_max_cap,
            small_heap_bytes=12 << 20,
            card_shift=geom.card_shift,
            per_core_bw_gbps=prof.per_core_stream_bw_gbps,
            wake_latency_us=prof.wake_latency_us,
        )

        for ph in phases:
            per_core_bw = (
                prof.per_core_chase_bw_gbps
                if ph.is_latency_bound
                else prof.per_core_stream_bw_gbps
            )
            p_sat = min(
                prof.cores, max(1, int(math.ceil(prof.peak_dram_bw_gbps / per_core_bw)))
            )
            eff_bw = min(prof.peak_dram_bw_gbps, p_sat * per_core_bw)
            time_1gb_ms = (ph.bytes_per_mb_heap * 1024.0 / (eff_bw * 1e9)) * 1e3
            cls = "LATENCY" if ph.is_latency_bound else "BW-BOUND"
            print(
                f"  {prof.name:<17} {ph.name:<25} | {int(ph.bytes_per_mb_heap):>8} "
                f"{cls:<10} | {p_sat:>5} {time_1gb_ms:>7.2f}"
            )

            if ph.name.startswith("OldBuildRSet"):
                assert p_sat <= geom.rset_max_cap, (
                    f"OldBuildRSet cap={geom.rset_max_cap} under-provisions {prof.name} (P_sat={p_sat})!"
                )
                assert geom.rset_max_cap <= 16, (
                    f"OldBuildRSet cap={geom.rset_max_cap} > 16 oversubscribes DRAM bandwidth!"
                )
            elif ph.name.startswith("OldMergeCards"):
                assert p_sat <= geom.merge_max_cap, (
                    f"OldMergeCards cap={geom.merge_max_cap} under-provisions {prof.name} (P_sat={p_sat})!"
                )
                assert geom.merge_max_cap <= 16, (
                    f"OldMergeCards cap={geom.merge_max_cap} > 16 oversubscribes DRAM bandwidth!"
                )
            elif ph.name.startswith("OldMark"):
                # Verify 1-worker OldMark chunk (`mark_mib_per_worker` MiB) takes
                # substantially longer than OS condvar wakeup latency, AND that a
                # 1 GB heap reaches full P_sat!
                slice_us = (
                    (geom.mark_mib_per_worker * ph.bytes_per_mb_heap)
                    / (per_core_bw * 1e9)
                ) * 1e6
                assert slice_us >= 3.0 * prof.wake_latency_us, (
                    f"OldMark slice {geom.mark_mib_per_worker}MiB ({slice_us:.1f}us) "
                    f"too small vs wake={prof.wake_latency_us}us on {prof.name}!"
                )
                threads_1gb = min(
                    geom.max_gc_threads, max(1, 1024 // geom.mark_mib_per_worker)
                )
                assert threads_1gb >= p_sat, (
                    f"OldMark {geom.mark_mib_per_worker}MiB/thread (cap={geom.max_gc_threads}) "
                    f"yields {threads_1gb} < P_sat={p_sat} on 1GB {prof.name}!"
                )
            elif ph.name.startswith("YoungEvac"):
                # Verify 1-worker YoungEvac card floor (`young_cards_per_worker` cards)
                # exceeds wakeup latency under 25% survival while 1 GB saturates P_sat.
                floor_mib = (geom.young_cards_per_worker << geom.card_shift) / float(1 << 20)
                slice_us = (
                    (floor_mib * ph.bytes_per_mb_heap) / (per_core_bw * 1e9)
                ) * 1e6
                assert slice_us >= 2.0 * prof.wake_latency_us, (
                    f"YoungEvac floor {floor_mib:.1f}MiB ({slice_us:.1f}us) too small on {prof.name}!"
                )
            elif ph.name.startswith("ReclaimRegions"):
                # Pure DRAM write-BW phase: verify byte-weighted 1-worker slice
                # exceeds wakeup latency and saturates P_sat within cap <= 16.
                slice_us = (
                    (geom.reclaim_mib_per_worker * ph.bytes_per_mb_heap)
                    / (per_core_bw * 1e9)
                ) * 1e6
                assert slice_us >= 3.0 * prof.wake_latency_us, (
                    f"ReclaimRegions slice {geom.reclaim_mib_per_worker}MiB ({slice_us:.1f}us) "
                    f"too small vs wake={prof.wake_latency_us}us on {prof.name}!"
                )
                assert p_sat <= geom.reclaim_max_cap <= 16, (
                    f"ReclaimRegions cap={geom.reclaim_max_cap} invalid for {prof.name} (P_sat={p_sat})!"
                )
            elif ph.name.startswith("OldPreclearMeta"):
                slice_us = (
                    (geom.preclear_mib_per_worker * ph.bytes_per_mb_heap)
                    / (per_core_bw * 1e9)
                ) * 1e6
                assert slice_us >= 3.0 * prof.wake_latency_us, (
                    f"OldPreclearMeta slice {geom.preclear_mib_per_worker}MiB ({slice_us:.1f}us) "
                    f"too small vs wake={prof.wake_latency_us}us on {prof.name}!"
                )
                assert p_sat <= geom.preclear_max_cap <= 16, (
                    f"OldPreclearMeta cap={geom.preclear_max_cap} invalid for {prof.name} (P_sat={p_sat})!"
                )

    # Verify multi-socket NUMA DRAM-BW scaling helper exists in HelixWorkers.c
    workers_src = _read_text(os.path.join(HELIX_DIR, "HelixWorkers.c"))
    assert "helixScaleBwCapForNuma" in workers_src, (
        "Missing multi-socket DRAM-BW scaling helper `helixScaleBwCapForNuma` in HelixWorkers.c!"
    )

    print(
        f"  [Gate C PASS] All {len(HARDWARE_PROFILES)} hardware profiles x "
        f"{len(phases)} GC phases verified "
        f"(Mark={geom.mark_mib_per_worker}MiB/t, Young={geom.young_cards_per_worker}c/t, "
        f"RSet={geom.rset_cards_per_worker}c/t cap={geom.rset_max_cap}, "
        f"UpdRef={geom.updref_cards_per_worker}c/t, "
        f"MergeCards={geom.merge_cards_per_worker}c/t cap={geom.merge_max_cap}, "
        f"Reclaim={geom.reclaim_mib_per_worker}MiB/t cap={geom.reclaim_max_cap}, "
        f"Preclear={geom.preclear_mib_per_worker}MiB/t cap={geom.preclear_max_cap})."
    )


def main() -> int:
    run_gate_a_self_test()
    geom = run_gate_b_cache_line_audit()
    run_gate_c_roofline(geom)
    print("\nALL HELIX GC ROOFLINE & CACHE-LINE FALSE-SHARING GATES PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
