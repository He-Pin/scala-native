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
"""Helix GC Environment-Variable Drift, Compat-Shim Expiry & Benchmark Hygiene Gate.

Enforces three zero-drift engineering invariants at static-gate time:
  1. 1:1 registration between every runtime `"GC_HELIX_*"` string literal
     (including C11 adjacent string-literal concatenation) in
     `nativelib/src/main/resources/scala-native/gc/helix/*.{c,h}` and
     `REGISTERED_HELIX_ENV_VARS` in `bench/helix/lib/common.py`.
  2. Fail-closed expiry and concrete-deletion-trigger enforcement on any
     compatibility shim marker (`compat:` + `expires: YYYY-MM-DD (<trigger>)`),
     across C/H block & line comments, Python full-line & inline `#` comments,
     and Shell full-line & inline `#` comments.
  3. `--self-test` verification (live repo check using real UTC date + Gate A
     negative & Gate B positive unit fixtures) covering env drift, adjacent C
     literals, inline `#` comments, nested-paren & multi-marker compat lines,
     cgroup `floor(quota/period)` vs `cpuset` parallelism & positive-container
     `burst_unbounded` probing (both Python and Bash), ambient `GC_HELIX_*`
     scrubbing, pair-index-aligned `ABBA` thermal-drift cancellation under
     partial failures, quiet-host `exit 3` (`BENCH_EXIT_INCONCLUSIVE`), and
     anchored linker-warning zero-tolerance.
"""

from __future__ import annotations

import argparse
import datetime as dt
import io
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tokenize
from typing import Dict, FrozenSet, Iterable, List, Optional, Set, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent
BENCH_ROOT = REPO_ROOT / "bench" / "helix"
if str(BENCH_ROOT) not in sys.path:
    sys.path.insert(0, str(BENCH_ROOT))

from lib.common import (  # noqa: E402
    BENCH_EXIT_INCONCLUSIVE,
    REGISTERED_HELIX_ENV_VARS,
    _parse_ps_cpu_lines,
    _sample_instant_cpu_busy_ratio,
    build_abba_schedule,
    check_quiet_host,
    ensure_fd_limit,
    find_stale_helix_binaries,
    newest_helix_source_mtime,
    parse_helix_memory_summary,
    parse_helix_skew_warnings,
    parse_wrk_output,
    probe_host_cpu_budget,
    sanitize_helix_bench_env,
    summarize_abba_pairs,
)

_HELIX_ENV_LITERAL_RE = re.compile(r"^GC_HELIX_[A-Z0-9_]+$")
_COMPAT_HEAD_RE = re.compile(r"\bcompat\s*:\s*expires\s*:", re.IGNORECASE)
_ISO_DATE_PREFIX_RE = re.compile(r"^\s*(\d{4}-\d{2}-\d{2})(.*)$")
_PLACEHOLDER_TRIGGERS = frozenset(
    {"tbd", "todo", "fixme", "none", "later", "n/a", "na", "unknown", "soon"}
)


def _match_c_string_prefix_len(text: str, pos: int, n: int) -> int:
    """Return prefix length (`0`, `1`, or `2`) if `text[pos:]` starts a C11 string literal."""
    if pos >= n:
        return -1
    ch = text[pos]
    if ch == '"':
        return 0
    if ch in ("L", "u", "U") and pos + 1 < n:
        if text[pos + 1] == '"':
            if pos == 0 or not (text[pos - 1].isalnum() or text[pos - 1] == "_"):
                return 1
        elif ch == "u" and text[pos + 1] == "8" and pos + 2 < n and text[pos + 2] == '"':
            if pos == 0 or not (text[pos - 1].isalnum() or text[pos - 1] == "_"):
                return 2
    return -1


def extract_c_string_literals_and_comments(text: str) -> Tuple[List[str], List[Tuple[int, str]]]:
    """Tokenize C/H source to extract concatenated string literals and `(line_no, comment_text)`."""
    literals: List[str] = []
    comments: List[Tuple[int, str]] = []
    i = 0
    n = len(text)
    line = 1
    last_was_string_lit = False
    while i < n:
        ch = text[i]
        if ch == "\n":
            line += 1
            i += 1
        elif ch in (" ", "\t", "\r", "\f", "\v"):
            i += 1
        elif ch == "\\" and i + 1 < n and text[i + 1] == "\n":
            line += 1
            i += 2
        elif ch == "/" and i + 1 < n and text[i + 1] == "/":
            start_line = line
            j = i + 2
            while j < n and text[j] != "\n":
                j += 1
            comments.append((start_line, text[i + 2 : j]))
            i = j
        elif ch == "/" and i + 1 < n and text[i + 1] == "*":
            start_line = line
            j = i + 2
            buf: List[str] = []
            while j < n:
                if text[j] == "\n":
                    line += 1
                if text[j] == "*" and j + 1 < n and text[j + 1] == "/":
                    j += 2
                    break
                buf.append(text[j])
                j += 1
            comments.append((start_line, "".join(buf)))
            i = j
        elif ch == "'":
            last_was_string_lit = False
            j = i + 1
            while j < n:
                if text[j] == "\\":
                    if j + 1 < n and text[j + 1] == "\n":
                        line += 1
                    j += 2
                    continue
                if text[j] == "\n":
                    line += 1
                if text[j] == "'":
                    j += 1
                    break
                j += 1
            i = j
        else:
            plen = _match_c_string_prefix_len(text, i, n)
            if plen >= 0:
                j = i + plen + 1
                buf = []
                while j < n:
                    c = text[j]
                    if c == "\\":
                        if j + 1 < n:
                            if text[j + 1] == "\n":
                                line += 1
                            else:
                                buf.append(text[j + 1])
                            j += 2
                            continue
                        j += 1
                        break
                    if c == "\n":
                        line += 1
                        j += 1
                        break
                    if c == '"':
                        j += 1
                        break
                    buf.append(c)
                    j += 1
                piece = "".join(buf)
                if last_was_string_lit and literals:
                    literals[-1] = literals[-1] + piece
                else:
                    literals.append(piece)
                last_was_string_lit = True
                i = j
            else:
                last_was_string_lit = False
                i += 1
    return literals, comments


def extract_python_comments(text: str) -> List[Tuple[int, str]]:
    """Extract both full-line and inline `#` comments from Python source via `tokenize`."""
    out: List[Tuple[int, str]] = []
    try:
        for tok_type, tok_str, (srow, _), _, _ in tokenize.generate_tokens(
            io.StringIO(text).readline
        ):
            if tok_type == tokenize.COMMENT:
                out.append((srow, tok_str[1:] if tok_str.startswith("#") else tok_str))
    except (tokenize.TokenError, IndentationError):
        return extract_shell_comments(text)
    return out


def extract_shell_comments(text: str) -> List[Tuple[int, str]]:
    """Extract full-line and inline unquoted `#` comments from Shell scripts.

    In POSIX/Bash shell syntax, an unquoted `#` starts a comment only at the
    beginning of a word (line start or immediately preceded by whitespace/delimiter),
    so `${#arr[@]}`, `$#`, and `10#$x` are never misclassified as comments.
    """
    out: List[Tuple[int, str]] = []
    for line_no, raw_ln in enumerate(text.splitlines(), start=1):
        in_single = False
        in_double = False
        i = 0
        n = len(raw_ln)
        while i < n:
            ch = raw_ln[i]
            if in_single:
                if ch == "'":
                    in_single = False
                i += 1
                continue
            if in_double:
                if ch == "\\" and i + 1 < n:
                    i += 2
                    continue
                if ch == '"':
                    in_double = False
                i += 1
                continue
            if ch == "\\" and i + 1 < n:
                i += 2
                continue
            if ch == "'":
                in_single = True
                i += 1
                continue
            if ch == '"':
                in_double = True
                i += 1
                continue
            if ch == "#" and (i == 0 or raw_ln[i - 1] in (" ", "\t", ";", "&", "|", "(")):
                out.append((line_no, raw_ln[i + 1 :]))
                break
            i += 1
    return out


def scan_c_helix_env_vars(c_files: Iterable[Path]) -> Dict[str, Set[str]]:
    found: Dict[str, Set[str]] = {}
    for p in sorted(c_files):
        lits, _ = extract_c_string_literals_and_comments(
            p.read_text(encoding="utf-8", errors="replace")
        )
        for lit in lits:
            if _HELIX_ENV_LITERAL_RE.match(lit):
                found.setdefault(lit, set()).add(p.name)
    return found


def check_env_registry_parity(
    c_files: Iterable[Path],
    registered: FrozenSet[str] = REGISTERED_HELIX_ENV_VARS,
) -> List[str]:
    errors: List[str] = []
    found_map = scan_c_helix_env_vars(c_files)
    found_set = frozenset(found_map.keys())
    unregistered = sorted(found_set - registered)
    stale = sorted(registered - found_set)
    for var in unregistered:
        srcs = ", ".join(sorted(found_map[var]))
        errors.append(
            f"unregistered runtime env var {var!r} in C sources ({srcs}); "
            "register it in bench/helix/lib/common.py REGISTERED_HELIX_ENV_VARS"
        )
    for var in stale:
        errors.append(
            f"stale env var {var!r} in REGISTERED_HELIX_ENV_VARS not referenced "
            "by any gc/helix/*.{c,h} string literal"
        )
    return errors


def _parse_compat_tail(segment: str) -> Optional[Tuple[str, str]]:
    """Parse `YYYY-MM-DD (<balanced trigger>)` or `YYYY-MM-DD: <trigger>` from `segment`."""
    dm = _ISO_DATE_PREFIX_RE.match(segment)
    if not dm:
        return None
    date_s = dm.group(1)
    rest = dm.group(2).lstrip()
    if not rest:
        return None
    if rest[0] == "(":
        depth = 0
        buf: List[str] = []
        closed = False
        for ch in rest:
            if ch == "(":
                depth += 1
                if depth > 1:
                    buf.append(ch)
            elif ch == ")":
                depth -= 1
                if depth == 0:
                    closed = True
                    break
                buf.append(ch)
            else:
                if depth >= 1:
                    buf.append(ch)
        if not closed:
            return None
        return date_s, "".join(buf).strip()
    if rest[0] == ":":
        body = rest[1:].strip()
        if body.endswith("*/"):
            body = body[:-2].strip()
        body = body.rstrip(";").strip()
        if not body:
            return None
        return date_s, body
    return None


def check_compat_markers_in_comments(
    file_label: str,
    comments: Iterable[Tuple[int, str]],
    today: dt.date,
) -> Tuple[int, List[str]]:
    checked = 0
    errors: List[str] = []
    for base_line_no, comment_body in comments:
        for offset, raw_ln in enumerate(comment_body.splitlines()):
            line_no = base_line_no + offset
            matches = list(_COMPAT_HEAD_RE.finditer(raw_ln))
            if not matches:
                continue
            for idx, m in enumerate(matches):
                checked += 1
                seg_end = matches[idx + 1].start() if idx + 1 < len(matches) else len(raw_ln)
                segment = raw_ln[m.end() : seg_end]
                parsed = _parse_compat_tail(segment)
                if parsed is None:
                    errors.append(
                        f"{file_label}:{line_no}: malformed compat expiry marker "
                        "(expected `compat: expires: YYYY-MM-DD (<concrete removal condition>)`)"
                    )
                    continue
                date_s, trigger = parsed
                try:
                    exp_date = dt.date.fromisoformat(date_s)
                except ValueError:
                    errors.append(
                        f"{file_label}:{line_no}: invalid ISO date {date_s!r} in compat marker"
                    )
                    continue
                if len(trigger) < 8 or trigger.lower() in _PLACEHOLDER_TRIGGERS:
                    errors.append(
                        f"{file_label}:{line_no}: compat marker must specify a concrete "
                        f"deletion condition (>= 8 chars, non-placeholder), got {trigger!r}"
                    )
                    continue
                if exp_date < today:
                    errors.append(
                        f"{file_label}:{line_no}: expired compatibility shim "
                        f"(expires {date_s} < today {today.isoformat()}; condition: {trigger})"
                    )
    return checked, errors


_POLICY_CENTRALIZED_FILES = frozenset(
    {
        "HelixPolicy.c",
        "HelixPolicy.h",
        "HelixPlatformPolicy.c",
        "HelixPlatformPolicy.h",
    }
)

_HARDCODED_CORE_THRESHOLD_RULES: Tuple[Tuple[str, re.Pattern[str], str], ...] = (
    (
        "resolvedNprocs-threshold",
        re.compile(
            r"\bresolvedNprocs\s*(?:<=|>=|<|>|==|!=)\s*[2-9]\d*\b"
            r"|\b[2-9]\d*\s*(?:<=|>=|<|>|==|!=)\s*resolvedNprocs\b"
            r"|\bresolvedNprocs\s*(?:<=|==)\s*1\b"
            r"|\b1\s*(?:>=|==)\s*resolvedNprocs\b"
        ),
        "hardcoded `resolvedNprocs` core cutoff; route through `HelixMemoryControl_EffectiveCpuMilli` + `HelixPolicy.h` continuous millicore laws",
    ),
    (
        "nprocs-threshold",
        re.compile(
            r"\b(?:nprocs|rawProcs|affinityProcs)\s*(?:<=|>=|<|>|==|!=)\s*[2-9]\d*\b"
            r"|\b[2-9]\d*\s*(?:<=|>=|<|>|==|!=)\s*(?:nprocs|rawProcs|affinityProcs)\b"
            r"|\bgetProcessorCount\s*\(\s*\)\s*(?:<=|>=|<|>|==|!=)\s*[1-9]\d*\b"
        ),
        "hardcoded core-count threshold; route through `HelixMemoryControl_EffectiveCpuMilli` + `HelixPolicy.h` continuous millicore laws",
    ),
    (
        "chasing-threads-threshold",
        re.compile(
            r"\bchasingGcThreads\s*(?:<=|>=|<|>|==|!=)\s*[2-9]\d*\b"
            r"|\b[2-9]\d*\s*(?:<=|>=|<|>|==|!=)\s*chasingGcThreads\b"
        ),
        "hardcoded `chasingGcThreads` core cutoff; use `HelixMemoryControl_EffectiveCpuMilli`",
    ),
    (
        "legacy-low-core-flag",
        re.compile(
            r"\b(?:helixStwIsLowCore|lowCoreStw|isLowCore|assistEffectiveCores)\b"
        ),
        "legacy discrete low-core / integer-core flag; use continuous `effectiveCpuMilli`",
    ),
    (
        "legacy-discrete-policy-call",
        re.compile(
            r"\b(?:HelixPolicy_ComputeTtspWaitTimeoutNs"
            r"|HelixPolicy_MaxConcurrentCopyAssist"
            r"|HelixPlatform_WorkerSpinParkNs"
            r"|HelixPlatform_StwJoinSpinNs)\s*\("
        ),
        "legacy non-millicore policy wrapper called in production code; call the `*ForCpuMilli` continuous API instead",
    ),
)


def strip_c_comments_and_strings(text: str) -> str:
    """Strip C comments and string/char literals while preserving line numbers."""
    out: List[str] = []
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            i += 2
            while i < n and text[i] != "\n":
                i += 1
            out.append(" ")
        elif ch == "/" and i + 1 < n and text[i + 1] == "*":
            i += 2
            while i < n:
                if text[i] == "\n":
                    out.append("\n")
                if text[i] == "*" and i + 1 < n and text[i + 1] == "/":
                    i += 2
                    break
                i += 1
            out.append(" ")
        elif ch in ('"', "'"):
            quote = ch
            i += 1
            out.append(" ")
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    if text[i + 1] == "\n":
                        out.append("\n")
                    i += 2
                    continue
                if text[i] == "\n":
                    out.append("\n")
                if text[i] == quote:
                    i += 1
                    break
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def check_no_hardcoded_core_thresholds(
    c_files: Iterable[Path],
    root: Optional[Path] = None,
) -> List[str]:
    """Fail closed if any runtime Helix C/H file introduces hardcoded core-count cutoffs."""
    errors: List[str] = []
    for p in c_files:
        if p.name in _POLICY_CENTRALIZED_FILES:
            continue
        stripped = strip_c_comments_and_strings(
            p.read_text(encoding="utf-8", errors="replace")
        )
        label = str(p.relative_to(root)) if root is not None else p.name
        for line_no, raw_ln in enumerate(stripped.splitlines(), start=1):
            for rule_name, pat, msg in _HARDCODED_CORE_THRESHOLD_RULES:
                m = pat.search(raw_ln)
                if m:
                    errors.append(
                        f"{label}:{line_no}: [{rule_name}] {msg} (matched {m.group(0)!r})"
                    )
    return errors


def check_repo_hygiene(root: Path, today: dt.date) -> Tuple[int, int, List[str]]:
    helix_dir = root / "nativelib" / "src" / "main" / "resources" / "scala-native" / "gc" / "helix"
    c_files = sorted(list(helix_dir.glob("*.c")) + list(helix_dir.glob("*.h")))
    if not c_files:
        return 0, 0, [f"no Helix C/H files found under {helix_dir}"]

    errors = check_env_registry_parity(c_files, REGISTERED_HELIX_ENV_VARS)
    errors.extend(check_no_hardcoded_core_thresholds(c_files, root=root))
    compat_count = 0
    this_script = Path(__file__).resolve()

    for p in c_files:
        _, comments = extract_c_string_literals_and_comments(
            p.read_text(encoding="utf-8", errors="replace")
        )
        cnt, errs = check_compat_markers_in_comments(
            str(p.relative_to(root)), comments, today
        )
        compat_count += cnt
        errors.extend(errs)

    for sub in (root / "scripts", root / "bench" / "helix"):
        if not sub.is_dir():
            continue
        for p in sorted(sub.rglob("*")):
            if not p.is_file() or p.resolve() == this_script:
                continue
            if p.suffix == ".py":
                comments = extract_python_comments(
                    p.read_text(encoding="utf-8", errors="replace")
                )
            elif p.suffix == ".sh":
                comments = extract_shell_comments(
                    p.read_text(encoding="utf-8", errors="replace")
                )
            else:
                continue
            cnt, errs = check_compat_markers_in_comments(
                str(p.relative_to(root)), comments, today
            )
            compat_count += cnt
            errors.extend(errs)

    return len(REGISTERED_HELIX_ENV_VARS), compat_count, errors


def run_self_tests(root: Path, today_override: Optional[dt.date] = None) -> int:
    tmp_base = root / "target" / "Debug"
    tmp_base.mkdir(parents=True, exist_ok=True)
    live_today = (
        today_override
        if today_override is not None
        else dt.datetime.now(dt.timezone.utc).date()
    )
    fixture_today = dt.date(2026, 12, 27)

    # 1. Live repository Gate B check using real UTC date (never frozen).
    env_cnt, compat_cnt, live_errs = check_repo_hygiene(root, live_today)
    assert not live_errs, f"live repo hygiene failed: {live_errs}"
    assert env_cnt == 52, f"expected 52 registered GC_HELIX_* vars, got {env_cnt}"
    print(
        f"  [PASS] Helix hygiene gate verified 1:1 registry for {env_cnt} GC_HELIX_* "
        f"env vars, zero hardcoded core-count thresholds in runtime C/H, and "
        f"{compat_cnt} active compat expiry markers (today={live_today.isoformat()})."
    )

    with tempfile.TemporaryDirectory(dir=str(tmp_base), prefix="helix_hygiene_selftest.") as td:
        tdir = Path(td)

        # 1b. Gate A0 / B0: Hardcoded core-count threshold & legacy discrete API ban.
        bad_core_c = tdir / "FakeRuntime.c"
        bad_core_c.write_text(
            "/* comment mentioning resolvedNprocs <= 2 must be ignored */\n"
            'const char *msg = "chasingGcThreads <= 2 in string ignored";\n'
            "int f(int resolvedNprocs, int chasingGcThreads, int nprocs) {\n"
            "  if (resolvedNprocs <= 2) return 1;\n"
            "  if (chasingGcThreads <= 2) return 2;\n"
            "  if (nprocs <= 4) return 3;\n"
            "  bool lowCoreStw = false;\n"
            "  uint64_t t = HelixPolicy_ComputeTtspWaitTimeoutNs(0, false);\n"
            "  uint64_t s = HelixPlatform_StwJoinSpinNs(NULL, false, false);\n"
            "  return (int)(t + s + (uint64_t)lowCoreStw);\n"
            "}\n",
            encoding="utf-8",
        )
        errs_core = check_no_hardcoded_core_thresholds([bad_core_c])
        assert len(errs_core) == 7, f"expected 7 hardcoded-core violations, got {errs_core}"
        assert any("resolvedNprocs-threshold" in e for e in errs_core), errs_core
        assert any("chasing-threads-threshold" in e for e in errs_core), errs_core
        assert any("nprocs-threshold" in e for e in errs_core), errs_core
        assert any("legacy-low-core-flag" in e for e in errs_core), errs_core
        assert sum("legacy-discrete-policy-call" in e for e in errs_core) == 2, errs_core

        good_core_c = tdir / "GoodRuntime.c"
        good_core_c.write_text(
            "uint64_t g(uint32_t effCpuMilli) {\n"
            "  return HelixPolicy_ComputeTtspWaitTimeoutNsForCpuMilli(0, effCpuMilli) +\n"
            "         HelixPlatform_StwJoinSpinNsForCpuMilli(NULL, false, false, effCpuMilli);\n"
            "}\n",
            encoding="utf-8",
        )
        errs_good_core = check_no_hardcoded_core_thresholds([good_core_c])
        assert not errs_good_core, errs_good_core

        # 2. Gate A1: Unregistered C env var (including C11 adjacent literal concatenation) & stale registry MUST fail.
        fake_c = tdir / "FakeHelix.c"
        fake_c.write_text(
            '/* "GC_HELIX_COMMENT_ONLY" must be ignored */\n'
            'const char *x = "GC_HELIX_VERIFY";\n'
            'const char *y = "GC_HELIX_UNREGISTERED_KNOB";\n'
            'const char *z = "GC_HELIX_" /* mid comment */ "CONCAT_KNOB";\n',
            encoding="utf-8",
        )
        errs_unreg = check_env_registry_parity([fake_c], frozenset({"GC_HELIX_VERIFY"}))
        assert len(errs_unreg) == 2, errs_unreg
        assert any("GC_HELIX_UNREGISTERED_KNOB" in e for e in errs_unreg), errs_unreg
        assert any("GC_HELIX_CONCAT_KNOB" in e for e in errs_unreg), errs_unreg

        errs_stale = check_env_registry_parity(
            [fake_c],
            frozenset(
                {
                    "GC_HELIX_VERIFY",
                    "GC_HELIX_UNREGISTERED_KNOB",
                    "GC_HELIX_CONCAT_KNOB",
                    "GC_HELIX_REMOVED_STALE",
                }
            ),
        )
        assert len(errs_stale) == 1 and "GC_HELIX_REMOVED_STALE" in errs_stale[0], errs_stale

        # 3. Gate A2 / B2: Compat expiry, nested parens, multi-marker lines, and inline `#` comments.
        tag = "compat" + ": " + "expires:"
        cnt_ok, errs_ok = check_compat_markers_in_comments(
            "valid.c",
            [(10, f" {tag} 2027-06-01 (remove after foo(bar) v2 consumer sunset) */")],
            fixture_today,
        )
        assert cnt_ok == 1 and not errs_ok, (cnt_ok, errs_ok)

        cnt_multi, errs_multi = check_compat_markers_in_comments(
            "multi.c",
            [
                (
                    12,
                    f" {tag} 2026-01-15 (remove legacy flag A); {tag} 2028-01-15 (remove legacy flag B)",
                )
            ],
            fixture_today,
        )
        assert cnt_multi == 2 and len(errs_multi) == 1 and "2026-01-15" in errs_multi[0], (
            cnt_multi,
            errs_multi,
        )

        py_inline = extract_python_comments(
            f'x = "# not a comment"\ny = 42  # {tag} 2026-02-01 (remove inline py shim)\n'
        )
        _, errs_py_inline = check_compat_markers_in_comments("inline.py", py_inline, fixture_today)
        assert len(errs_py_inline) == 1 and "inline.py:2:" in errs_py_inline[0], errs_py_inline

        sh_inline = extract_shell_comments(
            f'arr=(a b); n=${{#arr[@]}}; val=$((10#15)) # {tag} 2026-03-01 (remove inline sh shim)\n'
        )
        _, errs_sh_inline = check_compat_markers_in_comments("inline.sh", sh_inline, fixture_today)
        assert len(errs_sh_inline) == 1 and "inline.sh:1:" in errs_sh_inline[0], errs_sh_inline

        _, errs_tbd = check_compat_markers_in_comments(
            "placeholder.c",
            [(14, f" {tag} 2028-01-01 (TBD)")],
            fixture_today,
        )
        assert len(errs_tbd) == 1 and "concrete deletion condition" in errs_tbd[0], errs_tbd

        _, errs_notrig = check_compat_markers_in_comments(
            "notrigger.c",
            [(16, f" {tag} 2028-01-01")],
            fixture_today,
        )
        assert len(errs_notrig) == 1 and "malformed compat expiry marker" in errs_notrig[0], errs_notrig

        # 4. Dual-metric host/cgroup CPU budget (`floor(quota/period)` vs `cpuset` + positive-container `burst_unbounded`).
        cg_root = tdir / "cgroup_v2"
        leaf = cg_root / "kubepods" / "pod1"
        leaf.mkdir(parents=True)
        systemd_leaf = cg_root / "user.slice" / "user-1000.slice" / "session-2.scope"
        systemd_leaf.mkdir(parents=True)
        (systemd_leaf / "cpu.max").write_text("max 100000\n", encoding="utf-8")

        proc_cg = tdir / "proc_cgroup"
        proc_cg.write_text("0::/kubepods/pod1\n", encoding="utf-8")
        proc_cg_systemd = tdir / "proc_cgroup_systemd"
        proc_cg_systemd.write_text(
            "0::/user.slice/user-1000.slice/session-2.scope\n"
            "1:name=systemd:/system.slice/docker.service\n",
            encoding="utf-8",
        )
        proc_st = tdir / "proc_status"
        proc_st.write_text("Name:\ttest\nCpus_allowed_list:\t0-3,8,10-11\n", encoding="utf-8")

        # 1.5 cores (`150000 100000`) -> floor == 1 (never ceil == 2!), quota_ratio == 1.5.
        (leaf / "cpu.max").write_text("150000 100000\n", encoding="utf-8")
        b_frac = probe_host_cpu_budget(
            proc_cgroup_path=proc_cg,
            cgroup_root=cg_root,
            proc_status_path=proc_st,
            logical_cpus_override=16,
            container_marker_paths=(),
        )
        assert b_frac["logical_cpus"] == 16, b_frac
        assert b_frac["parallelism"] == 7, b_frac
        assert b_frac["quota_cpus"] == 1, b_frac
        assert b_frac["quota_ratio"] == 1.5, b_frac
        assert b_frac["effective_cpus"] == 1, b_frac
        assert b_frac["in_container"] is True, b_frac
        assert b_frac["burst_unbounded"] is False, b_frac

        # Unbounded container (`max 100000` under `/kubepods/pod1`) -> burst_unbounded is True.
        (leaf / "cpu.max").write_text("max 100000\n", encoding="utf-8")
        b_burst = probe_host_cpu_budget(
            proc_cgroup_path=proc_cg,
            cgroup_root=cg_root,
            proc_status_path=proc_st,
            logical_cpus_override=16,
            container_marker_paths=(),
        )
        assert b_burst["parallelism"] == 7, b_burst
        assert b_burst["quota_cpus"] is None, b_burst
        assert b_burst["effective_cpus"] == 7, b_burst
        assert b_burst["in_container"] is True, b_burst
        assert b_burst["burst_unbounded"] is True, b_burst

        # Bare-metal Linux systemd slice (`0::/user.slice/...`, no container files) -> NOT a container!
        b_systemd = probe_host_cpu_budget(
            proc_cgroup_path=proc_cg_systemd,
            cgroup_root=cg_root,
            proc_status_path=proc_st,
            logical_cpus_override=16,
            container_marker_paths=(),
        )
        assert b_systemd["in_container"] is False, b_systemd
        assert b_systemd["burst_unbounded"] is False, b_systemd

        # Bash `helix-host-resources.sh` parity + anchored linker-warning zero-tolerance gate.
        (leaf / "cpu.max").write_text("150000 100000\n", encoding="utf-8")
        warn_ld_log = tdir / "ld_warn.log"
        warn_ld_log.write_text("ld.lld: warning: symbol alignment mismatch\n", encoding="utf-8")
        warn_msvc_log = tdir / "msvc_warn.log"
        warn_msvc_log.write_text(
            "LINK : warning LNK4098: defaultlib 'MSVCRT' conflicts with use of other libs\n",
            encoding="utf-8",
        )
        warn_winexe_log = tdir / "winexe_warn.log"
        warn_winexe_log.write_text(
            "C:\\LLVM\\bin\\lld-link.exe: warning: ignoring unknown argument\n",
            encoding="utf-8",
        )
        compiler_only_log = tdir / "cc_nonlinker_warn.log"
        compiler_only_log.write_text(
            "clang: warning: argument unused during compilation: '-Wl,--gc-sections'\n"
            "foo.c:12:5: warning: unused variable 'symbol' [-Wunused-variable]\n",
            encoding="utf-8",
        )
        clean_log = tdir / "ld_clean.log"
        clean_log.write_text("", encoding="utf-8")
        sh_cmd = f"""
set -euo pipefail
source "{root / 'scripts' / 'helix-host-resources.sh'}"
export HELIX_HOST_LOGICAL_CPUS_OVERRIDE=16
export HELIX_CONTAINER_MARKERS_OVERRIDE=none
export HELIX_PROC_CGROUP_FILE="{proc_cg}"
export HELIX_CG_ROOT="{cg_root}"
export HELIX_PROC_STATUS_FILE="{proc_st}"
[[ "$(helix_detect_cpuset_parallelism)" == "7" ]]
[[ "$(helix_detect_cpu_quota_floor)" == "1" ]]
[[ "$(helix_detect_effective_cpus)" == "1" ]]
[[ "$(helix_detect_burst_unbounded)" == "0" ]]
echo "max 100000" > "{leaf / 'cpu.max'}"
[[ "$(helix_detect_cpu_quota_floor)" == "0" ]]
[[ "$(helix_detect_effective_cpus)" == "7" ]]
[[ "$(helix_detect_burst_unbounded)" == "1" ]]
export HELIX_PROC_CGROUP_FILE="{proc_cg_systemd}"
[[ "$(helix_detect_burst_unbounded)" == "0" ]]
helix_check_linker_warnings "{clean_log}" "selftest_clean"
helix_check_linker_warnings "{compiler_only_log}" "selftest_cc_only"
if helix_check_linker_warnings "{warn_ld_log}" "selftest_ld_warn" 2>/dev/null; then
  exit 1
fi
if helix_check_linker_warnings "{warn_msvc_log}" "selftest_msvc_warn" 2>/dev/null; then
  exit 1
fi
if helix_check_linker_warnings "{warn_winexe_log}" "selftest_winexe_warn" 2>/dev/null; then
  exit 1
fi
"""
        subprocess.run(["/bin/bash", "-c", sh_cmd], check=True)

        # 5. Ambient `GC_HELIX_*` scrubbing + ABBA linear/exponential drift & partial-failure pair alignment.
        clean_env, scrubbed = sanitize_helix_bench_env(
            {
                "PATH": "/usr/bin",
                "GC_HELIX_NOCACHE": "1",
                "GC_HELIX_STRESS": "aggressive",
                "GC_HELIX_VERIFY": "1",
            },
            allow_keys=("GC_HELIX_VERIFY",),
        )
        assert scrubbed == ["GC_HELIX_NOCACHE", "GC_HELIX_STRESS"], scrubbed
        assert clean_env.get("GC_HELIX_VERIFY") == "1" and "GC_HELIX_NOCACHE" not in clean_env

        sched = build_abba_schedule("A", "B", 4)
        assert [lbl for _, lbl in sched] == ["A", "B", "B", "A", "A", "B", "B", "A"], sched
        abba_a: List[Optional[float]] = [None] * 4
        abba_b: List[Optional[float]] = [None] * 4
        for slot_idx, (pair_idx, lbl) in enumerate(sched):
            cost = 100.0 + 4.0 * float(slot_idx)
            if lbl == "A":
                abba_a[pair_idx] = cost
            else:
                abba_b[pair_idx] = cost
        abba_sum = summarize_abba_pairs(abba_a, abba_b)
        assert abs(abba_sum["tetrad_geomean_a_over_b"] - 1.0) < 1e-9, abba_sum
        assert abs(abba_sum["geomean_a_over_b"] - 1.0) < 2e-3, abba_sum

        exp_a: List[Optional[float]] = [None] * 4
        exp_b: List[Optional[float]] = [None] * 4
        for slot_idx, (pair_idx, lbl) in enumerate(sched):
            mcost = 100.0 * (1.04 ** float(slot_idx))
            if lbl == "A":
                exp_a[pair_idx] = mcost
            else:
                exp_b[pair_idx] = mcost
        exp_sum = summarize_abba_pairs(exp_a, exp_b)
        assert abs(exp_sum["geomean_a_over_b"] - 1.0) < 1e-9, exp_sum

        # Mid-pair failure in pair 0 (`B_0 = None`) must drop pair 0 cleanly and
        # compare pair 1 (`13.0 / 12.0`), NEVER cross-pairing `A_0 / B_1` (`10.0 / 12.0`).
        partial_sum = summarize_abba_pairs([10.0, 13.0], [None, 12.0])
        assert partial_sum["pairs"] == 1, partial_sum
        assert partial_sum["pair_ratios"] == [round(13.0 / 12.0, 6)], partial_sum
        assert partial_sum["tetrad_ratios"] == [], partial_sum

        assert "GC_HELIX_SCHED_SEED" in REGISTERED_HELIX_ENV_VARS
        clean_sched, scrubbed_sched = sanitize_helix_bench_env({"GC_HELIX_SCHED_SEED": "0x1234", "PATH": "/usr/bin"})
        assert "GC_HELIX_SCHED_SEED" not in clean_sched and scrubbed_sched == ["GC_HELIX_SCHED_SEED"]

        # 6. Quiet-host `exit 3` (`BENCH_EXIT_INCONCLUSIVE`) check across all standalone runners,
        # plus decaying-loadavg instant-CPU override, top-CPU culprit parsing, FD limit helper,
        # skew/footprint parsers, and wrk output parsing.
        ok_q, _, _ = check_quiet_host(max_load_ratio=0.35, cpu_budget=b_burst, loadavg_1m_override=1.0)
        assert ok_q is True
        bad_q, _, _ = check_quiet_host(max_load_ratio=0.35, cpu_budget=b_burst, loadavg_1m_override=5.0)
        assert bad_q is False
        ok_decay, ok_decay_msg, ok_decay_det = check_quiet_host(
            max_load_ratio=0.35,
            cpu_budget=b_burst,
            loadavg_1m_override=8.0,
            instant_cpu_override=0.12,
        )
        assert ok_decay is True and "decaying" in ok_decay_msg, (ok_decay, ok_decay_msg)
        assert ok_decay_det["instant_cpu_ratio"] == 0.12, ok_decay_det
        bad_busy, bad_busy_msg, bad_busy_det = check_quiet_host(
            max_load_ratio=0.35,
            cpu_budget=b_burst,
            loadavg_1m_override=8.0,
            instant_cpu_override=0.65,
        )
        assert bad_busy is False and "instant_cpu=0.65" in bad_busy_msg, (bad_busy, bad_busy_msg)
        assert bad_busy_det["instant_cpu_ratio"] == 0.65, bad_busy_det
        if sys.platform != "win32":
            live_cpu = _sample_instant_cpu_busy_ratio(0.1)
            assert live_cpu is not None and 0.0 <= live_cpu <= 1.0, live_cpu

        ps_sample = (
            " 1234  98.4 /opt/homebrew/bin/z3\n"
            " 2345  15.2 [kworker/u16:2]\n"
            " 5678  42.1 java\n"
            " 9999   1.2 idle_daemon\n"
            " 7777  55.0 /bin/ps\n"
        )
        top_cpu = _parse_ps_cpu_lines(ps_sample, self_pid=5678, min_cpu_pct=5.0, limit=3)
        assert top_cpu == [
            {"pid": 1234, "cpu_pct": 98.4, "comm": "z3"},
            {"pid": 2345, "cpu_pct": 15.2, "comm": "[kworker/u16:2]"},
        ], top_cpu

        old_fd, new_fd, _ = ensure_fd_limit(4096)
        assert new_fd >= old_fd, (old_fd, new_fd)

        src_mt, src_rel = newest_helix_source_mtime(root)
        assert src_mt > 0.0 and src_rel, (src_mt, src_rel)
        stale_bin = tdir / "stale_bin"
        fresh_bin = tdir / "fresh_bin"
        stale_bin.write_bytes(b"x")
        fresh_bin.write_bytes(b"x")
        os.utime(stale_bin, (src_mt - 120.0, src_mt - 120.0))
        os.utime(fresh_bin, (src_mt + 10.0, src_mt + 10.0))
        _, stale_found = find_stale_helix_binaries(
            root, [("stale", stale_bin), ("fresh", fresh_bin), ("dir", tdir)]
        )
        assert len(stale_found) == 1 and stale_found[0].startswith("stale "), stale_found

        sk = parse_helix_skew_warnings(
            "Helix GC: Young card-scan work skew detected (IF=3.75, workers=8, maxWorkerCards=18939, totalCards=44300) "
            "Helix GC: OldMark parallel skew detected (workIF=2.60, bytesIF=1.40, workers=4)\n"
        )
        assert sk["total"] == 2 and sk["card_scan_count"] == 1 and sk["parallel_count"] == 1, sk
        assert sk["max_if"] == 3.75 and sk["max_worker_cards"] == 18939, sk
        assert parse_helix_skew_warnings("clean log line")["total"] == 0

        mem = parse_helix_memory_summary(
            "[Helix Memory Footprint]\n"
            "  Heap       : reserved=1073741824 B (1024.0 MiB) committed=536870912 B (512.0 MiB) used=268435456 B (256.0 MiB)\n"
            "  Heap Free  : dirty=16777216 B (16.0 MiB) muzzy=8388608 B (8.0 MiB) clean=243269632 B (232.0 MiB)\n"
            "  Metadata   : total=16777216 B (16.0 MiB) regions=65536 B (64.0 KiB) cards=2097152 B (2.0 MiB) bitmaps=1048576 B (1.0 MiB) rsets=0 B other=13565952 B (12.9 MiB)\n"
            "  GC Buffers : runtime=480160 B (468.9 KiB) (peak=524288 B (512.0 KiB)) diagnostics=1024 B (1.0 KiB) (peak=2048 B (2.0 KiB))\n"
            "  Zones/Libc : claimed=4096 B (4.0 KiB) zones=2 reserved=65536 B (64.0 KiB) libcUsed=8388608 B (8.0 MiB) libcCommitted=16777216 B (16.0 MiB)\n"
            "  Process OS : rss=314572800 B (300.0 MiB) peakRss=419430400 B (400.0 MiB) threadStacks=4194304 B (4.0 MiB) otherNative=0 B\n"
        )
        assert mem is not None and mem["heap_free_clean_bytes"] == 243269632, mem
        assert mem["runtime_buffers_bytes"] == 480160 and mem["runtime_buffers_peak_bytes"] == 524288, mem
        assert mem["diagnostics_buffers_bytes"] == 1024 and mem["diagnostics_buffers_peak_bytes"] == 2048, mem
        assert mem["zone_count"] == 2 and mem["other_native_bytes"] == 0, mem

        wrk_clean = parse_wrk_output(
            "Running 60s test @ http://127.0.0.1:8080/service\n"
            "  4 threads and 128 connections\n"
            "  Thread Stats   Avg      Stdev     Max   +/- Stdev\n"
            "    Latency     2.15ms    1.10ms  18.50ms   89.20%\n"
            "    Req/Sec     9.10k   400.00    10.20k    75.00%\n"
            "  Latency Distribution\n"
            "     50%    1.80ms\n"
            "     75%    2.40ms\n"
            "     90%    3.10ms\n"
            "     99%    4.92ms\n"
            "  2132292 requests in 60.00s, 420.10MB read\n"
            "Requests/sec:  35538.20\n"
        )
        assert wrk_clean["parsed"] is True and wrk_clean["rps"] == 35538 and wrk_clean["requests"] == 2132292, wrk_clean
        assert wrk_clean["p99_ms"] == 4.92 and wrk_clean["avg_ms"] == 2.15 and wrk_clean["max_ms"] == 18.5, wrk_clean
        assert wrk_clean["errors"] == 0, wrk_clean

        wrk_err = parse_wrk_output(
            "  Latency Distribution\n"
            "     99%  850.00us\n"
            "  1000 requests in 10.00s, 1.00MB read\n"
            "  Socket errors: connect 1, read 2, write 0, timeout 3\n"
            "  Non-2xx or 3xx responses: 4\n"
            "Requests/sec:    1.25k\n"
        )
        assert wrk_err["parsed"] is True and wrk_err["rps"] == 1250 and wrk_err["p99_ms"] == 0.85 and wrk_err["errors"] == 10, wrk_err
        assert parse_wrk_output("empty garbage")["parsed"] is False

        # Verify http4s ABBA aggregation & fail-closed status checks (zero RPS, skew, worst pauses/rc).
        suites_dir = root / "bench" / "helix" / "suites"
        if str(suites_dir) not in sys.path:
            sys.path.insert(0, str(suites_dir))
        import http4s_doubling  # noqa: E402
        import stress as stress_suite  # noqa: E402

        assert callable(stress_suite.run_scalafmt_round)
        r0 = {
            "gc": "helix", "tier": "1G", "sessions": 262144, "load_tool": "wrk",
            "json_rps": 30000, "svc32_rps": 30000, "svc64_rps": 31000, "svc64_p99": 2.0,
            "concurrencies": {"64": {"rps": 31000, "p99_ms": 2.0, "errors": 0}},
            "errors": 0, "rss_mb": 600.0, "rss_after_json_mb": 590.0, "rss_peak_mb": 610.0,
            "rss_steady_drift_mb": 10.0, "stw_cnt": 10, "stw_p99": 0.2, "stw_max": 0.3,
            "work_max": 0.1, "ttsp_max": 0.2, "full_cnt": 0, "young_cnt": 10, "young_max": 0.3,
            "mark_cnt": 0, "mark_max": 0.0, "grp_cnt": 0, "grp_max": 0.0,
            "top_pauses": [{"total_ms": 0.3, "work_ms": 0.1, "ttsp_ms": 0.2, "phase": "young_stw"}],
            "skew_count": 0, "skew_max_if": 0.0, "mem_summary": None,
            "warn_count": 0, "warns": [], "exit_code": 0, "status": "OK",
        }
        r1 = dict(
            r0,
            stw_max=4.5,
            top_pauses=[{"total_ms": 4.5, "work_ms": 0.2, "ttsp_ms": 4.3, "phase": "young_stw"}],
            skew_count=1,
            skew_max_if=3.1,
            mem_summary={"heap_used_bytes": 1234},
            exit_code=-11,
            status="EXIT_FAIL(rc=-11)",
        )
        agg = http4s_doubling._aggregate_abba_rows([r0, r1], "helix", 1.0)
        assert agg["top_pauses"][0]["total_ms"] == 4.5, agg["top_pauses"]
        assert agg["exit_code"] == -11 and agg["mem_summary"] == {"heap_used_bytes": 1234}, agg
        assert agg["status"] == "EXIT_FAIL(rc=-11)", agg["status"]
        z_row = http4s_doubling._apply_tier_status(dict(r0, svc64_rps=0), "helix", 1.0)
        assert "ZERO_RPS" in z_row["status"], z_row
        s_row = http4s_doubling._apply_tier_status(dict(r0, skew_count=2), "helix", 1.0)
        assert "SKEW(2)" in s_row["status"], s_row

        sub_env = os.environ.copy()
        sub_env["HELIX_BENCH_FAKE_LOAD1"] = "64.0"
        for runner_cmd in (
            [
                sys.executable,
                str(root / "bench" / "helix" / "run.py"),
                "--suites",
                "sjsonnet",
                "--require-quiet-host",
                "--max-quiet-load-ratio",
                "0.10",
            ],
            [
                sys.executable,
                str(root / "scripts" / "check-helix-ttsp-gate.py"),
                "--run-gate",
                "--require-quiet-host",
                "--max-quiet-load-ratio",
                "0.10",
            ],
            [
                sys.executable,
                str(root / "bench" / "helix" / "suites" / "http4s_doubling.py"),
                "--require-quiet-host",
                "--max-quiet-load-ratio",
                "0.10",
            ],
            [
                sys.executable,
                str(root / "bench" / "helix" / "suites" / "stress.py"),
                "--require-quiet-host",
                "--max-quiet-load-ratio",
                "0.10",
            ],
        ):
            proc = subprocess.run(
                runner_cmd,
                cwd=str(root),
                env=sub_env,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            assert proc.returncode == BENCH_EXIT_INCONCLUSIVE, (
                f"{runner_cmd[1]}: expected exit {BENCH_EXIT_INCONCLUSIVE}, got {proc.returncode}: "
                f"stdout={proc.stdout!r} stderr={proc.stderr!r}"
            )

    print(
        f"  [PASS] check-helix-hygiene self-test verified ({env_cnt} GC_HELIX_* vars, "
        "C11 literal concat, inline py/sh compat expiry, floor(quota/period) + systemd-safe "
        f"burst_unbounded, anchored linker warnings, pair-aligned ABBA, and quiet-host exit {BENCH_EXIT_INCONCLUSIVE})."
    )
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(
        description="Helix GC env-var registry, compat-shim expiry & benchmark hygiene gate"
    )
    ap.add_argument("--root", default=str(REPO_ROOT))
    ap.add_argument(
        "--today",
        default="",
        help="ISO date YYYY-MM-DD override for compat expiry check (default: today UTC)",
    )
    ap.add_argument("--self-test", action="store_true", help="Run live + Gate A/B self-tests")
    args = ap.parse_args()

    root = Path(args.root).resolve()
    today_opt = dt.date.fromisoformat(args.today) if args.today else None
    if args.self_test:
        return run_self_tests(root, today_opt)

    today = today_opt if today_opt is not None else dt.datetime.now(dt.timezone.utc).date()
    env_cnt, compat_cnt, errors = check_repo_hygiene(root, today)
    if errors:
        for err in errors:
            print(f"FAIL [Helix Hygiene Gate]: {err}", file=sys.stderr)
        return 1
    print(
        f"  [PASS] Helix hygiene gate verified 1:1 registry for {env_cnt} GC_HELIX_* "
        f"env vars and {compat_cnt} active compat expiry markers."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
