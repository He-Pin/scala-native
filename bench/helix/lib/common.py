#!/usr/bin/env python3
"""Shared helpers for the repeatable Helix GC benchmark, stress & fuzz suite.

Provides unified raw GC_STATS_FILE CSV parsing for both Helix and Commix,
canonical `GC_HELIX_*` environment registration & ambient scrubbing, dual-metric
host/cgroup CPU probing (`parallelism` vs `floor(quota / period)` `quota_cpus` +
`burst_unbounded`), quiet-host contention checks (`BENCH_EXIT_INCONCLUSIVE = 3`),
counterbalanced `ABBA` paired execution scheduling, ephemeral port allocation,
non-blocking TCP readiness probing, cgroup-aware effective RAM detection,
heap-size parsing, normalized scalafmt SHA-256 hashing, and cross-platform
peak-RSS subprocess execution via os.wait4.
"""

from collections import defaultdict
import csv
import hashlib
import math
import os
from pathlib import Path
import platform
import re
import signal
import socket
import statistics
import subprocess
import sys
import threading
import time
from typing import Any, Dict, FrozenSet, Iterable, List, Mapping, Optional, Sequence, Tuple


# Distinct exit code when a benchmark run is skipped/aborted due to noisy-host
# contention rather than a code/performance regression (`1`) or CLI usage (`2`).
BENCH_EXIT_INCONCLUSIVE = 3

# Canonical 1:1 registry of every runtime `GC_HELIX_*` environment variable read
# across `nativelib/src/main/resources/scala-native/gc/helix/*.{c,h}`.
# Enforced against C sources at static-gate time by `scripts/check-helix-hygiene.py`.
REGISTERED_HELIX_ENV_VARS: FrozenSet[str] = frozenset(
    {
        "GC_HELIX_ALLOC_PROFILE_PATH",
        "GC_HELIX_ALLOC_SAMPLE_BYTES",
        "GC_HELIX_CHECKMARK",
        "GC_HELIX_DIAG_STALL_US",
        "GC_HELIX_DIAG_STW_US",
        "GC_HELIX_DIAG_YC_ALL",
        "GC_HELIX_DUMP_FLAGS",
        "GC_HELIX_DUMP_ON_OOM",
        "GC_HELIX_EXPLAIN_REGION",
        "GC_HELIX_EXPLICIT_GC_STW",
        "GC_HELIX_FALLBACK_PROFILE",
        "GC_HELIX_FTRACE",
        "GC_HELIX_FTRACE_PATH",
        "GC_HELIX_HISTOGRAM",
        "GC_HELIX_HISTOGRAM_TOP",
        "GC_HELIX_INTENSITY",
        "GC_HELIX_LIVE_THRESHOLD",
        "GC_HELIX_LOCKDEP",
        "GC_HELIX_MAX_ALLOC_STALL_MS",
        "GC_HELIX_MAX_GROUPS",
        "GC_HELIX_MAX_TENURING_AGE",
        "GC_HELIX_MAX_YOUNG_RATIO",
        "GC_HELIX_MAX_YOUNG_SIZE",
        "GC_HELIX_MEMBARRIER",
        "GC_HELIX_MEMORY_SUMMARY_ON_EXIT",
        "GC_HELIX_MEMORY_SUMMARY_ON_OOM",
        "GC_HELIX_MIN_YOUNG_RATIO",
        "GC_HELIX_MODE",
        "GC_HELIX_MUZZY_DECAY",
        "GC_HELIX_NOCACHE",
        "GC_HELIX_NUMA",
        "GC_HELIX_OLD_TRIGGER_RATIO",
        "GC_HELIX_PERFETTO",
        "GC_HELIX_PERFETTO_CAP",
        "GC_HELIX_PERFETTO_PATH",
        "GC_HELIX_PERIODIC_GC_SEC",
        "GC_HELIX_POWER_MODE",
        "GC_HELIX_PRETOUCH",
        "GC_HELIX_QUARANTINE",
        "GC_HELIX_QUARANTINE_PROT",
        "GC_HELIX_RACE_JITTER",
        "GC_HELIX_REGION_SIZE",
        "GC_HELIX_SCHED_SEED",
        "GC_HELIX_SIGNPOST",
        "GC_HELIX_SOFT_MAX_HEAP_SIZE",
        "GC_HELIX_STACK_WATERMARK",
        "GC_HELIX_STATEPOINT_HEURISTIC_START",
        "GC_HELIX_STATEPOINT_LOG",
        "GC_HELIX_STATEPOINT_PIN_PRECISE",
        "GC_HELIX_STATEPOINT_SHADOW",
        "GC_HELIX_STRESS",
        "GC_HELIX_STRESS_EVAC",
        "GC_HELIX_STW_STATS",
        "GC_HELIX_THP",
        "GC_HELIX_THREADS",
        "GC_HELIX_TRACE_STRAGGLER_US",
        "GC_HELIX_VERIFY",
        "GC_HELIX_YOUNG_BREAKDOWN",
        "GC_HELIX_YOUNG_RATIO",
        "GC_HELIX_YOUNG_TRIGGER_RATIO",
    }
)


def sanitize_helix_bench_env(
    base_env: Optional[Mapping[str, str]] = None,
    allow_keys: Iterable[str] = (),
) -> Tuple[Dict[str, str], List[str]]:
    """Remove ambient `GC_HELIX_*` variables from benchmark subprocess environments.

    Prevents stray shell exports (e.g. `GC_HELIX_NOCACHE=1`, `GC_HELIX_STRESS=...`,
    `GC_HELIX_THREADS=...`) from silently contaminating baseline vs candidate runs.
    """
    src = dict(os.environ if base_env is None else base_env)
    allowed = set(allow_keys)
    scrubbed: List[str] = []
    for k in list(src.keys()):
        if k.startswith("GC_HELIX_") and k not in allowed:
            scrubbed.append(k)
            del src[k]
    scrubbed.sort()
    return src, scrubbed


def parse_cpulist_count(raw: str) -> int:
    """Parse a Linux CPU range list (e.g. '0-3,8,10-11' -> 7). Returns 0 if invalid."""
    s = raw.strip().replace(" ", "")
    if not s:
        return 0
    total = 0
    for part in s.split(","):
        if not part:
            return 0
        if "-" in part:
            pieces = part.split("-")
            if len(pieces) != 2 or not pieces[0].isdigit() or not pieces[1].isdigit():
                return 0
            lo, hi = int(pieces[0]), int(pieces[1])
            if hi < lo:
                return 0
            total += hi - lo + 1
        elif part.isdigit():
            total += 1
        else:
            return 0
    return total


_CONTAINER_CGROUP_RE = re.compile(
    r"/(kubepods|docker|containerd|crio|cri-containerd|libpod|podman|lxc|ecs|buildkit|actions_job)([/.-]|$)",
    re.IGNORECASE,
)


def _clamp_v2_cpu_max_file(
    path: Path, cur_quota: Optional[int], cur_ratio: Optional[float]
) -> Tuple[Optional[int], Optional[float]]:
    if not path.is_file():
        return cur_quota, cur_ratio
    try:
        parts = path.read_text(errors="replace").strip().split()
    except OSError:
        return cur_quota, cur_ratio
    if len(parts) < 2 or parts[0] == "max":
        return cur_quota, cur_ratio
    if parts[0].isdigit() and parts[1].isdigit():
        q, p = int(parts[0]), int(parts[1])
        if q > 0 and p > 0:
            ratio = float(q) / float(p)
            c = max(1, q // p)
            if cur_ratio is None or ratio < cur_ratio:
                cur_ratio = ratio
            if cur_quota is None or c < cur_quota:
                cur_quota = c
    return cur_quota, cur_ratio


def _clamp_v1_cfs_dir(
    dir_path: Path, cur_quota: Optional[int], cur_ratio: Optional[float]
) -> Tuple[Optional[int], Optional[float]]:
    qf = dir_path / "cpu.cfs_quota_us"
    pf = dir_path / "cpu.cfs_period_us"
    if not (qf.is_file() and pf.is_file()):
        return cur_quota, cur_ratio
    try:
        q_raw = qf.read_text(errors="replace").strip()
        p_raw = pf.read_text(errors="replace").strip()
    except OSError:
        return cur_quota, cur_ratio
    if not q_raw or q_raw.startswith("-") or not q_raw.isdigit() or not p_raw.isdigit():
        return cur_quota, cur_ratio
    q, p = int(q_raw), int(p_raw)
    if q > 0 and p > 0:
        ratio = float(q) / float(p)
        c = max(1, q // p)
        if cur_ratio is None or ratio < cur_ratio:
            cur_ratio = ratio
        if cur_quota is None or c < cur_quota:
            cur_quota = c
    return cur_quota, cur_ratio


def probe_host_cpu_budget(
    proc_cgroup_path: Path = Path("/proc/self/cgroup"),
    cgroup_root: Path = Path("/sys/fs/cgroup"),
    proc_status_path: Path = Path("/proc/self/status"),
    logical_cpus_override: Optional[int] = None,
    in_container_override: Optional[bool] = None,
    container_marker_paths: Tuple[Path, ...] = (
        Path("/.dockerenv"),
        Path("/run/.containerenv"),
    ),
) -> Dict[str, Any]:
    """Probe dual-metric CPU budget: instantaneous `parallelism` vs `floor(quota/period)` `quota_cpus`."""
    logical = int(logical_cpus_override if logical_cpus_override is not None else (os.cpu_count() or 1))
    if logical < 1:
        logical = 1
    parallelism = logical

    if proc_status_path.is_file():
        try:
            for ln in proc_status_path.read_text(errors="replace").splitlines():
                if ln.startswith("Cpus_allowed_list:"):
                    cnt = parse_cpulist_count(ln.split(":", 1)[1])
                    if 1 <= cnt < parallelism:
                        parallelism = cnt
                    break
        except OSError:
            pass

    v2_rel = ""
    v1_cpu_rel = ""
    v1_cpuset_rel = ""
    in_container_cgroup = False
    if proc_cgroup_path.is_file():
        try:
            for ln in proc_cgroup_path.read_text(errors="replace").splitlines():
                parts = ln.split(":", 2)
                if len(parts) != 3:
                    continue
                cid, ctrls, rel = parts[0].strip(), parts[1].strip(), parts[2].strip()
                if rel and not rel.lower().endswith(".service") and _CONTAINER_CGROUP_RE.search(rel):
                    in_container_cgroup = True
                if cid == "0" and ctrls == "" and rel:
                    v2_rel = rel
                else:
                    ctrl_set = set(ctrls.split(",")) if ctrls else set()
                    if "cpu" in ctrl_set and rel:
                        v1_cpu_rel = rel
                    if "cpuset" in ctrl_set and rel:
                        v1_cpuset_rel = rel
        except OSError:
            pass

    for cs_cand in (
        cgroup_root / v2_rel.lstrip("/") / "cpuset.cpus.effective" if v2_rel else None,
        cgroup_root / v2_rel.lstrip("/") / "cpuset.cpus" if v2_rel else None,
        cgroup_root / "cpuset" / v1_cpuset_rel.lstrip("/") / "cpuset.effective_cpus" if v1_cpuset_rel else None,
        cgroup_root / "cpuset" / v1_cpuset_rel.lstrip("/") / "cpuset.cpus" if v1_cpuset_rel else None,
    ):
        if cs_cand is not None and cs_cand.is_file():
            try:
                cnt = parse_cpulist_count(cs_cand.read_text(errors="replace"))
                if 1 <= cnt < parallelism:
                    parallelism = cnt
            except OSError:
                pass

    quota_cpus: Optional[int] = None
    quota_ratio: Optional[float] = None
    if v2_rel and cgroup_root.is_dir():
        cur_rel = v2_rel
        for _ in range(32):
            target = cgroup_root / cur_rel.lstrip("/") / "cpu.max"
            quota_cpus, quota_ratio = _clamp_v2_cpu_max_file(target, quota_cpus, quota_ratio)
            if cur_rel in ("", "/"):
                break
            parent = cur_rel.rsplit("/", 1)[0]
            cur_rel = parent if parent else "/"
    quota_cpus, quota_ratio = _clamp_v2_cpu_max_file(cgroup_root / "cpu.max", quota_cpus, quota_ratio)

    for v1_name in ("cpu", "cpu,cpuacct"):
        v1_base = cgroup_root / v1_name
        if v1_base.is_dir():
            if v1_cpu_rel:
                cur_rel = v1_cpu_rel
                for _ in range(32):
                    target = v1_base / cur_rel.lstrip("/")
                    quota_cpus, quota_ratio = _clamp_v1_cfs_dir(target, quota_cpus, quota_ratio)
                    if cur_rel in ("", "/"):
                        break
                    parent = cur_rel.rsplit("/", 1)[0]
                    cur_rel = parent if parent else "/"
            quota_cpus, quota_ratio = _clamp_v1_cfs_dir(v1_base, quota_cpus, quota_ratio)

    effective = min(parallelism, quota_cpus) if quota_cpus is not None else parallelism
    effective = max(1, effective)
    if in_container_override is not None:
        in_container = bool(in_container_override)
    else:
        in_container = bool(
            in_container_cgroup
            or any(m.exists() for m in container_marker_paths)
        )
    burst_unbounded = bool(in_container and quota_cpus is None and parallelism > 1)
    return {
        "logical_cpus": logical,
        "parallelism": parallelism,
        "quota_cpus": quota_cpus,
        "quota_ratio": round(quota_ratio, 3) if quota_ratio is not None else None,
        "effective_cpus": effective,
        "in_container": in_container,
        "burst_unbounded": burst_unbounded,
    }


def _parse_ps_cpu_lines(
    raw_text: str,
    self_pid: Optional[int] = None,
    min_cpu_pct: float = 5.0,
    limit: int = 3,
) -> List[Dict[str, Any]]:
    """Parse `ps -eo pid=,pcpu=,comm=` output into top CPU consumers."""
    rows: List[Tuple[float, int, str]] = []
    for raw_ln in raw_text.splitlines():
        s = raw_ln.strip()
        if not s:
            continue
        parts = s.split(None, 2)
        if len(parts) < 3 or not parts[0].isdigit():
            continue
        pid = int(parts[0])
        if self_pid is not None and pid == self_pid:
            continue
        try:
            pcpu = float(parts[1].replace(",", "."))
        except ValueError:
            continue
        if not math.isfinite(pcpu) or pcpu < min_cpu_pct:
            continue
        raw_comm = parts[2].strip()
        comm = raw_comm if raw_comm.startswith("[") else Path(raw_comm).name
        if comm in ("ps", ""):
            continue
        rows.append((pcpu, pid, comm))
    rows.sort(key=lambda item: (-item[0], item[1]))
    return [
        {"pid": pid, "cpu_pct": round(pcpu, 1), "comm": comm}
        for pcpu, pid, comm in rows[: max(0, limit)]
    ]


def _probe_top_cpu_processes(
    min_cpu_pct: float = 5.0, limit: int = 3
) -> List[Dict[str, Any]]:
    """Best-effort portable POSIX snapshot of top CPU-consuming processes."""
    if sys.platform == "win32":
        return []
    try:
        out = subprocess.check_output(
            ["ps", "-eo", "pid=,pcpu=,comm="],
            stderr=subprocess.DEVNULL,
            timeout=2.0,
        ).decode("utf-8", "replace")
    except Exception:
        return []
    return _parse_ps_cpu_lines(
        out, self_pid=os.getpid(), min_cpu_pct=min_cpu_pct, limit=limit
    )


def _sample_instant_cpu_busy_ratio(window_sec: float = 0.5) -> Optional[float]:
    """Measure instantaneous host CPU busy fraction in `[0.0, 1.0]` over `window_sec`.

    Avoids multi-minute false stalls caused by POSIX 1-minute EWMA `loadavg`
    decaying slowly after a finished compilation/link step while still catching
    genuinely active host contention across Linux, macOS, and BSDs.
    """
    if window_sec <= 0.0 or sys.platform == "win32":
        return None
    if sys.platform.startswith("linux"):
        def _read_proc_stat() -> Optional[Tuple[int, int]]:
            try:
                with open("/proc/stat", "r", encoding="utf-8", errors="ignore") as fh:
                    first = fh.readline()
            except OSError:
                return None
            parts = first.split()
            if len(parts) < 5 or parts[0] != "cpu":
                return None
            try:
                vals = [int(x) for x in parts[1:]]
            except ValueError:
                return None
            idle_all = vals[3] + (vals[4] if len(vals) > 4 else 0)
            total = sum(vals)
            return (total - idle_all, total)

        s0 = _read_proc_stat()
        if s0 is None:
            return None
        time.sleep(window_sec)
        s1 = _read_proc_stat()
        if s1 is None:
            return None
        d_total = s1[1] - s0[1]
        if d_total <= 0:
            return None
        d_busy = max(0, s1[0] - s0[0])
        return min(1.0, float(d_busy) / float(d_total))

    if sys.platform == "darwin":
        try:
            import ctypes

            lib = ctypes.CDLL("/usr/lib/libSystem.B.dylib")
            lib.mach_host_self.restype = ctypes.c_uint
            lib.mach_task_self.restype = ctypes.c_uint
            lib.mach_port_deallocate.argtypes = [ctypes.c_uint, ctypes.c_uint]
            lib.mach_port_deallocate.restype = ctypes.c_int
            lib.host_statistics.argtypes = [
                ctypes.c_uint,
                ctypes.c_int,
                ctypes.POINTER(ctypes.c_uint),
                ctypes.POINTER(ctypes.c_uint),
            ]
            lib.host_statistics.restype = ctypes.c_int
            # Mach public API: HOST_CPU_LOAD_INFO = 3, HOST_CPU_LOAD_INFO_COUNT = 4
            # Layout: [CPU_STATE_USER, CPU_STATE_SYSTEM, CPU_STATE_IDLE, CPU_STATE_NICE]
            host_port = lib.mach_host_self()
            try:
                def _snap() -> Optional[Tuple[int, int, int, int]]:
                    buf = (ctypes.c_uint * 4)()
                    cnt = ctypes.c_uint(4)
                    rc = lib.host_statistics(host_port, 3, buf, ctypes.byref(cnt))
                    if rc != 0 or cnt.value < 4:
                        return None
                    return (int(buf[0]), int(buf[1]), int(buf[2]), int(buf[3]))

                t0 = _snap()
                if t0 is None:
                    return None
                time.sleep(window_sec)
                t1 = _snap()
                if t1 is None:
                    return None
            finally:
                try:
                    lib.mach_port_deallocate(lib.mach_task_self(), host_port)
                except Exception:
                    pass
            d = [((b - a) & 0xFFFFFFFF) for a, b in zip(t0, t1)]
            d_total = sum(d)
            if d_total <= 0:
                return None
            d_busy = d[0] + d[1] + d[3]
            return min(1.0, float(d_busy) / float(d_total))
        except Exception:
            return None

    # FreeBSD / OpenBSD / NetBSD fallback via `sysctl -n kern.cp_time`
    if any(sys.platform.startswith(p) for p in ("freebsd", "openbsd", "netbsd", "dragonfly")):
        def _read_bsd_cp_time() -> Optional[Tuple[int, int]]:
            try:
                out = subprocess.check_output(
                    ["sysctl", "-n", "kern.cp_time"],
                    stderr=subprocess.DEVNULL,
                    timeout=1.0,
                ).decode("utf-8", "replace")
                vals = [int(tok) for tok in re.findall(r"\d+", out)]
            except Exception:
                return None
            if len(vals) < 5:
                return None
            total = sum(vals[:5])
            idle = vals[4]
            return (total - idle, total)

        s0 = _read_bsd_cp_time()
        if s0 is None:
            return None
        time.sleep(window_sec)
        s1 = _read_bsd_cp_time()
        if s1 is None:
            return None
        d_total = s1[1] - s0[1]
        if d_total <= 0:
            return None
        d_busy = max(0, s1[0] - s0[0])
        return min(1.0, float(d_busy) / float(d_total))

    return None


def check_quiet_host(
    max_load_ratio: float = 0.35,
    cpu_budget: Optional[Dict[str, Any]] = None,
    loadavg_1m_override: Optional[float] = None,
    instant_cpu_override: Optional[float] = None,
) -> Tuple[bool, str, Dict[str, Any]]:
    """Verify host load is quiet enough for decision-grade latency/throughput benchmarking."""
    budget = probe_host_cpu_budget() if cpu_budget is None else dict(cpu_budget)
    eff_cpus = max(1, int(budget.get("effective_cpus", 1)))
    load1 = 0.0
    is_mocked = False
    if loadavg_1m_override is not None:
        load1 = float(loadavg_1m_override)
        is_mocked = True
    elif os.environ.get("HELIX_BENCH_FAKE_LOAD1", "").strip():
        load1 = float(os.environ["HELIX_BENCH_FAKE_LOAD1"].strip())
        is_mocked = True
    elif hasattr(os, "getloadavg"):
        try:
            load1 = float(os.getloadavg()[0])
        except OSError:
            load1 = 0.0
    ratio = load1 / float(eff_cpus)
    details: Dict[str, Any] = {
        "loadavg_1m": round(load1, 3),
        "effective_cpus": eff_cpus,
        "load_ratio": round(ratio, 3),
        "max_load_ratio": round(max_load_ratio, 3),
        "burst_unbounded": bool(budget.get("burst_unbounded", False)),
        "instant_cpu_ratio": None,
        "top_cpu_procs": [],
    }
    if max_load_ratio <= 0.0 or ratio > max_load_ratio:
        inst_ratio: Optional[float] = None
        if max_load_ratio > 0.0:
            if instant_cpu_override is not None:
                inst_ratio = float(instant_cpu_override)
            elif not is_mocked:
                inst_ratio = _sample_instant_cpu_busy_ratio(0.5)
        if inst_ratio is not None:
            details["instant_cpu_ratio"] = round(inst_ratio, 3)
            if max_load_ratio > 0.0 and inst_ratio <= max_load_ratio:
                return (
                    True,
                    (
                        f"ok (1m loadavg={load1:.2f} decaying, "
                        f"instant_cpu={inst_ratio:.2f} <= {max_load_ratio:.2f})"
                    ),
                    details,
                )
        top_procs = [] if is_mocked else _probe_top_cpu_processes()
        details["top_cpu_procs"] = top_procs
        reason = (
            f"host 1m loadavg={load1:.2f} across effective_cpus={eff_cpus} "
            f"(ratio={ratio:.2f} > max_load_ratio={max_load_ratio:.2f})"
        )
        if inst_ratio is not None:
            reason = f"{reason}, instant_cpu={inst_ratio:.2f}"
        if top_procs:
            culprits = ", ".join(
                f"pid={p['pid']} ({p['comm']} {p['cpu_pct']:.1f}%)"
                for p in top_procs
            )
            reason = f"{reason}; top CPU: {culprits}"
        return False, reason, details
    return True, "ok", details


def ensure_fd_limit(min_fds: int = 4096) -> Tuple[int, int, int]:
    """Raise POSIX soft RLIMIT_NOFILE to at least `min_fds` (bounded by hard limit).

    Prevents macOS's default 256-FD soft cap from causing EMFILE failures during
    high-concurrency (`c >= 128`) keep-alive benchmarks. Returns `(old_soft, new_soft, hard)`
    or `(0, 0, 0)` on platforms without `resource.RLIMIT_NOFILE`.
    """
    if min_fds <= 0 or sys.platform == "win32":
        return (0, 0, 0)
    try:
        import resource
    except ImportError:
        return (0, 0, 0)
    if not hasattr(resource, "RLIMIT_NOFILE"):
        return (0, 0, 0)
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    except (OSError, ValueError):
        return (0, 0, 0)
    rlim_inf = getattr(resource, "RLIM_INFINITY", -1)
    if soft == rlim_inf or soft < 0 or soft >= min_fds:
        return (int(soft), int(soft), int(hard))
    ceiling = min_fds if (hard == rlim_inf or hard < 0) else min(min_fds, int(hard))
    candidates: List[int] = []
    for step in (ceiling, 10240, 4096, 2048, 1024, 512):
        if soft < step <= ceiling and step not in candidates:
            candidates.append(step)
    for target in candidates:
        try:
            resource.setrlimit(resource.RLIMIT_NOFILE, (target, hard))
            new_soft, new_hard = resource.getrlimit(resource.RLIMIT_NOFILE)
            return (int(soft), int(new_soft), int(new_hard))
        except (OSError, ValueError):
            continue
    return (int(soft), int(soft), int(hard))


def newest_helix_source_mtime(repo_root: Path) -> Tuple[float, str]:
    """Return `(mtime, relative_path)` of the newest Helix GC runtime/codegen source file."""
    newest_t = 0.0
    newest_p = ""
    globs = [
        repo_root / "nativelib" / "src" / "main" / "resources" / "scala-native" / "gc" / "helix",
        repo_root / "tools" / "src" / "main" / "scala" / "scala" / "scalanative" / "codegen",
    ]
    extra_files = [
        repo_root / "tools" / "src" / "main" / "scala" / "scala" / "scalanative" / "build" / "GarbageCollectorConfig.scala",
        repo_root / "sbt-scala-native" / "src" / "main" / "scala" / "scala" / "scalanative" / "sbtplugin" / "NativeConfigJsonFormats.scala",
        repo_root / "tools" / "src" / "main" / "scala" / "scala" / "scalanative" / "codegen" / "Lower.scala",
    ]
    for base in globs:
        if not base.exists():
            continue
        for p in base.rglob("*"):
            if not p.is_file():
                continue
            if base.name == "codegen" and "Helix" not in p.name:
                continue
            if p.suffix not in (".c", ".h", ".scala"):
                continue
            try:
                mt = p.stat().st_mtime
            except OSError:
                continue
            if mt > newest_t:
                newest_t = mt
                newest_p = str(p.relative_to(repo_root))
    for p in extra_files:
        if p.is_file():
            try:
                mt = p.stat().st_mtime
            except OSError:
                continue
            if mt > newest_t:
                newest_t = mt
                newest_p = str(p.relative_to(repo_root))
    return newest_t, newest_p


def find_stale_helix_binaries(
    repo_root: Path,
    named_bins: Sequence[Tuple[str, Optional[Path]]],
) -> Tuple[str, List[str]]:
    """Compare executable mtimes against `newest_helix_source_mtime(repo_root)`."""
    src_mtime, src_name = newest_helix_source_mtime(repo_root)
    if src_mtime <= 0.0:
        return "", []
    stale: List[str] = []
    for label, bpath in named_bins:
        if bpath is None or not bpath.is_file():
            continue
        try:
            bmt = bpath.stat().st_mtime
        except OSError:
            continue
        if bmt + 2.0 < src_mtime:
            age_min = (src_mtime - bmt) / 60.0
            stale.append(f"{label} ({bpath.name}, older than {src_name} by {age_min:.1f} min)")
    return src_name, stale


def build_abba_schedule(label_a: str, label_b: str, pairs: int) -> List[Tuple[int, str]]:
    """Build counterbalanced paired ABBA execution order (`[A,B, B,A, A,B, B,A, ...]`).

    Cancels first-order linear thermal/frequency drift across paired comparisons.
    """
    if pairs < 1:
        raise ValueError(f"pairs must be >= 1, got {pairs}")
    schedule: List[Tuple[int, str]] = []
    for p in range(pairs):
        if (p & 1) == 0:
            schedule.append((p, label_a))
            schedule.append((p, label_b))
        else:
            schedule.append((p, label_b))
            schedule.append((p, label_a))
    return schedule


def summarize_abba_pairs(
    samples_a: Sequence[Optional[float]],
    samples_b: Sequence[Optional[float]],
) -> Dict[str, Any]:
    """Summarize pair-aligned `A / B` ratios across counterbalanced ABBA blocks.

    `samples_a[i]` and `samples_b[i]` are indexed by `pair_idx` (`0 .. pairs-1`),
    allowing `None` when a run in pair `i` failed so surviving pairs never shift
    or cross-pair across slots. Reports both per-pair ratios (`A_i / B_i`, exact
    under multiplicative drift) and complete 4-slot tetrad ratios
    (`(A_{2k} + A_{2k+1}) / (B_{2k} + B_{2k+1})`, exact zero first-order bias
    under additive linear thermal drift when all 4 slots in pairs `2k` and `2k+1`
    succeeded).
    """
    n = min(len(samples_a), len(samples_b))
    pair_ratios: List[float] = []
    for i in range(n):
        va = samples_a[i]
        vb = samples_b[i]
        if va is not None and vb is not None and va > 0.0 and vb > 0.0:
            pair_ratios.append(va / vb)
    tetrad_ratios: List[float] = []
    for k in range(n // 2):
        a0, a1 = samples_a[2 * k], samples_a[2 * k + 1]
        b0, b1 = samples_b[2 * k], samples_b[2 * k + 1]
        if (
            a0 is not None
            and a1 is not None
            and b0 is not None
            and b1 is not None
            and a0 > 0.0
            and a1 > 0.0
            and b0 > 0.0
            and b1 > 0.0
        ):
            tetrad_ratios.append((a0 + a1) / (b0 + b1))
    if not pair_ratios:
        return {
            "pairs": 0,
            "pair_ratios": [],
            "tetrad_ratios": [],
            "median_a_over_b": 0.0,
            "geomean_a_over_b": 0.0,
            "tetrad_geomean_a_over_b": 0.0,
            "min_a_over_b": 0.0,
            "max_a_over_b": 0.0,
        }
    gm = math.exp(sum(math.log(r) for r in pair_ratios) / len(pair_ratios))
    tgm = (
        math.exp(sum(math.log(r) for r in tetrad_ratios) / len(tetrad_ratios))
        if tetrad_ratios
        else gm
    )
    return {
        "pairs": len(pair_ratios),
        "pair_ratios": [round(r, 6) for r in pair_ratios],
        "tetrad_ratios": [round(r, 6) for r in tetrad_ratios],
        "median_a_over_b": round(statistics.median(pair_ratios), 6),
        "geomean_a_over_b": round(gm, 6),
        "tetrad_geomean_a_over_b": round(tgm, 6),
        "min_a_over_b": round(min(pair_ratios), 6),
        "max_a_over_b": round(max(pair_ratios), 6),
    }


_ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
_SCALAFMT_PROGRESS_RE = re.compile(r"^\s+out\s+\d+\.\d+%\s+\d+,\s+fmt\s+")


def pct(vals: List[float], p: float) -> float:
    """Compute percentile p in [0.0, 1.0] (or 0..100 if p > 1)."""
    if not vals:
        return 0.0
    frac = (p / 100.0) if p > 1.0 else p
    s = sorted(vals)
    idx = min(len(s) - 1, max(0, int(round((len(s) - 1) * frac))))
    return s[idx]


def pick_free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return int(s.getsockname()[1])


def tcp_port_open(host: str, port: int, timeout_s: float = 0.05) -> bool:
    """Non-blocking loopback TCP connect probe (immune to buffered server stdout)."""
    try:
        with socket.create_connection((host, port), timeout=timeout_s):
            return True
    except OSError:
        return False


def parse_size_bytes(spec: str) -> int:
    u = spec.strip().upper()
    if u.endswith("G"):
        return int(float(u[:-1]) * (1024 ** 3))
    if u.endswith("M"):
        return int(float(u[:-1]) * (1024 ** 2))
    if u.endswith("K"):
        return int(float(u[:-1]) * 1024)
    return int(float(u))


def normalize_scalafmt_stdout_sha(stdout_txt: str) -> str:
    """Strip ANSI erase codes and transient 1s progress ticks before hashing."""
    normalized_lines = [
        clean
        for raw_ln in stdout_txt.splitlines()
        for clean in (_ANSI_RE.sub("", raw_ln),)
        if not clean.startswith("Looking for unformatted files... [")
        and not _SCALAFMT_PROGRESS_RE.match(clean)
    ]
    return hashlib.sha256("\n".join(normalized_lines).encode("utf-8")).hexdigest()[:16]


def _win32_total_ram_bytes() -> int:
    try:
        import ctypes

        class _MemStatusEx(ctypes.Structure):
            _fields_ = [
                ("dwLength", ctypes.c_ulong),
                ("dwMemoryLoad", ctypes.c_ulong),
                ("ullTotalPhys", ctypes.c_ulonglong),
                ("ullAvailPhys", ctypes.c_ulonglong),
                ("ullTotalPageFile", ctypes.c_ulonglong),
                ("ullAvailPageFile", ctypes.c_ulonglong),
                ("ullTotalVirtual", ctypes.c_ulonglong),
                ("ullAvailVirtual", ctypes.c_ulonglong),
                ("ullAvailExtendedVirtual", ctypes.c_ulonglong),
            ]

        st = _MemStatusEx()
        st.dwLength = ctypes.sizeof(st)
        if ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(st)):
            return int(st.ullTotalPhys)
    except Exception:
        pass
    return 0


def _win32_process_rss_mb(pid: int, peak: bool = False, handle: Optional[int] = None) -> float:
    try:
        import ctypes

        class _ProcessMemoryCounters(ctypes.Structure):
            _fields_ = [
                ("cb", ctypes.c_ulong),
                ("PageFaultCount", ctypes.c_ulong),
                ("PeakWorkingSetSize", ctypes.c_size_t),
                ("WorkingSetSize", ctypes.c_size_t),
                ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
                ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                ("PagefileUsage", ctypes.c_size_t),
                ("PeakPagefileUsage", ctypes.c_size_t),
            ]

        opened = False
        h = handle
        if not h:
            PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
            h = ctypes.windll.kernel32.OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, False, int(pid))
            if not h:
                return 0.0
            opened = True
        try:
            pmc = _ProcessMemoryCounters()
            pmc.cb = ctypes.sizeof(pmc)
            ok = ctypes.windll.psapi.GetProcessMemoryInfo(h, ctypes.byref(pmc), pmc.cb)
            if ok:
                val = pmc.PeakWorkingSetSize if peak else pmc.WorkingSetSize
                return float(val) / (1024.0 * 1024.0)
        finally:
            if opened:
                ctypes.windll.kernel32.CloseHandle(h)
    except Exception:
        pass
    return 0.0


def detect_effective_ram_bytes() -> int:
    """Detect effective available RAM (macOS sysctl, Windows GlobalMemoryStatusEx, Linux /proc/meminfo + cgroup v1/v2)."""
    ram = 8 * (1024 ** 3)
    sysname = platform.system()
    if sysname == "Darwin":
        try:
            out = subprocess.check_output(["sysctl", "-n", "hw.memsize"]).decode().strip()
            if out.isdigit():
                ram = int(out)
        except Exception:
            pass
        return ram
    if sysname == "Windows":
        win_ram = _win32_total_ram_bytes()
        if win_ram > 0:
            ram = win_ram
        return ram

    meminfo = Path("/proc/meminfo")
    if meminfo.exists():
        try:
            for ln in meminfo.read_text(errors="replace").splitlines():
                if ln.startswith("MemTotal:"):
                    parts = ln.split()
                    if len(parts) >= 2 and parts[1].isdigit():
                        ram = int(parts[1]) * 1024
                        break
        except OSError:
            pass

    # Clamp to Linux cgroup v2 or v1 memory limit when running in a container.
    for cg_path in (
        Path("/sys/fs/cgroup/memory.max"),
        Path("/sys/fs/cgroup/memory/memory.limit_in_bytes"),
    ):
        if cg_path.exists():
            try:
                raw = cg_path.read_text(errors="replace").strip()
                if raw.isdigit():
                    lim = int(raw)
                    if 0 < lim < ram:
                        ram = lim
            except OSError:
                pass
    return ram


def sample_rss_mb(pid: int) -> float:
    if sys.platform == "win32":
        return _win32_process_rss_mb(pid, peak=False)
    try:
        out = subprocess.check_output(
            ["ps", "-o", "rss=", "-p", str(pid)], stderr=subprocess.DEVNULL
        ).decode().strip()
        if out.isdigit():
            return int(out) / 1024.0
    except Exception:
        pass
    return 0.0


def run_with_peak_rss(
    cmd: List[str],
    cwd: Optional[str] = None,
    env: Optional[Dict[str, str]] = None,
    timeout_s: float = 120.0,
) -> Tuple[int, float, bytes, str, bool]:
    """Run cmd capturing stdout/stderr and exact child peak RSS (MB) via os.wait4 (POSIX) or GetProcessMemoryInfo (Windows).

    Returns (returncode, peak_rss_mb, stdout_bytes, stderr_text, timed_out).
    Ensures child process is killed and reaped on timeout or KeyboardInterrupt.
    """
    stdout_chunks: List[bytes] = []
    stderr_chunks: List[bytes] = []
    proc = subprocess.Popen(
        cmd,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    timed_out = False
    peak_rss_mb = -1.0
    rc = -1

    def _drain(stream, bucket):
        try:
            data = stream.read()
            if data:
                bucket.append(data)
        finally:
            try:
                stream.close()
            except Exception:
                pass

    t_out = threading.Thread(target=_drain, args=(proc.stdout, stdout_chunks), daemon=True)
    t_err = threading.Thread(target=_drain, args=(proc.stderr, stderr_chunks), daemon=True)
    t_out.start()
    t_err.start()

    deadline = time.monotonic() + timeout_s
    try:
        if hasattr(os, "wait4"):
            while True:
                wpid, status, ru = os.wait4(proc.pid, os.WNOHANG)
                if wpid == proc.pid:
                    if os.WIFEXITED(status):
                        rc = os.WEXITSTATUS(status)
                    elif os.WIFSIGNALED(status):
                        rc = -os.WTERMSIG(status)
                    else:
                        rc = -1
                    proc.returncode = rc
                    if ru.ru_maxrss > 0:
                        if sys.platform == "darwin":
                            peak_rss_mb = ru.ru_maxrss / (1024.0 * 1024.0)
                        else:
                            peak_rss_mb = ru.ru_maxrss / 1024.0
                    break
                if time.monotonic() >= deadline:
                    timed_out = True
                    try:
                        os.kill(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    try:
                        _, status, ru = os.wait4(proc.pid, 0)
                        if ru.ru_maxrss > 0:
                            peak_rss_mb = (
                                ru.ru_maxrss / (1024.0 * 1024.0)
                                if sys.platform == "darwin"
                                else ru.ru_maxrss / 1024.0
                            )
                    except ChildProcessError:
                        pass
                    rc = -124
                    proc.returncode = rc
                    break
                time.sleep(0.005)
        else:
            try:
                rc = proc.wait(timeout=timeout_s)
            except subprocess.TimeoutExpired:
                timed_out = True
                proc.kill()
                proc.wait()
                rc = -124
            if sys.platform == "win32":
                win_peak = _win32_process_rss_mb(
                    proc.pid, peak=True, handle=int(getattr(proc, "_handle", 0) or 0)
                )
                if win_peak > 0.0:
                    peak_rss_mb = win_peak
    except BaseException:
        if proc.poll() is None:
            try:
                proc.kill()
            except OSError:
                pass
            try:
                proc.wait(timeout=5)
            except Exception:
                pass
        raise
    finally:
        t_out.join(timeout=5.0)
        t_err.join(timeout=5.0)

    return (
        rc,
        peak_rss_mb,
        b"".join(stdout_chunks),
        b"".join(stderr_chunks).decode("utf-8", "replace"),
        timed_out,
    )


def parse_gc_stats_csv(path: Path, gc: str) -> Dict[str, Any]:
    """Parse raw GC_STATS_FILE CSV accurately for both Helix and Commix.

    - Helix format: `stw_pause,<phase>,<start_ns>,<ttsp_ns>,<work_ns>,<time_ns>`
      Only `full_stw` increments `full_stw_count`. Never silently drops large
      non-negative pauses (so pathological pauses cannot false-PASS red lines).
    - Commix format: `event_type,gc_thread,start_ns,time_ns`
      Strictly filters STW cycle phases (`stop_mutators`, `wait_sweep`, `mark`,
      `nullify`) to `gc_thread == "-1"` so concurrent background worker rows
      never inflate STW totals.
    """
    out: Dict[str, Any] = {
        "gc": gc,
        "exists": path.exists(),
        "phases": {},
        "concurrent_phases": {},
        "crdt_cnt": 0,
        "crdt_total_ms": 0.0,
        "crdt_max_ms": 0.0,
        "max_stw_ms": 0.0,
        "max_work_ms": 0.0,
        "max_ttsp_ms": 0.0,
        "max_non_full_stw_ms": 0.0,
        "max_non_full_work_ms": 0.0,
        "max_non_full_ttsp_ms": 0.0,
        "p99_stw_ms": 0.0,
        "total_stw_ms": 0.0,
        "stw_events": 0,
        "full_stw_count": 0,
        "young_cnt": 0,
        "young_max_ms": 0.0,
        "mark_cnt": 0,
        "mark_max_ms": 0.0,
        "grp_cnt": 0,
        "grp_max_ms": 0.0,
        "full_max_ms": 0.0,
        "satb_fallbacks": 0,
        "yc_count": 0,
        "total_promoted_bytes": 0,
        "total_promoted_mb": 0.0,
        "malformed_rows": 0,
        "top_pauses": [],
    }
    if not path.exists():
        return out

    if gc == "helix":
        phase_total: Dict[str, List[float]] = defaultdict(list)
        phase_work: Dict[str, List[float]] = defaultdict(list)
        phase_ttsp: Dict[str, List[float]] = defaultdict(list)
        conc_total: Dict[str, List[float]] = defaultdict(list)
        conc_work: Dict[str, List[float]] = defaultdict(list)
        top_events: List[Tuple[float, float, float, str]] = []
        satb_fallback_rows = 0
        summary_yc_count = 0
        summary_promoted_bytes = 0
        summary_satb_fallbacks = 0
        crdt_cycles = 0
        crdt_active_sum = 0
        crdt_12_sum = 0
        crdt_ovf_sum = 0
        with path.open("r", errors="replace") as f:
            for row in csv.reader(f):
                if not row:
                    continue
                ev_type = row[0].strip()
                if ev_type not in (
                    "stw_pause",
                    "concurrent_phase",
                    "satb_fallback",
                    "gc_summary",
                    "alloc_stall",
                    "crdt_stats",
                ):
                    continue
                if len(row) < 6:
                    out["malformed_rows"] += 1
                    continue
                phase = row[1].strip()
                try:
                    ttsp_ns = int(row[3].strip())
                    work_ns = int(row[4].strip())
                    tot_ns = int(row[5].strip())
                except ValueError:
                    out["malformed_rows"] += 1
                    continue
                if tot_ns < 0 or work_ns < 0 or ttsp_ns < 0:
                    out["malformed_rows"] += 1
                    continue
                if ev_type == "satb_fallback":
                    satb_fallback_rows += 1
                    continue
                if ev_type == "gc_summary":
                    if phase == "young_gc":
                        summary_yc_count = max(summary_yc_count, ttsp_ns)
                        summary_promoted_bytes = max(
                            summary_promoted_bytes, work_ns
                        )
                        summary_satb_fallbacks = max(
                            summary_satb_fallbacks, tot_ns
                        )
                    continue
                if ev_type == "alloc_stall":
                    continue
                if ev_type == "crdt_stats":
                    crdt_cycles += 1
                    crdt_active_sum += ttsp_ns
                    crdt_12_sum += work_ns
                    crdt_ovf_sum += tot_ns
                    continue
                if ev_type == "concurrent_phase":
                    conc_work[phase].append(work_ns / 1e6)
                    conc_total[phase].append(tot_ns / 1e6)
                    continue
                ttsp_ms = ttsp_ns / 1e6
                work_ms = work_ns / 1e6
                tot_ms = tot_ns / 1e6
                phase_ttsp[phase].append(ttsp_ms)
                phase_work[phase].append(work_ms)
                phase_total[phase].append(tot_ms)
                top_events.append((tot_ms, work_ms, ttsp_ms, phase))

        all_tot: List[float] = []
        all_wrk: List[float] = []
        all_ttsp: List[float] = []
        nf_tot: List[float] = []
        nf_wrk: List[float] = []
        nf_ttsp: List[float] = []
        for p_name in sorted(phase_total.keys()):
            tvals = phase_total[p_name]
            wvals = phase_work[p_name]
            ttvals = phase_ttsp[p_name]
            out["phases"][p_name] = {
                "count": len(tvals),
                "total_ms": round(sum(tvals), 3),
                "p99_ms": round(pct(tvals, 0.99), 3),
                "max_ms": round(max(tvals), 3),
                "work_p99_ms": round(pct(wvals, 0.99), 3),
                "work_max_ms": round(max(wvals), 3),
                "ttsp_max_ms": round(max(ttvals), 3),
            }
            all_tot.extend(tvals)
            all_wrk.extend(wvals)
            all_ttsp.extend(ttvals)
            if p_name != "full_stw":
                nf_tot.extend(tvals)
                nf_wrk.extend(wvals)
                nf_ttsp.extend(ttvals)

        top_events.sort(reverse=True)
        out["stw_events"] = len(all_tot)
        out["total_stw_ms"] = round(sum(all_tot), 3)
        out["p99_stw_ms"] = round(pct(all_tot, 0.99), 3) if all_tot else 0.0
        out["max_stw_ms"] = round(max(all_tot), 3) if all_tot else 0.0
        out["max_work_ms"] = round(max(all_wrk), 3) if all_wrk else 0.0
        out["max_ttsp_ms"] = round(max(all_ttsp), 3) if all_ttsp else 0.0
        out["max_non_full_stw_ms"] = round(max(nf_tot), 3) if nf_tot else 0.0
        out["max_non_full_work_ms"] = round(max(nf_wrk), 3) if nf_wrk else 0.0
        out["max_non_full_ttsp_ms"] = round(max(nf_ttsp), 3) if nf_ttsp else 0.0
        y_vals = phase_total.get("young_stw", [])
        m_vals = phase_total.get("old_mark_stw", [])
        g_vals = phase_total.get("old_group_stw", [])
        f_vals = phase_total.get("full_stw", [])
        out["young_cnt"] = len(y_vals)
        out["young_max_ms"] = round(max(y_vals), 3) if y_vals else 0.0
        out["mark_cnt"] = len(m_vals)
        out["mark_max_ms"] = round(max(m_vals), 3) if m_vals else 0.0
        out["grp_cnt"] = len(g_vals)
        out["grp_max_ms"] = round(max(g_vals), 3) if g_vals else 0.0
        out["full_stw_count"] = len(f_vals)
        out["full_max_ms"] = round(max(f_vals), 3) if f_vals else 0.0
        out["satb_fallbacks"] = max(satb_fallback_rows, summary_satb_fallbacks)
        out["yc_count"] = summary_yc_count
        out["total_promoted_bytes"] = summary_promoted_bytes
        out["total_promoted_mb"] = round(
            summary_promoted_bytes / (1024.0 * 1024.0), 3
        )
        out["concurrent_phases"] = {}
        for cp_name in sorted(conc_total.keys()):
            ctvals = conc_total[cp_name]
            cwvals = conc_work[cp_name]
            out["concurrent_phases"][cp_name] = {
                "count": len(ctvals),
                "total_ms": round(sum(ctvals), 3),
                "p99_ms": round(pct(ctvals, 0.99), 3),
                "max_ms": round(max(ctvals), 3),
                "work_max_ms": round(max(cwvals), 3),
            }
        crdt_vals = conc_total.get("old_crdt", [])
        out["crdt_cnt"] = len(crdt_vals)
        out["crdt_total_ms"] = round(sum(crdt_vals), 3) if crdt_vals else 0.0
        out["crdt_max_ms"] = round(max(crdt_vals), 3) if crdt_vals else 0.0
        if crdt_cycles > 0:
            crdt_dirty_sum = crdt_12_sum + crdt_ovf_sum
            crdt_zero_sum = max(0, crdt_active_sum - crdt_dirty_sum)
            out["crdt_stats"] = {
                "cycles": crdt_cycles,
                "active_cards": crdt_active_sum,
                "zero_cards": crdt_zero_sum,
                "c1_2_cards": crdt_12_sum,
                "overflow_cards": crdt_ovf_sum,
                "overflow_rate_pct": round(
                    100.0 * crdt_ovf_sum / crdt_dirty_sum, 2
                )
                if crdt_dirty_sum > 0
                else 0.0,
            }
        out["top_pauses"] = [
            {
                "total_ms": round(t, 3),
                "work_ms": round(w, 3),
                "ttsp_ms": round(tt, 3),
                "phase": ph,
            }
            for t, w, tt, ph in top_events[:5]
        ]
    else:
        # Commix CSV: event_type,gc_thread,start_ns,time_ns
        # STW cycle strictly runs on gc_thread == -1:
        #   stop_mutators -> wait_sweep -> mark -> (optional) nullify
        ev_vals: Dict[str, List[float]] = defaultdict(list)
        cycle_stw_ms: List[float] = []
        cycle_work_ms: List[float] = []
        cycle_ttsp_ms: List[float] = []
        cur_stw = 0.0
        cur_work = 0.0
        cur_ttsp = 0.0
        in_cycle = False
        with path.open("r", errors="replace") as f:
            for row in csv.reader(f):
                if not row or row[0].strip() == "event_type":
                    continue
                if len(row) < 4:
                    out["malformed_rows"] += 1
                    continue
                ev = row[0].strip()
                gc_thread = row[1].strip()
                try:
                    t_ns = int(row[3].strip())
                except ValueError:
                    out["malformed_rows"] += 1
                    continue
                if t_ns < 0 or t_ns > 3_600_000_000_000:
                    # Commix Stats.c can emit raw monotonic_ns (~1.4e14) on
                    # unclosed crash/exit rows when start_ns was zeroed.
                    out["malformed_rows"] += 1
                    continue
                t_ms = t_ns / 1e6
                if gc_thread == "-1":
                    ev_vals[ev].append(t_ms)
                    if ev == "stop_mutators":
                        if in_cycle:
                            cycle_stw_ms.append(cur_stw)
                            cycle_work_ms.append(cur_work)
                            cycle_ttsp_ms.append(cur_ttsp)
                        cur_stw = t_ms
                        cur_work = 0.0
                        cur_ttsp = t_ms
                        in_cycle = True
                    elif ev in ("wait_sweep", "mark", "nullify"):
                        cur_stw += t_ms
                        cur_work += t_ms
                        in_cycle = True
                elif ev in ("sweep", "collection"):
                    ev_vals[ev].append(t_ms)
        if in_cycle:
            cycle_stw_ms.append(cur_stw)
            cycle_work_ms.append(cur_work)
            cycle_ttsp_ms.append(cur_ttsp)

        for ev in ("stop_mutators", "wait_sweep", "mark", "nullify", "sweep", "collection"):
            vals = ev_vals.get(ev, [])
            if vals:
                out["phases"][ev] = {
                    "count": len(vals),
                    "total_ms": round(sum(vals), 3),
                    "p99_ms": round(pct(vals, 0.99), 3),
                    "max_ms": round(max(vals), 3),
                }
        if cycle_stw_ms:
            out["phases"]["commix_stw_cycle"] = {
                "count": len(cycle_stw_ms),
                "total_ms": round(sum(cycle_stw_ms), 3),
                "p99_ms": round(pct(cycle_stw_ms, 0.99), 3),
                "max_ms": round(max(cycle_stw_ms), 3),
            }
        out["stw_events"] = len(cycle_stw_ms)
        out["total_stw_ms"] = round(sum(cycle_stw_ms), 3)
        out["p99_stw_ms"] = round(pct(cycle_stw_ms, 0.99), 3) if cycle_stw_ms else 0.0
        out["max_stw_ms"] = round(max(cycle_stw_ms), 3) if cycle_stw_ms else 0.0
        out["max_work_ms"] = round(max(cycle_work_ms), 3) if cycle_work_ms else 0.0
        out["max_ttsp_ms"] = round(max(cycle_ttsp_ms), 3) if cycle_ttsp_ms else 0.0
        top_c = sorted(zip(cycle_stw_ms, cycle_work_ms, cycle_ttsp_ms), reverse=True)[:5]
        out["top_pauses"] = [
            {
                "total_ms": round(t, 3),
                "work_ms": round(w, 3),
                "ttsp_ms": round(tt, 3),
                "phase": "commix_stw_cycle",
            }
            for t, w, tt in top_c
        ]
    return out


_PARALLEL_SKEW_RE = re.compile(
    r"Helix GC:\s+(\S+)\s+parallel skew detected\s*\(([^)]*)\)"
)
_CARD_SCAN_SKEW_RE = re.compile(
    r"Helix GC:\s+Young card-scan work skew detected\s*\(([^)]*)\)"
)
_SKEW_IF_RE = re.compile(r"\b(?:workIF|bytesIF|IF)=([0-9]+(?:\.[0-9]+)?)")
_SKEW_CARDS_RE = re.compile(r"\bmaxWorkerCards=(\d+)")


def parse_helix_skew_warnings(stderr_txt: str) -> Dict[str, Any]:
    """Parse both parallel-task and Young card-scan work skew warnings emitted by HelixWorkers.c."""
    parallel_cnt = 0
    card_scan_cnt = 0
    max_if = 0.0
    max_worker_cards = 0
    samples: List[str] = []

    for raw_ln in stderr_txt.splitlines():
        par_matches = list(_PARALLEL_SKEW_RE.finditer(raw_ln))
        card_matches = list(_CARD_SCAN_SKEW_RE.finditer(raw_ln))
        if not par_matches and not card_matches:
            continue
        parallel_cnt += len(par_matches)
        card_scan_cnt += len(card_matches)
        for m_par in par_matches:
            for fm in _SKEW_IF_RE.finditer(m_par.group(2)):
                try:
                    val = float(fm.group(1))
                    if math.isfinite(val) and val > max_if:
                        max_if = val
                except ValueError:
                    pass
        for m_card in card_matches:
            body = m_card.group(1)
            for fm in _SKEW_IF_RE.finditer(body):
                try:
                    val = float(fm.group(1))
                    if math.isfinite(val) and val > max_if:
                        max_if = val
                except ValueError:
                    pass
            cm = _SKEW_CARDS_RE.search(body)
            if cm:
                try:
                    max_worker_cards = max(max_worker_cards, int(cm.group(1)))
                except ValueError:
                    pass
        if len(samples) < 10:
            samples.append(raw_ln.strip())

    return {
        "total": parallel_cnt + card_scan_cnt,
        "parallel_count": parallel_cnt,
        "card_scan_count": card_scan_cnt,
        "max_if": round(max_if, 3),
        "max_worker_cards": max_worker_cards,
        "samples": samples,
    }


_FOOTPRINT_BYTE_FIELD_RE = re.compile(r"\b([A-Za-z][A-Za-z0-9_]*)=(\d+)\s+B\b")


def parse_helix_memory_summary(stderr_txt: str) -> Optional[Dict[str, Any]]:
    """Parse the last `[Helix Memory Footprint]` block emitted by HelixFootprint.c."""
    lines = stderr_txt.splitlines()
    last_hdr = -1
    for i, ln in enumerate(lines):
        if "[Helix Memory Footprint]" in ln:
            last_hdr = i
    if last_hdr < 0:
        return None

    parsed: Dict[str, Any] = {}
    for ln in lines[last_hdr + 1 : last_hdr + 12]:
        s = ln.strip()
        if not s or ":" not in s:
            if parsed:
                break
            continue
        sec, body = s.split(":", 1)
        sec_k = sec.strip()
        if sec_k == "Heap":
            kv = {k: int(v) for k, v in _FOOTPRINT_BYTE_FIELD_RE.findall(body)}
            for src_k, dst_k in (
                ("reserved", "heap_reserved_bytes"),
                ("committed", "heap_committed_bytes"),
                ("used", "heap_used_bytes"),
            ):
                if src_k in kv:
                    parsed[dst_k] = kv[src_k]
        elif sec_k == "Heap Free":
            kv = {k: int(v) for k, v in _FOOTPRINT_BYTE_FIELD_RE.findall(body)}
            for src_k, dst_k in (
                ("dirty", "heap_free_dirty_bytes"),
                ("muzzy", "heap_free_muzzy_bytes"),
                ("clean", "heap_free_clean_bytes"),
            ):
                if src_k in kv:
                    parsed[dst_k] = kv[src_k]
        elif sec_k == "Metadata":
            kv = {k: int(v) for k, v in _FOOTPRINT_BYTE_FIELD_RE.findall(body)}
            for src_k, dst_k in (
                ("total", "meta_total_bytes"),
                ("regions", "meta_regions_bytes"),
                ("cards", "meta_cards_bytes"),
                ("bitmaps", "meta_bitmaps_bytes"),
                ("rsets", "meta_rsets_bytes"),
                ("other", "meta_other_bytes"),
            ):
                if src_k in kv:
                    parsed[dst_k] = kv[src_k]
        elif sec_k == "GC Buffers":
            # Line carries two `peak=` fields: `runtime=... (peak=...) diagnostics=... (peak=...)`.
            m_rt = re.search(
                r"\bruntime=(\d+)\s+B(?:\s*\([^)]*\))?\s*\(peak=(\d+)\s+B",
                body,
            )
            if m_rt:
                parsed["runtime_buffers_bytes"] = int(m_rt.group(1))
                parsed["runtime_buffers_peak_bytes"] = int(m_rt.group(2))
            m_dg = re.search(
                r"\bdiagnostics=(\d+)\s+B(?:\s*\([^)]*\))?\s*\(peak=(\d+)\s+B",
                body,
            )
            if m_dg:
                parsed["diagnostics_buffers_bytes"] = int(m_dg.group(1))
                parsed["diagnostics_buffers_peak_bytes"] = int(m_dg.group(2))
        elif sec_k == "Zones/Libc":
            kv = {k: int(v) for k, v in _FOOTPRINT_BYTE_FIELD_RE.findall(body)}
            for src_k, dst_k in (
                ("claimed", "zone_claimed_bytes"),
                ("reserved", "zone_reserved_bytes"),
                ("libcUsed", "libc_used_bytes"),
                ("libcCommitted", "libc_committed_bytes"),
            ):
                if src_k in kv:
                    parsed[dst_k] = kv[src_k]
            m_z = re.search(r"\bzones=(\d+)\b", body)
            if m_z:
                parsed["zone_count"] = int(m_z.group(1))
        elif sec_k == "Process OS":
            kv = {k: int(v) for k, v in _FOOTPRINT_BYTE_FIELD_RE.findall(body)}
            for src_k, dst_k in (
                ("rss", "process_rss_bytes"),
                ("peakRss", "process_peak_rss_bytes"),
                ("threadStacks", "thread_stacks_bytes"),
                ("otherNative", "other_native_bytes"),
            ):
                if src_k in kv:
                    parsed[dst_k] = kv[src_k]
        else:
            if parsed:
                break
    return parsed if parsed else None


def _parse_wrk_latency_ms(tok: str) -> float:
    s = tok.strip()
    m = re.match(r"^([0-9]+(?:\.[0-9]+)?)(us|ms|s|m|h)$", s, re.IGNORECASE)
    if not m:
        return 0.0
    val = float(m.group(1))
    unit = m.group(2).lower()
    if unit == "us":
        return val / 1000.0
    if unit == "ms":
        return val
    if unit == "s":
        return val * 1000.0
    if unit == "m":
        return val * 60_000.0
    return val * 3_600_000.0


def parse_wrk_output(raw_txt: str) -> Dict[str, Any]:
    """Parse `wrk --latency` stdout into `{rps, requests, p99_ms, avg_ms, max_ms, errors}`."""
    rps = 0.0
    requests = 0
    p99_ms = 0.0
    avg_ms = 0.0
    max_ms = 0.0
    errors = 0

    m_rps = re.search(
        r"Requests/sec:\s*([0-9]+(?:\.[0-9]+)?)([kKmM]?)", raw_txt
    )
    if m_rps:
        val = float(m_rps.group(1))
        suf = m_rps.group(2).lower()
        if suf == "k":
            val *= 1_000.0
        elif suf == "m":
            val *= 1_000_000.0
        rps = val

    m_req = re.search(r"(\d+)\s+requests\s+in\s+", raw_txt)
    if m_req:
        requests = int(m_req.group(1))

    m_lat = re.search(
        r"^\s*Latency\s+(\S+)\s+\S+\s+(\S+)\s+", raw_txt, re.MULTILINE
    )
    if m_lat:
        avg_ms = _parse_wrk_latency_ms(m_lat.group(1))
        max_ms = _parse_wrk_latency_ms(m_lat.group(2))

    m_p99 = re.search(r"^\s*99(?:\.0+)?%\s+(\S+)\s*$", raw_txt, re.MULTILINE)
    if m_p99:
        p99_ms = _parse_wrk_latency_ms(m_p99.group(1))

    m_sock = re.search(
        r"Socket errors:\s*connect\s+(\d+),\s*read\s+(\d+),\s*write\s+(\d+),\s*timeout\s+(\d+)",
        raw_txt,
    )
    if m_sock:
        errors += sum(int(m_sock.group(i)) for i in range(1, 5))

    m_non2 = re.search(r"Non-2xx or 3xx responses:\s*(\d+)", raw_txt)
    if m_non2:
        errors += int(m_non2.group(1))

    return {
        "parsed": bool(m_rps),
        "rps": int(round(rps)),
        "rps_exact": round(rps, 2),
        "requests": requests,
        "avg_ms": round(avg_ms, 3),
        "p99_ms": round(p99_ms, 3),
        "max_ms": round(max_ms, 3),
        "errors": errors,
    }
