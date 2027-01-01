#!/usr/bin/env python3
"""
Helix GC Layer 5 Quantitative Pacing & Grouping Gate:
Discrete-Event Fluid Simulator + Hypothesis Adversarial Phase-Transition Fuzzer.

Models Helix GC's multi-cycle adaptive feedback loops 1-to-1 with C source:
  - HelixHeap_MinFreeReserveForCommitted         (HelixHeap.h:660)
  - HelixHeap_MinFreeReserveRegions              (HelixHeap.h:671)
  - HelixHeap_HasUsableRecycledGapHeadroom       (HelixHeap.h:762)
  - helix_shouldTriggerYoungGC                   (HelixYoungGC.c:1590)
  - Dynamic Tenuring Threshold (age 1..8)        (HelixYoungGC.c:1468)
  - Survival EWMA / Peak + Young GC duration     (HelixYoungGC.c:1405)
  - HelixCollector_ComputeBaseOldTriggerRegions  (HelixOldEvac.c:645)
  - helix_updateOldTriggerAfterMajorGC           (HelixOldEvac.c:684)
  - HelixGrouping_EstimateFreeSpace              (HelixGrouping.c:69)
  - HelixGrouping_ConstructGroups                (HelixGrouping.c:96)
  - Pin-aware Full STW sweep budget & gaps       (HelixCollector.c:1861)

Three verification gates:
  Gate A — Self-Test (8 Broken-Policy Regression Proofs):
    Confirms the simulator + assertions catch broken pacing/grouping/climber policies:
      1. Disabled proactive headroom / lead-time pacing -> Full STW / emergency pin collapse
      2. Disabled recycledGapMisses < 4 escape -> permanent proactive suppression livelock
      3. Legacy hardcoded HELIX_MIN_FREE_RESERVE_REGIONS cap -> hysteresisFloor overshoot
      4. Disabled recycled-gap proactive suppression -> proactive_gc_wasted_gaps > 0 thrashing
      5. Legacy yCount == 0 committed denominator -> emergency-floor & partial-CSet truncation
      6. Disabled mortality-aware cohort retention -> 4x Survivor copying amplification on 12G cache
      7. Legacy uncapped-final-group + fixed-groupSize bimodal grouping -> Group 31 > 256 MiB blowout & under-selection
      8. Naive no-rollback climber vs WindowClimber anchor rollback & 3-phase convergence

  Gate B — 7 Adversarial Production Multi-Cycle DES Scenarios (8M .. 128G) + Scenario 8 WindowClimber:
    Simulates concurrent Young + Old GC cycles with real per-phase/per-group DES
    time progression across survival jumps (5% -> 75%), 16-32 MB Humongous bursts
    mid-Old-Phase-4 (with verified concurrent YGC & Humongous overlap), 128 GB /
    64-core Pekko Actor tenuring (2 -> 8 -> 2), 16 GB high-promotion Old
    fragmentation, 8 MB tight VT pin-rescue recycled gaps + real 4-miss Humongous
    escape, 64 GB oscillating sawtooth phase shifts, 16 GB tight multi-group
    Hand-Over-Hand expansion (4..32 groups), and Scenario 8 WindowClimber
    multi-phase convergence, gentle sub-shift PROBE escape, & clamp walls.

  Gate C — Hypothesis RuleBasedStateMachine Adversarial Phase-Transition Fuzzer:
    Explores randomized multi-step allocation bursts (scaled to heap size),
    survival jumps, Humongous injections, Old death waves, and pin-rescue
    recycled-gap cycles across 32 MB .. 128 GB heaps (including fixed-cap large
    heaps), asserting universal pacing/grouping/tenuring invariants and
    non-vacuous coverage telemetry.
"""

from __future__ import annotations

import contextlib
import ctypes
import io
import multiprocessing
import os
import platform
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import traceback
from dataclasses import dataclass, field
from typing import Dict, List, Optional, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if not __debug__:
    print(
        "ERROR: check-helix-pacing.py requires Python assertions enabled "
        "(__debug__ == True; do not pass -O or PYTHONOPTIMIZE).",
        file=sys.stderr,
    )
    sys.exit(2)
# Unconditionally pin Hypothesis storage strictly inside target/Debug/ (never pollute repo root).
os.environ["HYPOTHESIS_STORAGE_DIRECTORY"] = os.path.join(
    REPO_ROOT, "target", "Debug", "formal-runs", "hypothesis"
)

try:
    from hypothesis import HealthCheck, Verbosity, given, settings  # type: ignore
    from hypothesis import strategies as st  # type: ignore
    from hypothesis.stateful import (  # type: ignore
        RuleBasedStateMachine,
        initialize,
        invariant,
        rule,
        run_state_machine_as_test,
    )
except ImportError:
    venv_dir = os.path.join(REPO_ROOT, "target", "Debug", "formal-tools", "z3-venv")
    venv_py = os.path.join(venv_dir, "bin", "python")
    if (
        os.path.exists(venv_py)
        and os.environ.get("_HELIX_PACING_REEXEC") != "1"
        and os.path.realpath(sys.prefix) != os.path.realpath(venv_dir)
    ):
        os.environ["_HELIX_PACING_REEXEC"] = "1"
        os.execv(venv_py, [venv_py] + sys.argv)
    print(
        "ERROR: Python hypothesis not found. Install into target/Debug/formal-tools/z3-venv:\n"
        "  target/Debug/formal-tools/z3-venv/bin/pip install hypothesis",
        file=sys.stderr,
    )
    sys.exit(1)


# =============================================================================
# Exact C Constants (HelixConstants.h; miss threshold is literal 4U in HelixHeap.h:768)
# =============================================================================
HELIX_MAX_GROUPS = 32
HELIX_OLD_GROUP_MAX_LIVE_BYTES = 256 << 20
HELIX_DEFAULT_LIVE_THRESHOLD = 0.85
HELIX_DEFAULT_YOUNG_RATIO = 0.85
HELIX_DEFAULT_OLD_TRIGGER_RATIO = 0.65
HELIX_DEFAULT_YOUNG_TRIGGER_RATIO = 0.25
HELIX_DEFAULT_MIN_YOUNG_RATIO = 0.25
HELIX_DEFAULT_MAX_YOUNG_RATIO = 0.50
HELIX_PROMOTION_AGE = 2
HELIX_MIN_PROMOTION_AGE = 1
HELIX_MAX_PROMOTION_AGE = 8
HELIX_MIN_FREE_RESERVE_REGIONS = 2
HELIX_UNFIT_MISS_THRESHOLD = 4  # literal 4U in HelixHeap.h:768

HELIX_CLIMBER_MAX_OFFSET_PERMILLE = 150
HELIX_CLIMBER_INIT_STEP_PERMILLE = 30
HELIX_CLIMBER_MIN_STEP_PERMILLE = 10
HELIX_CLIMBER_MAX_STEP_PERMILLE = 50
HELIX_CLIMBER_PROBE_STEP_PERMILLE = 15
HELIX_CLIMBER_DEADBAND_PERMILLE = 15
HELIX_CLIMBER_PROBE_INTERVAL = 8

HELIX_CLIMBER_STATE_CLIMB = 0
HELIX_CLIMBER_STATE_PROBE = 1
HELIX_CLIMBER_STATE_AUDIT = 2

HELIX_CLIMBER_DIR_SHRINK = 0
HELIX_CLIMBER_DIR_GROW = 1

HELIX_ESCALATE_STALL_NORMAL = 0
HELIX_ESCALATE_STALL_FORCE_OLD = 1
HELIX_ESCALATE_FULL_STW = 2


# =============================================================================
# Zero-Drift Compiled Production C Backend (`HelixPolicy.c` + `HelixGrouping.c`)
# =============================================================================
class _HelixYoungTriggerInputC(ctypes.Structure):
    _fields_ = [
        ("committed", ctypes.c_uint32),
        ("maxRegions", ctypes.c_uint32),
        ("minRegions", ctypes.c_uint32),
        ("regionShift", ctypes.c_uint32),
        ("regionSize", ctypes.c_size_t),
        ("heapMaxBytes", ctypes.c_size_t),
        ("youngR", ctypes.c_uint32),
        ("freeR", ctypes.c_uint32),
        ("pinnedYoung", ctypes.c_uint32),
        ("consecutiveYoungSkips", ctypes.c_uint32),
        ("youngGcCount", ctypes.c_uint64),
        ("youngSurvivalPermille", ctypes.c_uint32),
        ("youngSurvivalPeakPermille", ctypes.c_uint32),
        ("estimatedYoungGcNs", ctypes.c_uint64),
        ("maxRecentYoungGcNs", ctypes.c_uint64),
        ("youngAllocRateBps", ctypes.c_uint64),
        ("youngTriggerRatio", ctypes.c_double),
        ("minYoungRatio", ctypes.c_double),
        ("maxYoungRatio", ctypes.c_double),
        ("youngTriggerExplicit", ctypes.c_uint8),
        ("maxYoungRatioExplicit", ctypes.c_uint8),
        ("oldGcActive", ctypes.c_uint8),
        ("hasUsableRecycledGaps", ctypes.c_uint8),
        ("stressEvacEnabled", ctypes.c_uint8),
        ("maxYoungCapRegions", ctypes.c_uint32),
        ("softMaxCeiling", ctypes.c_uint32),
        ("climberOffsetPermille", ctypes.c_int32),
    ]


class _HelixYoungBudgetInputC(ctypes.Structure):
    _fields_ = [
        ("committed", ctypes.c_uint32),
        ("freeNow", ctypes.c_uint32),
        ("growableR", ctypes.c_uint32),
        ("reserveR", ctypes.c_uint32),
        ("youngSurvivalPermille", ctypes.c_uint32),
        ("youngSurvivalPeakPermille", ctypes.c_uint32),
        ("youngGcCount", ctypes.c_uint64),
        ("normalWorkers", ctypes.c_uint32),
        ("maxPromotionAge", ctypes.c_uint8),
    ]


class _HelixYoungBudgetOutputC(ctypes.Structure):
    _fields_ = [
        ("maxYoungCSet", ctypes.c_uint32),
        ("estSurv", ctypes.c_double),
        ("toSpaceBudgetCap", ctypes.c_uint32),
    ]


class _HelixOldTriggerInputC(ctypes.Structure):
    _fields_ = [
        ("committed", ctypes.c_uint32),
        ("maxRegions", ctypes.c_uint32),
        ("regionSize", ctypes.c_size_t),
        ("completedOld", ctypes.c_uint64),
        ("oldTriggerRatio", ctypes.c_double),
        ("promotionRateBps", ctypes.c_uint64),
        ("youngAllocRateBps", ctypes.c_uint64),
        ("youngSurvivalPermille", ctypes.c_uint32),
        ("estimatedOldGcNs", ctypes.c_uint64),
        ("softMaxCeiling", ctypes.c_uint32),
    ]


class _HelixTenuringInputC(ctypes.Structure):
    _fields_ = [
        ("committedEnd", ctypes.c_uint32),
        ("regionSize", ctypes.c_size_t),
        ("nonOldRegions", ctypes.c_uint32),
        ("maxPromotionAge", ctypes.c_uint8),
        ("curThreshold", ctypes.c_uint8),
        ("partialYoungCSet", ctypes.c_uint8),
        ("hadFallbackPromo", ctypes.c_uint8),
        ("emergencyPinnedYoung", ctypes.c_uint32),
        ("csetSurvInputBytes", ctypes.c_size_t),
        ("promotedBytes", ctypes.c_size_t),
        ("youngSurvivalPermille", ctypes.c_uint32),
        ("survAgeBytes", ctypes.c_size_t * (HELIX_MAX_PROMOTION_AGE + 1)),
        ("unpinnedSurvAgeBytes", ctypes.c_size_t * (HELIX_MAX_PROMOTION_AGE + 1)),
        ("survAgeRegions", ctypes.c_uint32 * (HELIX_MAX_PROMOTION_AGE + 1)),
    ]


class _HelixWindowClimberC(ctypes.Structure):
    _fields_ = [
        ("offsetPermille", ctypes.c_int32),
        ("stepPermille", ctypes.c_int32),
        ("anchorOffsetPermille", ctypes.c_int32),
        ("anchorScorePermille", ctypes.c_uint32),
        ("prevScorePermille", ctypes.c_uint32),
        ("sampleCount", ctypes.c_uint32),
        ("stableCount", ctypes.c_uint32),
        ("direction", ctypes.c_uint8),
        ("state", ctypes.c_uint8),
        ("regressedSteps", ctypes.c_uint8),
        ("pad", ctypes.c_uint8),
    ]


class _HelixStallOldPreferenceInputC(ctypes.Structure):
    _fields_ = [
        ("committed", ctypes.c_uint32),
        ("maxRegions", ctypes.c_uint32),
        ("oldR", ctypes.c_uint32),
        ("evacYoungR", ctypes.c_uint32),
        ("freeR", ctypes.c_uint32),
        ("baseReserveR", ctypes.c_uint32),
        ("activeStripes", ctypes.c_uint32),
        ("minRegionsNeeded", ctypes.c_uint32),
        ("forceOld", ctypes.c_uint8),
        ("triedFreshOldThisStall", ctypes.c_uint8),
        ("repeatedZeroReclaimOld", ctypes.c_uint8),
        ("pad", ctypes.c_uint8),
    ]


class _HelixAllocEscalationInputC(ctypes.Structure):
    _fields_ = [
        ("entryOldTarget", ctypes.c_uint64),
        ("curOldGcCount", ctypes.c_uint64),
        ("stalls", ctypes.c_uint32),
        ("activeStripes", ctypes.c_uint32),
        ("oldR", ctypes.c_uint32),
        ("gcActiveOrPending", ctypes.c_uint8),
        ("forcedOldThisAlloc", ctypes.c_uint8),
        ("hasUsableRecycledGaps", ctypes.c_uint8),
        ("repeatedZeroReclaimOld", ctypes.c_uint8),
    ]


def _load_helix_policy_lib() -> Tuple[ctypes.CDLL, str]:
    nativelib_res = os.path.join(
        REPO_ROOT, "nativelib", "src", "main", "resources", "scala-native"
    )
    helix_dir = os.path.join(nativelib_res, "gc", "helix")
    out_dir = os.path.join(REPO_ROOT, "target", "Debug", "formal-runs", "policy")
    os.makedirs(out_dir, exist_ok=True)
    ext = "dylib" if platform.system() == "Darwin" else "so"
    lib_path = os.path.join(out_dir, f"libhelix_policy.{ext}")

    deps = [
        os.path.join(helix_dir, f)
        for f in (
            "HelixPolicy.h",
            "HelixPolicy.c",
            "HelixGrouping.h",
            "HelixGrouping.c",
            "HelixConstants.h",
            "HelixRegion.h",
        )
    ]
    need_build = not os.path.exists(lib_path)
    if not need_build:
        lib_mtime = os.path.getmtime(lib_path)
        need_build = any(os.path.getmtime(d) > lib_mtime for d in deps)

    if need_build:
        cc = os.environ.get("CC") or shutil.which("clang") or shutil.which("cc")
        if not cc:
            raise RuntimeError("C compiler (clang/cc) not found to build libhelix_policy")
        tmp_path = ""
        try:
            tmp_fd, tmp_path = tempfile.mkstemp(
                prefix="libhelix_policy.", suffix=f".{ext}", dir=out_dir
            )
            os.close(tmp_fd)
            cmd = [
                cc,
                "-O2",
                "-std=gnu11",
                "-shared",
                "-fPIC",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wno-unused-parameter",
                "-DSCALANATIVE_GC_HELIX",
                "-DSCALANATIVE_MULTITHREADING_ENABLED",
                "-DHELIX_FOOTPRINT_DISABLED=1",
                f"-I{helix_dir}",
                f"-I{nativelib_res}",
                f"-I{os.path.join(nativelib_res, 'gc')}",
                os.path.join(helix_dir, "HelixPolicy.c"),
                os.path.join(helix_dir, "HelixGrouping.c"),
                "-o",
                tmp_path,
            ]
            subprocess.run(cmd, check=True, env={**os.environ, "TMPDIR": out_dir})
            os.replace(tmp_path, lib_path)
        except BaseException:
            if tmp_path:
                try:
                    os.unlink(tmp_path)
                except OSError:
                    pass
            raise

    lib = ctypes.CDLL(lib_path)
    lib.HelixPolicy_MinFreeReserveForCommitted.argtypes = [
        ctypes.c_uint32,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_MinFreeReserveForCommitted.restype = ctypes.c_uint32

    lib.HelixPolicy_ChooseRegionShift.argtypes = [
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.c_size_t,
    ]
    lib.HelixPolicy_ChooseRegionShift.restype = ctypes.c_uint32

    lib.HelixPolicy_HasUsableRecycledGapHeadroom.argtypes = [
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_HasUsableRecycledGapHeadroom.restype = ctypes.c_bool

    lib.HelixPolicy_ShouldTriggerYoungGC.argtypes = [
        ctypes.POINTER(_HelixYoungTriggerInputC)
    ]
    lib.HelixPolicy_ShouldTriggerYoungGC.restype = ctypes.c_bool

    lib.HelixPolicy_ComputeYoungCSetBudget.argtypes = [
        ctypes.POINTER(_HelixYoungBudgetInputC),
        ctypes.POINTER(_HelixYoungBudgetOutputC),
    ]
    lib.HelixPolicy_ComputeYoungCSetBudget.restype = None

    lib.HelixPolicy_ComputeOldTriggerRegions.argtypes = [
        ctypes.POINTER(_HelixOldTriggerInputC)
    ]
    lib.HelixPolicy_ComputeOldTriggerRegions.restype = ctypes.c_uint32

    lib.HelixPolicy_ComputeOldHysteresisFloor.argtypes = [
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_ComputeOldHysteresisFloor.restype = ctypes.c_uint32

    lib.HelixPolicy_ComputeStarvedNurseryCap.argtypes = [
        ctypes.c_uint32,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_ComputeStarvedNurseryCap.restype = ctypes.c_uint32

    lib.HelixPolicy_ComputeMaxActiveStalls.argtypes = [
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_ComputeMaxActiveStalls.restype = ctypes.c_uint32

    lib.HelixPolicy_ShouldPreferOldOnStall.argtypes = [
        ctypes.POINTER(_HelixStallOldPreferenceInputC),
    ]
    lib.HelixPolicy_ShouldPreferOldOnStall.restype = ctypes.c_bool

    lib.HelixPolicy_ChooseAllocEscalation.argtypes = [
        ctypes.POINTER(_HelixAllocEscalationInputC)
    ]
    lib.HelixPolicy_ChooseAllocEscalation.restype = ctypes.c_int

    class _HelixPulseEnvelopeC(ctypes.Structure):
        _fields_ = [
            ("envRateBps", ctypes.c_uint64),
            ("holdTicks", ctypes.c_uint32),
            ("reserved0", ctypes.c_uint32),
        ]

    lib._HelixPulseEnvelopeC = _HelixPulseEnvelopeC
    lib.HelixPolicy_Isqrt64.argtypes = [ctypes.c_uint64]
    lib.HelixPolicy_Isqrt64.restype = ctypes.c_uint64
    lib.HelixPolicy_ActiveBurstElapsedNs.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
    ]
    lib.HelixPolicy_ActiveBurstElapsedNs.restype = ctypes.c_uint64
    lib.HelixPolicy_UpdatePulseEnvelope.argtypes = [
        ctypes.POINTER(_HelixPulseEnvelopeC),
        ctypes.c_uint64,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_UpdatePulseEnvelope.restype = None
    lib.HelixPolicy_ComputeMemBalancerBaseRegions.argtypes = [
        ctypes.c_uint32,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_ComputeMemBalancerBaseRegions.restype = ctypes.c_uint32
    lib.HelixPolicy_StepElasticSoftMaxPi.argtypes = [
        ctypes.POINTER(ctypes.c_int32),
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_StepElasticSoftMaxPi.restype = ctypes.c_uint32
    lib.HelixPolicy_ClassifyPressureZone.argtypes = [
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_ClassifyPressureZone.restype = ctypes.c_int
    lib.HelixPolicy_ComputeElasticYoungCSetCap.argtypes = [
        ctypes.c_int,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_ComputeElasticYoungCSetCap.restype = ctypes.c_uint32
    lib.HelixPolicy_ChooseElasticAllocEscalation.argtypes = [
        ctypes.POINTER(_HelixAllocEscalationInputC),
        ctypes.c_uint64,
        ctypes.c_uint64,
    ]
    lib.HelixPolicy_ChooseElasticAllocEscalation.restype = ctypes.c_int
    lib.HelixPolicy_UpdateYoungSurvivalMetricsElastic.argtypes = [
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_size_t,
        ctypes.c_uint64,
        ctypes.c_uint32,
        ctypes.c_uint64,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_uint64),
        ctypes.POINTER(ctypes.c_uint64),
    ]
    lib.HelixPolicy_UpdateYoungSurvivalMetricsElastic.restype = None
    lib.HelixPolicy_ComputeRedlinePaceSlices.argtypes = [
        ctypes.c_size_t,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_ComputeRedlinePaceSlices.restype = ctypes.c_uint32
    lib.HelixPolicy_ComputeProactiveYoungGrowStep.argtypes = [
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_size_t,
    ]
    lib.HelixPolicy_ComputeProactiveYoungGrowStep.restype = ctypes.c_uint32
    lib.HelixPolicy_ComputeProgressBudget.argtypes = [
        ctypes.c_uint32,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_ComputeProgressBudget.restype = ctypes.c_uint32

    lib.HelixPolicy_ComputeNextTenuringThreshold.argtypes = [
        ctypes.POINTER(_HelixTenuringInputC)
    ]
    lib.HelixPolicy_ComputeNextTenuringThreshold.restype = ctypes.c_uint8

    lib.HelixPolicy_ClimberInit.argtypes = [ctypes.POINTER(_HelixWindowClimberC)]
    lib.HelixPolicy_ClimberInit.restype = None

    lib.HelixPolicy_ClimberObserve.argtypes = [
        ctypes.POINTER(_HelixWindowClimberC),
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
    ]
    lib.HelixPolicy_ClimberObserve.restype = ctypes.c_int32

    lib.HelixPolicy_ApplyClimberYoungTarget.argtypes = [
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_uint32,
        ctypes.c_int32,
    ]
    lib.HelixPolicy_ApplyClimberYoungTarget.restype = ctypes.c_uint32

    lib.HelixPolicy_EstimateGroupingFreeSpace.argtypes = [
        ctypes.c_size_t,
        ctypes.c_uint32,
        ctypes.c_double,
        ctypes.c_double,
        ctypes.c_double,
    ]
    lib.HelixPolicy_EstimateGroupingFreeSpace.restype = ctypes.c_size_t

    lib.HelixPolicy_AbiStructSizes.argtypes = [
        ctypes.POINTER(ctypes.c_size_t),
        ctypes.c_size_t,
    ]
    lib.HelixPolicy_AbiStructSizes.restype = ctypes.c_size_t

    lib.HelixPolicy_ConstructGroupsFlat.argtypes = [
        ctypes.c_uint32,
        ctypes.c_size_t,
        ctypes.c_uint32,
        ctypes.c_double,
        ctypes.c_double,
        ctypes.c_double,
        ctypes.c_double,
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.POINTER(ctypes.c_size_t),
        ctypes.POINTER(ctypes.c_uint8),
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_uint32),
        ctypes.c_uint32,
        ctypes.POINTER(ctypes.c_size_t),
        ctypes.POINTER(ctypes.c_uint32),
    ]
    lib.HelixPolicy_ConstructGroupsFlat.restype = ctypes.c_uint32

    # Fail-closed ABI struct-size, field-offset & constant parity check against compiled C.
    abi_sizes = (ctypes.c_size_t * 14)()
    assert lib.HelixPolicy_AbiStructSizes(abi_sizes, 14) == 14
    expected_sizes = (
        ctypes.sizeof(_HelixYoungTriggerInputC),
        ctypes.sizeof(_HelixYoungBudgetInputC),
        ctypes.sizeof(_HelixYoungBudgetOutputC),
        ctypes.sizeof(_HelixOldTriggerInputC),
        ctypes.sizeof(_HelixTenuringInputC),
        HELIX_MAX_PROMOTION_AGE,
        HELIX_MAX_GROUPS,
        ctypes.sizeof(_HelixWindowClimberC),
        HELIX_CLIMBER_MAX_OFFSET_PERMILLE,
        HELIX_CLIMBER_DEADBAND_PERMILLE,
        HELIX_CLIMBER_PROBE_STEP_PERMILLE,
        HELIX_CLIMBER_PROBE_INTERVAL,
        ctypes.sizeof(_HelixStallOldPreferenceInputC),
        ctypes.sizeof(_HelixAllocEscalationInputC),
    )
    assert tuple(int(x) for x in abi_sizes) == expected_sizes, (
        f"HelixPolicy C/ctypes ABI mismatch: C={tuple(int(x) for x in abi_sizes)} "
        f"vs Python={expected_sizes}"
    )
    # Field-order parity round-trip for stall/escalation structs.
    abi_pref = _HelixStallOldPreferenceInputC(
        committed=512,
        maxRegions=512,
        oldR=476,
        evacYoungR=4,
        freeR=32,
        baseReserveR=32,
        activeStripes=4,
        minRegionsNeeded=1,
        forceOld=0,
        triedFreshOldThisStall=0,
        repeatedZeroReclaimOld=0,
        pad=0,
    )
    assert lib.HelixPolicy_ShouldPreferOldOnStall(ctypes.byref(abi_pref)) is True
    abi_pref.repeatedZeroReclaimOld = 1
    assert lib.HelixPolicy_ShouldPreferOldOnStall(ctypes.byref(abi_pref)) is False
    abi_esc = _HelixAllocEscalationInputC(
        entryOldTarget=10,
        curOldGcCount=9,
        stalls=2,
        activeStripes=4,
        oldR=476,
        gcActiveOrPending=0,
        forcedOldThisAlloc=0,
        hasUsableRecycledGaps=0,
        repeatedZeroReclaimOld=0,
    )
    assert (
        lib.HelixPolicy_ChooseAllocEscalation(ctypes.byref(abi_esc))
        == HELIX_ESCALATE_STALL_FORCE_OLD
    )
    abi_esc.forcedOldThisAlloc = 1
    assert (
        lib.HelixPolicy_ChooseAllocEscalation(ctypes.byref(abi_esc))
        == HELIX_ESCALATE_FULL_STW
    )
    # Field-order parity round-trip (guards against same-size field permutations).
    abi_c = _HelixWindowClimberC()
    lib.HelixPolicy_ClimberInit(ctypes.byref(abi_c))
    assert (
        abi_c.offsetPermille == 0
        and abi_c.stepPermille == HELIX_CLIMBER_INIT_STEP_PERMILLE
        and abi_c.anchorOffsetPermille == 0
        and abi_c.direction == HELIX_CLIMBER_DIR_GROW
        and abi_c.state == HELIX_CLIMBER_STATE_CLIMB
        and abi_c.regressedSteps == 0
        and abi_c.pad == 0
    )
    assert lib.HelixPolicy_ClimberObserve(ctypes.byref(abi_c), 50, 20, 40) == (
        HELIX_CLIMBER_INIT_STEP_PERMILLE
    )
    assert (
        abi_c.offsetPermille == HELIX_CLIMBER_INIT_STEP_PERMILLE
        and abi_c.anchorOffsetPermille == 0
        and abi_c.sampleCount == 1
        and abi_c.anchorScorePermille == 959
        and abi_c.prevScorePermille == 959
        and abi_c.stableCount == 0
    )
    assert lib.HelixPolicy_ClimberObserve(ctypes.byref(abi_c), 50, 350, 400) == 0
    assert (
        abi_c.offsetPermille == 0
        and abi_c.anchorOffsetPermille == 0
        and abi_c.prevScorePermille == 785
        and abi_c.stableCount == 0
        and abi_c.state == HELIX_CLIMBER_STATE_AUDIT
        and abi_c.direction == HELIX_CLIMBER_DIR_SHRINK
        and abi_c.regressedSteps == 1
    )
    assert lib.HelixPolicy_ChooseRegionShift(16 << 20, 16 << 20, 0) == 17
    assert lib.HelixPolicy_ChooseRegionShift(32 << 20, 32 << 20, 0) == 18
    assert lib.HelixPolicy_ChooseRegionShift(32 << 20, 16 << 30, 0) == 20
    assert lib.HelixPolicy_ChooseRegionShift(128 << 20, 16 << 30, 0) == 21
    assert lib.HelixPolicy_ChooseRegionShift(128 << 20, 32 << 30, 0) == 22
    assert lib.HelixPolicy_ChooseRegionShift(256 << 20, 64 << 30, 0) == 23
    assert lib.HelixPolicy_ChooseRegionShift(256 << 20, 128 << 30, 0) == 24
    assert lib.HelixPolicy_ChooseRegionShift(128 << 20, 1 << 40, 0) == 27
    assert lib.HelixPolicy_MinFreeReserveForCommitted(2048, 2048) == 128
    assert lib.HelixPolicy_MinFreeReserveForCommitted(1024, 2048) == 2
    return lib, lib_path


_POLICY_LIB, _POLICY_LIB_PATH = _load_helix_policy_lib()


@dataclass
class OldRegionSim:
    region_id: int
    live_bytes: int
    pinned: bool = False  # True = permanentPinCount > 0 (e.g., pinned monitors/VT stack anchors)
    age: int = 0          # region age (reset to 0 on sweep, HelixCollector.c:1437)


@dataclass
class GroupPlanSim:
    groups: List[List[OldRegionSim]] = field(default_factory=list)
    total_selected_regions: int = 0
    estimated_free_bytes: int = 0


@dataclass
class HelixHeapPacingSim:
    """1-to-1 discrete-event fluid simulator of Helix GC pacing & grouping."""

    min_heap_bytes: int
    max_heap_bytes: int
    region_size: int
    cores: int = 16
    old_trigger_ratio: float = HELIX_DEFAULT_OLD_TRIGGER_RATIO
    young_trigger_ratio: float = HELIX_DEFAULT_YOUNG_TRIGGER_RATIO
    min_young_ratio: float = HELIX_DEFAULT_MIN_YOUNG_RATIO
    max_young_ratio: float = HELIX_DEFAULT_MAX_YOUNG_RATIO
    young_trigger_explicit: bool = False
    max_young_ratio_explicit: bool = False
    live_threshold: float = HELIX_DEFAULT_LIVE_THRESHOLD
    young_ratio: float = HELIX_DEFAULT_YOUNG_RATIO
    max_groups: int = HELIX_MAX_GROUPS

    # Fault-injection knobs for Gate A self-tests (all False in production model)
    broken_no_pacing_headroom: bool = False
    broken_no_miss_escape: bool = False
    broken_fixed_reserve_cap: bool = False
    broken_no_gap_suppression: bool = False
    broken_init_young_committed_denom: bool = False
    broken_no_cohort_retention: bool = False
    broken_uncapped_last_group: bool = False
    # Optional override for Survivor age-to-age retention (used to model
    # long-lived Old cache updates whose age-1+ retention is ~95% even when
    # overall Young survival is < 5%).
    survivor_retention_override: Optional[float] = None

    # Dynamic state (initialized in __post_init__)
    min_regions: int = 0
    max_regions: int = 0
    committed: int = 0
    young_eden_regions: int = 0
    young_eden_live_bytes: int = 0
    survivor_age_bytes: List[int] = field(default_factory=list)
    last_young_pinned_regions: int = 0
    in_young_gc: bool = False
    total_young_copied_bytes: int = 0
    swept_pinned_young: List[OldRegionSim] = field(default_factory=list)
    old_regions: List[OldRegionSim] = field(default_factory=list)
    humongous_regions: int = 0
    free_regions: int = 0
    next_old_id: int = 1

    # Adaptive metrics (initialized to exact C defaults in HelixHeap.c:798-804)
    young_gc_count: int = 0
    old_gc_count: int = 0
    full_gc_count: int = 0
    unjustified_full_gc_count: int = 0
    oom_events: int = 0
    emergency_pin_events: int = 0
    partial_young_cset_events: int = 0
    stall_young_gc_count: int = 0
    co_run_ygc_during_old_mark: int = 0
    preemptive_ygc_during_old_phase4: int = 0
    humongous_during_old_mark: int = 0
    humongous_during_old_phase4: int = 0

    young_survival_permille: int = 800       # HelixHeap.c:802
    young_survival_peak_permille: int = 800  # HelixHeap.c:803
    young_alloc_rate_bps: int = 0
    estimated_young_gc_ns: int = 1_000_000   # HelixHeap.c:805
    max_recent_young_gc_ns: int = 1_000_000  # HelixHeap.c:806
    promotion_rate_bps: int = 0
    estimated_old_gc_ns: int = 50_000_000    # HelixHeap.c:797 (50 ms)
    old_trigger_min_regions: int = 0

    max_promotion_age: int = HELIX_MAX_PROMOTION_AGE
    tenuring_threshold: int = HELIX_PROMOTION_AGE
    tlab_min_refill_size: int = 16 * 1024

    # Recycled-gap state (Immix-style pin-aware Full STW)
    recycled_gap_bytes: int = 0
    recycled_gap_misses: int = 0
    recycled_gaps_published_total: int = 0
    recycled_gaps_consumed_total: int = 0
    proactive_gc_wasted_gaps: int = 0

    # Concurrent Old GC in-flight DES state (with exact per-phase/per-group clocks)
    old_gc_active: bool = False
    old_gc_start_time_s: float = 0.0
    old_gc_mark_rem_s: float = 0.0
    old_gc_death_ratio: float = 0.0
    old_gc_plan: Optional[GroupPlanSim] = None
    old_gc_group_idx: int = 0
    old_gc_group_durations_s: List[float] = field(default_factory=list)
    old_gc_group_rem_s: float = 0.0

    # Telemetry
    sim_time_s: float = 0.0
    last_young_time_s: float = 0.0
    young_alloc_regions_since_gc: int = 0
    max_committed_regions: int = 0
    max_tenuring_seen: int = 0
    min_tenuring_seen: int = 8
    total_groups_constructed: int = 0
    total_old_regions_reclaimed: int = 0
    max_groups_in_cycle: int = 0
    min_free_regions_seen: int = 10**9

    def __post_init__(self) -> None:
        # Exact C region alignment (HelixHeap.c:548-558): floor-round maxHeapSize,
        # ceil-round minHeapSize, floor 4 regions each, clamp min <= max.
        self.max_regions = max(self.max_heap_bytes // self.region_size, 4)
        self.min_regions = min(
            max((self.min_heap_bytes + self.region_size - 1) // self.region_size, 4),
            self.max_regions,
        )
        self.committed = self.min_regions
        self.free_regions = self.committed
        if self.max_groups <= 0 or self.max_groups > HELIX_MAX_GROUPS:
            self.max_groups = HELIX_MAX_GROUPS
        max_heap_aligned = self.max_regions * self.region_size
        self.max_promotion_age = (
            HELIX_MAX_PROMOTION_AGE
            if max_heap_aligned > (32 << 20)
            else HELIX_PROMOTION_AGE
        )
        self.tenuring_threshold = min(self.max_promotion_age, HELIX_PROMOTION_AGE)
        self.survivor_age_bytes = [0] * (HELIX_MAX_PROMOTION_AGE + 1)
        # Exact C tlabMinRefillSize selection keyed by aligned maxHeapSize (HelixHeap.c:571-594)
        self.tlab_min_refill_size = (
            8 * 1024 if max_heap_aligned <= (16 << 20) else 16 * 1024
        )
        if self.tlab_min_refill_size > self.region_size:
            self.tlab_min_refill_size = self.region_size
        self.max_committed_regions = self.committed
        self.max_tenuring_seen = self.tenuring_threshold
        self.min_tenuring_seen = self.tenuring_threshold
        self.min_free_regions_seen = self.free_regions

    # -------------------------------------------------------------------------
    # Exact C Formulas
    # -------------------------------------------------------------------------
    def survivor_regions(self) -> int:
        total = 0
        for a in range(1, HELIX_MAX_PROMOTION_AGE + 1):
            b = self.survivor_age_bytes[a]
            if b > 0:
                total += (b + self.region_size - 1) // self.region_size
        return total

    def young_region_count(self) -> int:
        return self.young_eden_regions + self.survivor_regions() + len(self.swept_pinned_young)

    def old_region_count(self) -> int:
        return len(self.old_regions)

    def old_and_hum_count(self) -> int:
        return len(self.old_regions) + self.humongous_regions

    def total_live_bytes(self) -> int:
        return (
            sum(r.live_bytes for r in self.old_regions)
            + sum(r.live_bytes for r in self.swept_pinned_young)
            + self.young_eden_live_bytes
            + sum(self.survivor_age_bytes)
            + self.humongous_regions * self.region_size
        )

    def pinned_region_count(self) -> int:
        return sum(1 for r in self.old_regions if r.pinned) + sum(
            1 for r in self.swept_pinned_young if r.pinned
        )

    def recompute_free_regions(self) -> None:
        used = self.young_region_count() + len(self.old_regions) + self.humongous_regions
        self.free_regions = self.committed - used
        if self.free_regions < self.min_free_regions_seen:
            self.min_free_regions_seen = self.free_regions

    def min_free_reserve_regions(self) -> int:
        """Directly invokes compiled C `HelixPolicy_MinFreeReserveForCommitted`."""
        return int(
            _POLICY_LIB.HelixPolicy_MinFreeReserveForCommitted(
                self.committed, self.max_regions
            )
        )

    def has_usable_recycled_gap_headroom(self) -> bool:
        """Directly invokes compiled C `HelixPolicy_HasUsableRecycledGapHeadroom`."""
        if self.broken_no_miss_escape:
            return self.recycled_gap_bytes >= self.tlab_min_refill_size
        return bool(
            _POLICY_LIB.HelixPolicy_HasUsableRecycledGapHeadroom(
                self.recycled_gap_bytes,
                self.tlab_min_refill_size,
                self.recycled_gap_misses,
            )
        )

    def try_grow_exact(self, additional: int) -> int:
        """Exact replica of HelixHeap_TryGrow / tryGrowLocked (HelixHeap.c:1140-1152)."""
        if additional <= 0 or self.committed >= self.max_regions:
            return 0
        room = self.max_regions - self.committed
        actual = min(additional, room)
        self.committed += actual
        self.free_regions += actual
        if self.committed > self.max_committed_regions:
            self.max_committed_regions = self.committed
        if not self.in_young_gc:
            self.last_young_pinned_regions = 0
        return actual

    def try_grow_alloc(self, min_additional: int = 1) -> int:
        """Exact replica of allocRegionForPoolImpl growth step (HelixHeap.c:1606)."""
        grow_by = max(min_additional, max(self.committed // 4, 4))
        return self.try_grow_exact(grow_by)

    def try_grow_humongous(self, span: int) -> int:
        """Exact replica of HelixHeap_AllocHumongousRegions growth step (HelixHeap.c:1852)."""
        return self.try_grow_exact(max(span, 4))

    def should_trigger_young_gc(self) -> bool:
        """Invokes compiled C `HelixPolicy_ShouldTriggerYoungGC` (except Gate A faults)."""
        committed = self.committed
        young_r = self.young_region_count()
        free_r = self.free_regions
        if committed == 0 or young_r == 0:
            return False
        has_gaps = (
            False
            if self.broken_no_gap_suppression
            else self.has_usable_recycled_gap_headroom()
        )
        if (
            not self.broken_no_pacing_headroom
            and not self.broken_init_young_committed_denom
        ):
            y_in = _HelixYoungTriggerInputC(
                committed=committed,
                maxRegions=self.max_regions,
                minRegions=self.min_regions,
                regionShift=self.region_size.bit_length() - 1,
                regionSize=self.region_size,
                heapMaxBytes=self.max_heap_bytes,
                youngR=young_r,
                freeR=free_r,
                pinnedYoung=self.last_young_pinned_regions,
                consecutiveYoungSkips=0,
                youngGcCount=self.young_gc_count,
                youngSurvivalPermille=self.young_survival_permille,
                youngSurvivalPeakPermille=self.young_survival_peak_permille,
                estimatedYoungGcNs=self.estimated_young_gc_ns,
                maxRecentYoungGcNs=self.max_recent_young_gc_ns,
                youngAllocRateBps=self.young_alloc_rate_bps,
                youngTriggerRatio=self.young_trigger_ratio,
                minYoungRatio=self.min_young_ratio,
                maxYoungRatio=self.max_young_ratio,
                youngTriggerExplicit=1 if self.young_trigger_explicit else 0,
                maxYoungRatioExplicit=1 if self.max_young_ratio_explicit else 0,
                oldGcActive=1 if self.old_gc_active else 0,
                hasUsableRecycledGaps=1 if has_gaps else 0,
                stressEvacEnabled=0,
            )
            return bool(_POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y_in)))

        # Gate A negative fault-injection paths only:
        if has_gaps:
            return False
        if self.broken_no_pacing_headroom:
            return free_r <= 1
        reserve_r = self.min_free_reserve_regions()
        has_growth_headroom = committed < ((self.max_regions * 3) // 4)
        pinned_young = self.last_young_pinned_regions
        evacuable_young_r = max(young_r - pinned_young, 0)
        if free_r <= reserve_r + 2:
            if evacuable_young_r > 0:
                return True
            return (not has_growth_headroom) and (not self.old_gc_active)
        if self.young_gc_count == 0:
            if pinned_young > 0 and evacuable_young_r < 4:
                return False
            init_ratio = (
                self.max_young_ratio if has_growth_headroom else self.young_trigger_ratio
            )
            return committed > 0 and (young_r / committed) >= init_ratio
        # After GC #1, delegate back to production C policy.
        y_in = _HelixYoungTriggerInputC(
            committed=committed,
            maxRegions=self.max_regions,
            minRegions=self.min_regions,
            regionShift=self.region_size.bit_length() - 1,
            regionSize=self.region_size,
            heapMaxBytes=self.max_heap_bytes,
            youngR=young_r,
            freeR=free_r,
            pinnedYoung=pinned_young,
            consecutiveYoungSkips=0,
            youngGcCount=self.young_gc_count,
            youngSurvivalPermille=self.young_survival_permille,
            youngSurvivalPeakPermille=self.young_survival_peak_permille,
            estimatedYoungGcNs=self.estimated_young_gc_ns,
            maxRecentYoungGcNs=self.max_recent_young_gc_ns,
            youngAllocRateBps=self.young_alloc_rate_bps,
            youngTriggerRatio=self.young_trigger_ratio,
            minYoungRatio=self.min_young_ratio,
            maxYoungRatio=self.max_young_ratio,
            youngTriggerExplicit=1 if self.young_trigger_explicit else 0,
            maxYoungRatioExplicit=1 if self.max_young_ratio_explicit else 0,
            oldGcActive=1 if self.old_gc_active else 0,
            hasUsableRecycledGaps=0,
            stressEvacEnabled=0,
        )
        return bool(_POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y_in)))

    def compute_base_old_trigger_regions(self) -> int:
        """Directly invokes compiled C `HelixPolicy_ComputeOldTriggerRegions`."""
        committed = self.committed
        if self.broken_no_pacing_headroom:
            return max(committed - 1, 1)
        o_in = _HelixOldTriggerInputC(
            committed=committed,
            maxRegions=self.max_regions,
            regionSize=self.region_size,
            completedOld=self.old_gc_count,
            oldTriggerRatio=self.old_trigger_ratio,
            promotionRateBps=self.promotion_rate_bps,
            youngAllocRateBps=self.young_alloc_rate_bps,
            youngSurvivalPermille=self.young_survival_permille,
            estimatedOldGcNs=self.estimated_old_gc_ns,
        )
        return int(_POLICY_LIB.HelixPolicy_ComputeOldTriggerRegions(ctypes.byref(o_in)))

    def should_trigger_old_gc(self) -> bool:
        if self.old_gc_active or self.committed == 0:
            return False
        if (not self.broken_no_gap_suppression) and self.has_usable_recycled_gap_headroom():
            return False
        base_dyn = self.compute_base_old_trigger_regions()
        effective = min(max(self.old_trigger_min_regions, base_dyn), self.committed)
        return self.old_and_hum_count() >= effective

    def update_old_trigger_after_major_gc(self) -> None:
        """Invokes compiled C `HelixPolicy_ComputeOldHysteresisFloor`."""
        surviving_old_r = self.old_and_hum_count()
        if self.committed < self.max_regions and surviving_old_r >= (
            self.committed * (self.old_trigger_ratio * 0.75)
        ):
            target_denom = max(self.old_trigger_ratio * 0.60, 0.25)
            desired_committed = int(surviving_old_r / target_denom) + 4
            if desired_committed > self.committed:
                self.try_grow_exact(desired_committed - self.committed)

        base_dyn = self.compute_base_old_trigger_regions()
        if self.broken_fixed_reserve_cap:
            hysteresis_floor = 0
            if surviving_old_r >= base_dyn:
                headroom = max(self.committed - surviving_old_r, 0)
                step = max(headroom // 4, 2)
                hysteresis_floor = surviving_old_r + step
                reserve_r = HELIX_MIN_FREE_RESERVE_REGIONS
                max_cap = (
                    (self.committed - reserve_r - 2)
                    if self.committed > (reserve_r + 2)
                    else self.committed
                )
                if hysteresis_floor > max_cap:
                    hysteresis_floor = max_cap
            self.old_trigger_min_regions = hysteresis_floor
            return

        self.old_trigger_min_regions = int(
            _POLICY_LIB.HelixPolicy_ComputeOldHysteresisFloor(
                self.committed, self.max_regions, surviving_old_r, base_dyn
            )
        )

    def grouping_estimate_free_space(self) -> int:
        """Directly invokes compiled C `HelixPolicy_EstimateGroupingFreeSpace`."""
        return int(
            _POLICY_LIB.HelixPolicy_EstimateGroupingFreeSpace(
                self.region_size,
                self.free_regions,
                float(self.promotion_rate_bps),
                self.estimated_old_gc_ns / 1e9,
                self.young_ratio,
            )
        )

    def grouping_construct_groups(self) -> GroupPlanSim:
        """Directly invokes compiled C `HelixGrouping_ConstructGroups` via `HelixPolicy`."""
        plan = GroupPlanSim()
        if not self.old_regions:
            return plan
        if not self.broken_uncapped_last_group:
            assert 1 <= self.max_groups <= HELIX_MAX_GROUPS, (
                f"max_groups out of bounds: {self.max_groups}"
            )
            ordered_old = sorted(self.old_regions, key=lambda r: r.region_id)
            n = len(ordered_old)
            c_ids = (ctypes.c_uint32 * n)(*(r.region_id for r in ordered_old))
            c_live = (ctypes.c_size_t * n)(*(r.live_bytes for r in ordered_old))
            c_pinned = (ctypes.c_uint8 * n)(
                *(1 if r.pinned else 0 for r in ordered_old)
            )
            offsets_cap = HELIX_MAX_GROUPS + 1
            c_offsets = (ctypes.c_uint32 * offsets_cap)()
            c_out_ids = (ctypes.c_uint32 * n)()
            c_est_free = ctypes.c_size_t(0)
            c_total_sel = ctypes.c_uint32(0)
            g_count = int(
                _POLICY_LIB.HelixPolicy_ConstructGroupsFlat(
                    self.committed,
                    self.region_size,
                    self.free_regions,
                    float(self.promotion_rate_bps),
                    self.estimated_old_gc_ns / 1e9,
                    self.live_threshold,
                    self.young_ratio,
                    self.max_groups,
                    c_ids,
                    c_live,
                    c_pinned,
                    n,
                    c_offsets,
                    offsets_cap,
                    c_out_ids,
                    n,
                    ctypes.byref(c_est_free),
                    ctypes.byref(c_total_sel),
                )
            )
            assert 0 <= g_count <= self.max_groups
            plan.estimated_free_bytes = int(c_est_free.value)
            plan.total_selected_regions = int(c_total_sel.value)
            by_id = {r.region_id: r for r in ordered_old}
            for g in range(g_count):
                lo = int(c_offsets[g])
                hi = int(c_offsets[g + 1])
                assert 0 <= lo <= hi <= n
                plan.groups.append([by_id[int(c_out_ids[k])] for k in range(lo, hi)])
            return plan

        # Gate A Self-Test 7 negative fault-injection model only (legacy uncapped
        # final group + fixed groupSize under-selection):
        tracked: List[OldRegionSim] = [
            r
            for r in self.old_regions
            if (not r.pinned)
            and r.live_bytes > 0
            and (r.live_bytes / float(self.region_size)) < self.live_threshold
        ]
        if not tracked:
            return plan
        tracked.sort(key=lambda r: (r.live_bytes, r.region_id))

        est_free = self.grouping_estimate_free_space()
        plan.estimated_free_bytes = est_free
        if est_free == 0:
            return plan

        cursor = 0
        group_size = 0
        sim_free = est_free
        need_hoh_scale = False
        max_g = self.max_groups
        if max_g <= 0 or max_g > HELIX_MAX_GROUPS:
            max_g = HELIX_MAX_GROUPS
        total_heap_bytes = self.committed * self.region_size
        # Keep the broken simulator uncapped on < 2 GiB heaps as well so Gate A
        # Self-Test 7b proves our continuous proportional cap closes the < 2 GiB
        # bimodal blowout blind spot.
        group_live_cap = (
            HELIX_OLD_GROUP_MAX_LIVE_BYTES
            if total_heap_bytes >= (2 << 30) and max_g >= 4
            else (1 << 62)
        )

        while cursor < len(tracked) and len(plan.groups) < max_g:
            grp: List[OldRegionSim] = []
            grp_live = 0
            cur_live_cap = (
                (1 << 62) if (len(plan.groups) + 1 == max_g) else group_live_cap
            )
            if len(plan.groups) == 0:
                rem_free = est_free
                while cursor < len(tracked):
                    entry = tracked[cursor]
                    if len(grp) > 0 and grp_live + entry.live_bytes > cur_live_cap:
                        break
                    next_free = rem_free - entry.live_bytes
                    if next_free < 0:
                        if (
                            len(grp) == 0
                            and entry.live_bytes <= self.region_size
                            and self.free_regions > 0
                        ):
                            grp.append(entry)
                            grp_live += entry.live_bytes
                            cursor += 1
                            rem_free = 0
                        break
                    rem_free = next_free
                    grp.append(entry)
                    grp_live += entry.live_bytes
                    cursor += 1
                group_size = len(grp)
                if group_size == 0:
                    break
                need_hoh_scale = (group_size * max_g) < len(tracked)
                sim_free = rem_free + len(grp) * self.region_size
            elif not need_hoh_scale:
                while len(grp) < group_size and cursor < len(tracked):
                    entry = tracked[cursor]
                    if len(grp) > 0 and grp_live + entry.live_bytes > cur_live_cap:
                        break
                    grp.append(entry)
                    grp_live += entry.live_bytes
                    cursor += 1
            else:
                groups_left = max_g - len(plan.groups)
                rem_regions = len(tracked) - cursor
                target_count = max(
                    (rem_regions + groups_left - 1) // groups_left, group_size
                )
                rem_free = sim_free
                while len(grp) < target_count and cursor < len(tracked):
                    entry = tracked[cursor]
                    if len(grp) > 0 and (
                        rem_free < entry.live_bytes
                        or grp_live + entry.live_bytes > cur_live_cap
                    ):
                        break
                    rem_free = max(rem_free - entry.live_bytes, 0)
                    grp.append(entry)
                    grp_live += entry.live_bytes
                    cursor += 1
                sim_free = rem_free + len(grp) * self.region_size

            if grp:
                plan.groups.append(grp)
                plan.total_selected_regions += len(grp)
            else:
                break

        return plan

    # -------------------------------------------------------------------------
    # Discrete-Event GC Execution Models
    # -------------------------------------------------------------------------
    def _gc_bandwidth_bps(self) -> float:
        # Realistic parallel memory copy/scan throughput scaling across cores
        # (DRAM-capped at ~40 GB/s on 64 cores, ~6.4 GB/s on 8 cores).
        return min(0.8 * self.cores, 40.0) * (1 << 30)

    def run_young_gc(self, survival_ratio: float, proactive: bool = True) -> None:
        if proactive and self.has_usable_recycled_gap_headroom():
            self.proactive_gc_wasted_gaps += 1

        # Clear recycled gaps at Init-Young STW (HelixYoungGC.c:1042)
        self.recycled_gap_bytes = 0
        self.recycled_gap_misses = 0

        # Exact replica of HelixYoungGC.c:1149-1170: every pinned Young region
        # ages by +1 in Init-Young STW (even during active Old GC) BEFORE the
        # csetCount == 0 early exit, and tenures back to OLD whenever !oldActive
        # AND (nextAge >= promoAge || permanentPinCount > 0).
        if self.swept_pinned_young:
            floor_age = min(self.max_promotion_age, HELIX_PROMOTION_AGE)
            promo_age = max(self.tenuring_threshold, floor_age)
            kept_swept: List[OldRegionSim] = []
            tenured_any = False
            for r in self.swept_pinned_young:
                r.age = min(r.age + 1, 255)
                if (not self.old_gc_active) and (r.pinned or r.age >= promo_age):
                    self.old_regions.append(r)
                    tenured_any = True
                else:
                    kept_swept.append(r)
            if tenured_any:
                self.swept_pinned_young = kept_swept
                self.recompute_free_regions()

        self.last_young_pinned_regions = len(self.swept_pinned_young)

        # Exact replica of Init-Young maxYoungCSet cap (HelixYoungGC.c:1080-1126):
        # bounds Young CSet size against remaining To-Space headroom so a sudden
        # Old occupancy spike or survival jump evacuates cleanly in bounded steps
        # without exhausting free_regions.
        total_eden = self.young_eden_regions
        total_surv_r = self.survivor_regions()
        if total_eden + total_surv_r == 0:
            # Pinned swept Young regions cannot enter CSet (HelixYoungGC.c:1138),
            # matching csetCount == 0 early exit after clearing recycledGaps.
            return

        max_young_cset = total_eden + total_surv_r
        if not self.broken_no_pacing_headroom:
            growable_r = max(self.max_regions - self.committed, 0)
            b_in = _HelixYoungBudgetInputC(
                committed=self.committed,
                freeNow=self.free_regions,
                growableR=growable_r,
                reserveR=self.min_free_reserve_regions(),
                youngSurvivalPermille=self.young_survival_permille,
                youngSurvivalPeakPermille=self.young_survival_peak_permille,
                youngGcCount=self.young_gc_count,
                normalWorkers=max(self.cores // 4, 1),
                maxPromotionAge=self.max_promotion_age,
            )
            b_out = _HelixYoungBudgetOutputC()
            _POLICY_LIB.HelixPolicy_ComputeYoungCSetBudget(
                ctypes.byref(b_in), ctypes.byref(b_out)
            )
            max_young_cset = int(b_out.maxYoungCSet)

        cset_eden = min(total_eden, max_young_cset)
        rem_cset = max(max_young_cset - cset_eden, 0)
        selected_surv_bytes = [0] * (HELIX_MAX_PROMOTION_AGE + 1)
        leftover_surv_bytes = [0] * (HELIX_MAX_PROMOTION_AGE + 1)
        cset_surv_regions = 0
        for a in range(1, HELIX_MAX_PROMOTION_AGE + 1):
            b = self.survivor_age_bytes[a]
            if b <= 0:
                continue
            r_cnt = (b + self.region_size - 1) // self.region_size
            take_r = min(r_cnt, rem_cset)
            if take_r == r_cnt:
                selected_surv_bytes[a] = b
            elif take_r > 0:
                take_b = min(b, take_r * self.region_size)
                selected_surv_bytes[a] = take_b
                leftover_surv_bytes[a] = b - take_b
            else:
                leftover_surv_bytes[a] = b
            cset_surv_regions += take_r
            rem_cset -= take_r

        cset_count = cset_eden + cset_surv_regions
        if cset_count == 0:
            return
        if not proactive:
            self.stall_young_gc_count += 1
        partial_young_cset = cset_count < total_eden + total_surv_r
        if partial_young_cset:
            self.partial_young_cset_events += 1

        if self.old_gc_active:
            if self.old_gc_plan is None:
                self.co_run_ygc_during_old_mark += 1
            else:
                self.preemptive_ygc_during_old_phase4 += 1

        # Compute surviving bytes from armed Eden + armed aged Survivors
        eden_surv_bytes = int(
            cset_eden * self.region_size * min(max(survival_ratio, 0.0), 1.0)
        )
        surv_decay = (
            self.survivor_retention_override
            if self.survivor_retention_override is not None
            else min(0.92, max(0.25, survival_ratio + 0.15))
        )

        new_surv_bytes = [0] * (HELIX_MAX_PROMOTION_AGE + 1)
        promoted_bytes = 0

        thresh = self.tenuring_threshold
        for a in range(1, HELIX_MAX_PROMOTION_AGE + 1):
            b = int(selected_surv_bytes[a] * surv_decay)
            if b <= 0:
                continue
            next_age = a + 1
            if next_age >= thresh:
                promoted_bytes += b
            else:
                new_surv_bytes[next_age] += b

        if thresh <= 1:
            promoted_bytes += eden_surv_bytes
        else:
            new_surv_bytes[1] += eden_surv_bytes

        copied_bytes = sum(new_surv_bytes[1:]) + promoted_bytes
        self.total_young_copied_bytes += copied_bytes
        # Account for both newly evacuated survivors and un-armed leftover survivors
        merged_surv_bytes = [
            new_surv_bytes[a] + leftover_surv_bytes[a]
            for a in range(HELIX_MAX_PROMOTION_AGE + 1)
        ]
        old_leftover_r = sum(
            (b + self.region_size - 1) // self.region_size
            for b in leftover_surv_bytes
            if b > 0
        )
        merged_surv_r = sum(
            (b + self.region_size - 1) // self.region_size
            for b in merged_surv_bytes
            if b > 0
        )
        needed_surv_r = max(merged_surv_r - old_leftover_r, 0)
        needed_promo_r = (
            (promoted_bytes + self.region_size - 1) // self.region_size
            if promoted_bytes > 0
            else 0
        )
        needed_to_space = needed_surv_r + needed_promo_r

        if needed_to_space > self.free_regions:
            self.in_young_gc = True
            self.try_grow_alloc(needed_to_space - self.free_regions)
            self.in_young_gc = False
        if needed_to_space > self.free_regions:
            self.emergency_pin_events += 1
            self.run_full_stw()
            return

        if total_eden > 0 and cset_eden >= total_eden:
            self.young_eden_live_bytes = 0
        elif total_eden > 0:
            self.young_eden_live_bytes = (
                self.young_eden_live_bytes * (total_eden - cset_eden)
            ) // total_eden
        self.young_eden_regions -= cset_eden
        self.survivor_age_bytes = merged_surv_bytes
        if promoted_bytes > 0:
            rem = promoted_bytes
            while rem > 0:
                chunk = min(rem, self.region_size)
                self.old_regions.append(
                    OldRegionSim(self.next_old_id, chunk, pinned=False)
                )
                self.next_old_id += 1
                rem -= chunk
        self.recompute_free_regions()

        bw = self._gc_bandwidth_bps()
        cycle_s = max(0.00025, copied_bytes / bw + (cset_count * 2e-6))
        cycle_ns = int(cycle_s * 1e9)
        self.sim_time_s += cycle_s
        elapsed_s = max(self.sim_time_s - self.last_young_time_s, 1e-4)
        self.last_young_time_s = self.sim_time_s

        prev_y = self.young_gc_count
        if self.young_alloc_regions_since_gc > 0:
            inst_alloc_bps = (
                self.young_alloc_regions_since_gc * self.region_size
            ) / elapsed_s
            self.young_alloc_rate_bps = int(
                inst_alloc_bps
                if prev_y == 0
                else (self.young_alloc_rate_bps * 0.6 + inst_alloc_bps * 0.4)
            )
        self.young_alloc_regions_since_gc = 0

        # Exact C promotionRateBps EWMA: blends EVERY cycle (decays on 0 promotion,
        # HelixYoungGC.c:1411-1420).
        inst_promo = promoted_bytes / elapsed_s
        self.promotion_rate_bps = int(
            inst_promo
            if prev_y == 0
            else (self.promotion_rate_bps * 0.7 + inst_promo * 0.3)
        )

        inst_surv = min(copied_bytes / float(cset_count * self.region_size), 1.0)
        inst_permille = min(int(inst_surv * 1000.0 + 0.5), 1000)
        if prev_y == 0:
            self.young_survival_permille = inst_permille
            self.young_survival_peak_permille = inst_permille
        else:
            self.young_survival_permille = (
                self.young_survival_permille + inst_permille
            ) // 2
            decayed_peak = (self.young_survival_peak_permille * 85) // 100
            self.young_survival_peak_permille = max(inst_permille, decayed_peak)

        # Dynamic Tenuring Threshold: directly invokes compiled C
        # `HelixPolicy_ComputeNextTenuringThreshold` (except Gate A fault #6).
        self.last_young_pinned_regions = len(self.swept_pinned_young)
        if not self.broken_no_cohort_retention:
            t_in = _HelixTenuringInputC()
            t_in.committedEnd = self.committed
            t_in.regionSize = self.region_size
            t_in.nonOldRegions = self.young_region_count() + self.free_regions
            t_in.maxPromotionAge = self.max_promotion_age
            t_in.curThreshold = self.tenuring_threshold
            t_in.partialYoungCSet = 1 if partial_young_cset else 0
            t_in.hadFallbackPromo = 0
            t_in.emergencyPinnedYoung = 0
            t_in.csetSurvInputBytes = sum(selected_surv_bytes[1:])
            t_in.promotedBytes = promoted_bytes
            t_in.youngSurvivalPermille = self.young_survival_permille
            for a in range(1, HELIX_MAX_PROMOTION_AGE + 1):
                b_all = self.survivor_age_bytes[a]
                t_in.survAgeBytes[a] = b_all
                t_in.unpinnedSurvAgeBytes[a] = new_surv_bytes[a]
                t_in.survAgeRegions[a] = (
                    (b_all + self.region_size - 1) // self.region_size
                    if b_all > 0
                    else 0
                )
            next_thresh = int(
                _POLICY_LIB.HelixPolicy_ComputeNextTenuringThreshold(ctypes.byref(t_in))
            )
        else:
            min_age = max(
                min(self.max_promotion_age, HELIX_PROMOTION_AGE),
                HELIX_MIN_PROMOTION_AGE,
            )
            eff_max_age = self.max_promotion_age
            if (
                self.committed < 64 or self.young_survival_permille >= 350
            ) and eff_max_age > min_age:
                eff_max_age = min_age
            if eff_max_age < min_age:
                eff_max_age = min_age
            non_old_r = self.young_region_count() + self.free_regions
            target_surv_bytes = (non_old_r * self.region_size) // 4
            if non_old_r >= 16 and target_surv_bytes < 2 * self.region_size:
                target_surv_bytes = 2 * self.region_size
            cum_surv = 0
            next_thresh = eff_max_age
            for a in range(1, eff_max_age):
                age_footprint = self.survivor_age_bytes[a]
                if self.committed < 128 and age_footprint > 0:
                    age_regs = (
                        age_footprint + self.region_size - 1
                    ) // self.region_size
                    age_footprint = max(age_footprint, age_regs * self.region_size)
                cum_surv += age_footprint
                if cum_surv > target_surv_bytes:
                    next_thresh = a
                    break
            if next_thresh < min_age:
                next_thresh = min_age
            if next_thresh > self.tenuring_threshold + 1:
                next_thresh = self.tenuring_threshold + 1
        self.tenuring_threshold = next_thresh
        self.max_tenuring_seen = max(self.max_tenuring_seen, next_thresh)
        self.min_tenuring_seen = min(self.min_tenuring_seen, next_thresh)

        if prev_y == 0:
            self.estimated_young_gc_ns = cycle_ns
            self.max_recent_young_gc_ns = cycle_ns
        else:
            self.estimated_young_gc_ns = (
                self.estimated_young_gc_ns * 6 + cycle_ns * 4
            ) // 10
            decayed_max = (self.max_recent_young_gc_ns * 85) // 100
            self.max_recent_young_gc_ns = max(cycle_ns, decayed_max)

        self.young_gc_count += 1

    def start_old_gc(self, old_death_ratio: float, proactive: bool = True) -> None:
        """Start concurrent Old Phase 1..4 cycle with real phase/group virtual clocks."""
        if proactive and self.has_usable_recycled_gap_headroom():
            self.proactive_gc_wasted_gaps += 1

        self.recycled_gap_bytes = 0
        self.recycled_gap_misses = 0
        self.old_gc_active = True
        self.old_gc_start_time_s = self.sim_time_s
        self.old_gc_death_ratio = old_death_ratio
        self.old_gc_plan = None
        self.old_gc_group_idx = 0
        self.old_gc_group_durations_s = []
        self.old_gc_group_rem_s = 0.0

        # Phase 1 Concurrent SATB Mark duration (Green Tea concurrent scan ~0.4x DRAM BW)
        old_live_est = sum(r.live_bytes for r in self.old_regions)
        mark_bw = self._gc_bandwidth_bps() * 0.40
        self.old_gc_mark_rem_s = max(0.002, old_live_est / max(mark_bw, 1.0))

    def _complete_old_mark_and_plan(self) -> None:
        """Finish Phase 1 Mark, reclaim empty Old regions, and build Phase 2 GroupPlan."""
        keep_factor = min(max(1.0 - self.old_gc_death_ratio, 0.05), 1.0)
        surviving_old: List[OldRegionSim] = []
        empty_reclaimed = 0
        for r in self.old_regions:
            r.live_bytes = int(r.live_bytes * keep_factor)
            if r.live_bytes < 4096 and not r.pinned:
                r.live_bytes = 0
                empty_reclaimed += 1
            else:
                surviving_old.append(r)
        self.old_regions = surviving_old
        self.total_old_regions_reclaimed += empty_reclaimed
        self.recompute_free_regions()

        plan = self.grouping_construct_groups()
        self.old_gc_plan = plan
        self.old_gc_group_idx = 0
        self.total_groups_constructed += len(plan.groups)
        self.max_groups_in_cycle = max(self.max_groups_in_cycle, len(plan.groups))

        evac_bw = self._gc_bandwidth_bps() * 0.35
        self.old_gc_group_durations_s = [
            max(0.001, sum(r.live_bytes for r in grp) / max(evac_bw, 1.0) + 0.0005)
            for grp in plan.groups
        ]
        self.old_gc_group_rem_s = (
            self.old_gc_group_durations_s[0] if self.old_gc_group_durations_s else 0.0
        )

    def advance_old_gc(self, dt_s: float) -> None:
        """Advance concurrent Old Phase 1 Mark & Phase 4 Groups faithfully by dt_s."""
        if not self.old_gc_active or dt_s <= 0.0:
            return
        time_left = dt_s

        # Phase 1: Concurrent SATB Mark
        if self.old_gc_plan is None:
            if time_left < self.old_gc_mark_rem_s:
                self.old_gc_mark_rem_s -= time_left
                return
            time_left -= self.old_gc_mark_rem_s
            self.old_gc_mark_rem_s = 0.0
            self._complete_old_mark_and_plan()

        plan = self.old_gc_plan
        if plan is None or len(plan.groups) == 0:
            self._finish_old_gc()
            return

        total_groups = len(plan.groups)
        while self.old_gc_group_idx < total_groups and time_left > 0.0:
            if time_left < self.old_gc_group_rem_s:
                self.old_gc_group_rem_s -= time_left
                return
            time_left -= self.old_gc_group_rem_s
            self._evacuate_current_old_group(plan)
            self.old_gc_group_idx += 1
            if self.old_gc_group_idx < total_groups:
                self.old_gc_group_rem_s = self.old_gc_group_durations_s[
                    self.old_gc_group_idx
                ]
            else:
                self.old_gc_group_rem_s = 0.0

        if self.old_gc_group_idx >= total_groups:
            self._finish_old_gc()

    def drain_old_gc_sync(self) -> None:
        """Synchronously finish an in-flight Old GC (used during mutator stall)."""
        if not self.old_gc_active:
            return
        if self.old_gc_plan is None:
            self.sim_time_s += self.old_gc_mark_rem_s
            self.old_gc_mark_rem_s = 0.0
            self._complete_old_mark_and_plan()
        plan = self.old_gc_plan
        if plan is not None:
            while self.old_gc_group_idx < len(plan.groups):
                self.sim_time_s += self.old_gc_group_rem_s
                self._evacuate_current_old_group(plan)
                self.old_gc_group_idx += 1
                if self.old_gc_group_idx < len(plan.groups):
                    self.old_gc_group_rem_s = self.old_gc_group_durations_s[
                        self.old_gc_group_idx
                    ]
        self._finish_old_gc()

    def _evacuate_current_old_group(self, plan: GroupPlanSim) -> None:
        grp = plan.groups[self.old_gc_group_idx]
        grp_live = sum(r.live_bytes for r in grp)
        needed_to = (
            (grp_live + self.region_size - 1) // self.region_size
            if grp_live > 0
            else 0
        )
        if needed_to > self.free_regions:
            self.try_grow_alloc(needed_to - self.free_regions)
        if needed_to > self.free_regions:
            self.emergency_pin_events += 1
            return

        grp_ids = {r.region_id for r in grp}
        self.old_regions = [r for r in self.old_regions if r.region_id not in grp_ids]
        rem = grp_live
        while rem > 0:
            chunk = min(rem, self.region_size)
            self.old_regions.append(OldRegionSim(self.next_old_id, chunk, pinned=False))
            self.next_old_id += 1
            rem -= chunk
        self.total_old_regions_reclaimed += len(grp)
        self.recompute_free_regions()

    def _finish_old_gc(self) -> None:
        actual_elapsed_s = max(self.sim_time_s - self.old_gc_start_time_s, 0.0001)
        cycle_ns = max(int(actual_elapsed_s * 1e9), 100_000)
        self.estimated_old_gc_ns = max(
            int(self.estimated_old_gc_ns * 0.7 + cycle_ns * 0.3), 100_000
        )
        self.old_gc_active = False
        self.old_gc_plan = None
        self.old_gc_group_idx = 0
        self.old_gc_group_durations_s = []
        self.old_gc_group_rem_s = 0.0
        # Exact C ordering (HelixOldEvac.c:1408-1410): update trigger BEFORE oldGcCount++
        self.update_old_trigger_after_major_gc()
        self.old_gc_count += 1

    def run_full_stw(self, explicit: bool = False) -> None:
        """Model Fallback Full STW + pin-aware sweep & recycledGaps publication."""
        # Point-in-time justification check BEFORE mutating live state:
        # flag unjustified fallback Full-STW collapse whenever an unplanned
        # (non-explicit) Full STW fires with live set <= 55% of max_heap and
        # pinned regions <= 25% of committed.
        if (
            (not explicit)
            and self.total_live_bytes() <= int(self.max_heap_bytes * 0.55)
            and self.pinned_region_count() <= (self.committed // 4)
        ):
            self.unjustified_full_gc_count += 1

        self.full_gc_count += 1
        self.old_gc_active = False
        self.old_gc_plan = None
        self.old_gc_group_durations_s = []
        self.old_gc_group_rem_s = 0.0
        self.recycled_gap_bytes = 0
        self.recycled_gap_misses = 0

        live_eden = self.young_eden_live_bytes
        self.young_eden_regions = 0
        self.young_eden_live_bytes = 0
        total_surv = sum(self.survivor_age_bytes)
        self.survivor_age_bytes = [0] * (HELIX_MAX_PROMOTION_AGE + 1)
        self.last_young_pinned_regions = 0

        pinned_old = [r for r in self.old_regions if r.pinned] + [
            r for r in self.swept_pinned_young if r.pinned
        ]
        unpinned_swept_live = sum(
            r.live_bytes for r in self.swept_pinned_young if not r.pinned
        )
        self.swept_pinned_young = []
        unpinned_live = (
            sum(r.live_bytes for r in self.old_regions if not r.pinned)
            + unpinned_swept_live
            + total_surv
            + live_eden
        )
        new_old: List[OldRegionSim] = list(pinned_old)
        while unpinned_live > 0:
            chunk = min(unpinned_live, self.region_size)
            new_old.append(OldRegionSim(self.next_old_id, chunk, pinned=False))
            self.next_old_id += 1
            unpinned_live -= chunk
        self.old_regions = new_old
        self.recompute_free_regions()

        # Pin-aware dead sweep & recycledGap publication (HelixCollector.c:1271-1438, 1861):
        # Because run_full_stw() compacts 100% of unpinned live bytes into fresh
        # To-Space chunks (where tams != oldTop), C's `tams == oldTop` guard
        # (HelixCollector.c:1273, proved in HelixPinRescue.lean::tams_guard_protects_compact_targets)
        # skips all freshly compacted unpinned chunks and sweeps only sparse
        # pre-existing pinned regions (live <= 75%), resetting age = 0 and
        # converting them to HELIX_REGION_YOUNG (ANCHORS_ONLY).
        min_free_target = max(self.committed // 4, 4)
        if self.free_regions < min_free_target and pinned_old:
            sweep_budget = min(
                max(min_free_target * self.region_size, 16 << 20), 64 << 20
            )
            sweep_budget = max(sweep_budget, self.region_size)
            max_sweep_regions = max(sweep_budget // self.region_size, 1)
            swept_zero = 0
            swept_regions = 0
            published = 0
            swept_ids = set()
            for r in self.old_regions:
                if swept_zero >= sweep_budget or swept_regions >= max_sweep_regions:
                    break
                if not r.pinned:
                    continue
                if r.live_bytes > (self.region_size * 3) // 4:
                    continue
                dead_gap = max(self.region_size - r.live_bytes - 512, 0)
                if dead_gap < self.tlab_min_refill_size:
                    continue
                swept_regions += 1
                swept_zero += dead_gap
                published += dead_gap
                r.age = 0
                swept_ids.add(r.region_id)
                self.swept_pinned_young.append(r)
            if swept_ids:
                self.old_regions = [r for r in self.old_regions if r.region_id not in swept_ids]
                self.recompute_free_regions()
            self.recycled_gap_bytes = published
            self.recycled_gaps_published_total += published

        self.update_old_trigger_after_major_gc()

    def check_proactive_triggers(
        self, survival_ratio: float, old_death_ratio: float = 0.0
    ) -> None:
        """Model HelixCollector_CheckTriggers / background coordinator wakeup."""
        if self.should_trigger_young_gc():
            self.run_young_gc(survival_ratio, proactive=True)
        if self.should_trigger_old_gc():
            self.start_old_gc(old_death_ratio, proactive=True)

    def allocate_small_burst(
        self,
        num_regions: int,
        alloc_rate_bps: float,
        survival_ratio: float,
        old_death_ratio: float = 0.0,
    ) -> None:
        """Allocate `num_regions` worth of small/TLAB objects with concurrent GC pacing."""
        for _ in range(num_regions):
            dt_s = self.region_size / max(alloc_rate_bps, 1.0)
            self.sim_time_s += dt_s

            # Advance any concurrent Old GC concurrently with mutator allocation
            if self.old_gc_active:
                self.advance_old_gc(dt_s)

            # First try pin-swept recycled gaps (HelixHeap.c:3142) before proactive triggers;
            # also poll proactive triggers (modeling sibling/bg coordinator wakeups) so
            # suppression is genuinely exercised while recycled gaps are live.
            if self.recycled_gap_bytes >= self.tlab_min_refill_size:
                take = min(self.region_size, self.recycled_gap_bytes)
                self.recycled_gap_bytes -= take
                self.recycled_gaps_consumed_total += take
                self.recycled_gap_misses = 0
                if self.recycled_gap_bytes < self.tlab_min_refill_size:
                    self.recycled_gap_bytes = 0
                self.check_proactive_triggers(survival_ratio, old_death_ratio)
                continue

            self.check_proactive_triggers(survival_ratio, old_death_ratio)

            # Exact C allowReserve=false enforcement (HelixHeap.c:1562-1565, 3155-3194):
            # normal mutator TLABs must not dip into <= reserveR before escalating
            # through growth -> concurrent Young/Old -> Full STW.
            reserve_r = self.min_free_reserve_regions()
            if self.free_regions <= reserve_r:
                if self.committed < self.max_regions:
                    self.try_grow_alloc(1)
                if self.free_regions <= reserve_r and self.young_region_count() > 0:
                    self.run_young_gc(survival_ratio, proactive=False)
                if self.free_regions <= reserve_r and self.old_gc_active:
                    self.drain_old_gc_sync()
                if (
                    self.free_regions <= reserve_r
                    and not self.old_gc_active
                    and self.old_regions
                ):
                    self.start_old_gc(old_death_ratio, proactive=False)
                    self.drain_old_gc_sync()
                if self.free_regions <= reserve_r:
                    self.run_full_stw()
                    if (
                        self.free_regions <= 0
                        and self.recycled_gap_bytes < self.tlab_min_refill_size
                    ):
                        self.oom_events += 1
                        return

            if self.free_regions > 0:
                self.young_eden_regions += 1
                self.young_eden_live_bytes += int(
                    self.region_size * min(max(survival_ratio, 0.0), 1.0)
                )
                self.young_alloc_regions_since_gc += 1
                self.recompute_free_regions()

    def allocate_humongous(
        self,
        span_regions: int,
        survival_ratio: float,
        old_death_ratio: float = 0.0,
    ) -> bool:
        """Allocate a `span_regions` Humongous array (cannot consume recycledGaps)."""
        if self.old_gc_active:
            if self.old_gc_plan is None:
                self.humongous_during_old_mark += 1
            else:
                self.humongous_during_old_phase4 += 1

        if self.recycled_gap_bytes >= self.tlab_min_refill_size:
            self.recycled_gap_misses += 1

        self.check_proactive_triggers(survival_ratio, old_death_ratio)

        if self.free_regions < span_regions:
            self.try_grow_humongous(span_regions)
        if self.free_regions < span_regions and self.young_region_count() > 0:
            self.run_young_gc(survival_ratio, proactive=False)
        if self.free_regions < span_regions and self.old_gc_active:
            self.drain_old_gc_sync()
        if (
            self.free_regions < span_regions
            and not self.old_gc_active
            and self.old_regions
        ):
            self.start_old_gc(old_death_ratio, proactive=False)
            self.drain_old_gc_sync()
        if self.free_regions < span_regions:
            self.run_full_stw()
        if self.free_regions < span_regions:
            self.oom_events += 1
            return False

        self.humongous_regions += span_regions
        self.recompute_free_regions()
        return True

    def free_humongous(self, span_regions: int) -> None:
        freed = min(span_regions, self.humongous_regions)
        self.humongous_regions -= freed
        self.recompute_free_regions()

    def kill_old_fraction(self, death_fraction: float) -> None:
        """Simulate application dropping old references (creating Old fragmentation)."""
        keep = min(max(1.0 - death_fraction, 0.05), 1.0)
        for r in self.old_regions:
            r.live_bytes = int(r.live_bytes * keep)


# =============================================================================
# Gate A: Self-Test (8 Broken-Policy Regression Proofs)
# =============================================================================
def run_gate_a_self_test() -> None:
    print("=== [Pacing Gate A] Self-Test (Broken Policy Regression Detection) ===")

    # 1. Broken pacing (no proactive headroom / lead time) MUST collapse into Full STW / emergency pin
    broken = HelixHeapPacingSim(
        min_heap_bytes=4 << 30,
        max_heap_bytes=4 << 30,
        region_size=2 << 20,
        cores=16,
        broken_no_pacing_headroom=True,
    )
    for _ in range(30):
        broken.allocate_small_burst(
            256, alloc_rate_bps=500e6, survival_ratio=0.55, old_death_ratio=0.50
        )
        broken.kill_old_fraction(0.35)
    assert broken.full_gc_count > 0 or broken.emergency_pin_events > 0, (
        "Self-test 1 failed: broken no-headroom pacing did not trigger Full STW or emergency pin!"
    )
    print(
        f"  [Self-Test 1 PASS] Caught broken no-headroom pacing: "
        f"fullGCs={broken.full_gc_count}, emergencyPins={broken.emergency_pin_events}"
    )

    # 2. Broken recycled-gap suppression (no recycledGapMisses < 4 escape) MUST stay
    # permanently suppressed across 4+ real Humongous allocations, whereas the real
    # 4-miss escape lifts suppression on miss #4 and resumes proactive GC.
    broken_gap = HelixHeapPacingSim(
        min_heap_bytes=8 << 20,
        max_heap_bytes=8 << 20,
        region_size=256 << 10,
        cores=8,
        broken_no_miss_escape=True,
    )
    for i in range(26):
        broken_gap.old_regions.append(OldRegionSim(i + 1, 12 * 1024, pinned=True))
    broken_gap.recompute_free_regions()
    broken_gap.run_full_stw()
    assert broken_gap.recycled_gap_bytes >= 4 << 20
    for _ in range(4):
        assert broken_gap.allocate_humongous(1, survival_ratio=0.05, old_death_ratio=0.0)
    assert broken_gap.has_usable_recycled_gap_headroom() is True
    assert not broken_gap.old_gc_active and broken_gap.old_gc_count == 0
    real_gap = HelixHeapPacingSim(
        min_heap_bytes=8 << 20,
        max_heap_bytes=8 << 20,
        region_size=256 << 10,
        cores=8,
    )
    for i in range(26):
        real_gap.old_regions.append(OldRegionSim(i + 1, 12 * 1024, pinned=True))
    real_gap.recompute_free_regions()
    real_gap.run_full_stw()
    assert real_gap.recycled_gap_bytes >= 4 << 20
    for m in range(4):
        assert real_gap.allocate_humongous(1, survival_ratio=0.05, old_death_ratio=0.0)
        if m < 3:
            assert real_gap.has_usable_recycled_gap_headroom() is True
            assert not real_gap.old_gc_active
    assert real_gap.has_usable_recycled_gap_headroom() is False
    assert real_gap.old_gc_active or real_gap.old_gc_count > 0
    print("  [Self-Test 2 PASS] Verified 4-miss recycled-gap escape separates real vs broken suppression.")

    # 3. Legacy hardcoded HELIX_MIN_FREE_RESERVE_REGIONS cap in hysteresisFloor MUST overshoot reserve
    broken_cap = HelixHeapPacingSim(
        min_heap_bytes=16 << 30,
        max_heap_bytes=16 << 30,
        region_size=8 << 20,
        cores=16,
        broken_fixed_reserve_cap=True,
    )
    for i in range(1890):
        broken_cap.old_regions.append(OldRegionSim(i + 1, 7 << 20, pinned=False))
    broken_cap.recompute_free_regions()
    broken_cap.update_old_trigger_after_major_gc()
    reserve_16g = broken_cap.min_free_reserve_regions()
    assert broken_cap.old_trigger_min_regions >= broken_cap.committed - reserve_16g, (
        "Self-test 3 failed: expected legacy fixed cap to exceed committed - reserveR!"
    )
    fixed_cap = HelixHeapPacingSim(
        min_heap_bytes=16 << 30,
        max_heap_bytes=16 << 30,
        region_size=8 << 20,
        cores=16,
    )
    for i in range(1890):
        fixed_cap.old_regions.append(OldRegionSim(i + 1, 7 << 20, pinned=False))
    fixed_cap.recompute_free_regions()
    fixed_cap.update_old_trigger_after_major_gc()
    assert fixed_cap.old_trigger_min_regions <= fixed_cap.committed - reserve_16g - 2, (
        f"Fixed hysteresisFloor {fixed_cap.old_trigger_min_regions} still exceeds cap!"
    )
    print(
        f"  [Self-Test 3 PASS] Caught legacy fixed-reserve hysteresisFloor overshoot "
        f"(legacy={broken_cap.old_trigger_min_regions} >= nonStallMax={broken_cap.committed - reserve_16g} "
        f"vs fixed={fixed_cap.old_trigger_min_regions} <= {fixed_cap.committed - reserve_16g - 2})."
    )

    # 4. Broken recycled-gap proactive trigger suppression MUST trigger proactive_gc_wasted_gaps > 0
    broken_thrash = HelixHeapPacingSim(
        min_heap_bytes=8 << 20,
        max_heap_bytes=8 << 20,
        region_size=256 << 10,
        cores=8,
        broken_no_gap_suppression=True,
    )
    for i in range(26):
        broken_thrash.old_regions.append(OldRegionSim(i + 1, 12 * 1024, pinned=True))
    broken_thrash.recompute_free_regions()
    broken_thrash.run_full_stw()
    assert broken_thrash.recycled_gap_bytes >= 4 << 20
    broken_thrash.allocate_small_burst(4, alloc_rate_bps=50e6, survival_ratio=0.05)
    assert broken_thrash.proactive_gc_wasted_gaps > 0, (
        "Self-test 4 failed: broken gap suppression did not waste freshly published recycled gaps!"
    )
    print(
        f"  [Self-Test 4 PASS] Caught broken recycled-gap trigger suppression: "
        f"proactive_gc_wasted_gaps={broken_thrash.proactive_gc_wasted_gaps}"
    )

    # 5. Legacy yCount == 0 denominator `committed` (instead of `availR = youngR + freeR`)
    # MUST miss the initRatio pacing trigger entirely when Old/Humongous occupancy
    # precedes Young GC #1, delaying Young #1 until the emergency `free <= reserveR + 2`
    # floor and causing partial CSet truncation (>200 un-evacuated Young regions),
    # whereas fixed `availR` triggers proactively with ample headroom and evacuates
    # 100% of Young Eden in a single clean pass.
    broken_init = HelixHeapPacingSim(
        min_heap_bytes=16 << 30,
        max_heap_bytes=16 << 30,
        region_size=8 << 20,
        cores=16,
        broken_init_young_committed_denom=True,
    )
    for i in range(1574):
        broken_init.old_regions.append(OldRegionSim(i + 1, 1600 << 10, pinned=False))
    broken_init.recompute_free_regions()
    broken_init.update_old_trigger_after_major_gc()
    broken_init.allocate_small_burst(368, alloc_rate_bps=800e6, survival_ratio=0.38)
    reserve_init = broken_init.min_free_reserve_regions()
    assert (
        broken_init.partial_young_cset_events > 0
        and broken_init.min_free_regions_seen <= reserve_init + 2
    ), (
        f"Self-test 5 failed: expected legacy yCount==0 committed denominator to hit "
        f"emergency floor & partial CSet truncation (partial={broken_init.partial_young_cset_events}, "
        f"minFree={broken_init.min_free_regions_seen}, reserve={reserve_init})!"
    )
    fixed_init = HelixHeapPacingSim(
        min_heap_bytes=16 << 30,
        max_heap_bytes=16 << 30,
        region_size=8 << 20,
        cores=16,
    )
    for i in range(1574):
        fixed_init.old_regions.append(OldRegionSim(i + 1, 1600 << 10, pinned=False))
    fixed_init.recompute_free_regions()
    fixed_init.update_old_trigger_after_major_gc()
    fixed_init.allocate_small_burst(368, alloc_rate_bps=800e6, survival_ratio=0.38)
    assert (
        fixed_init.full_gc_count == 0
        and fixed_init.emergency_pin_events == 0
        and fixed_init.stall_young_gc_count == 0
        and fixed_init.partial_young_cset_events == 0
        and fixed_init.min_free_regions_seen >= reserve_init + 100
    ), (
        f"Fixed yCount==0 availR denominator degraded: full={fixed_init.full_gc_count}, "
        f"stalls={fixed_init.stall_young_gc_count}, partial={fixed_init.partial_young_cset_events}, "
        f"minFree={fixed_init.min_free_regions_seen}"
    )
    print(
        f"  [Self-Test 5 PASS] Caught legacy yCount==0 committed-denom emergency-floor & partial-CSet "
        f"(legacy partial={broken_init.partial_young_cset_events}/minFree={broken_init.min_free_regions_seen} "
        f"vs fixed partial={fixed_init.partial_young_cset_events}/minFree={fixed_init.min_free_regions_seen})."
    )

    # 6. Legacy dynamic tenuring without cohort-retention awareness blindly
    # climbs to age 8 on 12 GB long-lived cache workloads (low 1% overall Eden
    # survival, 95% age-1+ retention), causing ~4x Survivor copying
    # amplification, whereas mortality-aware tenuring snaps back to age 2.
    broken_ret = HelixHeapPacingSim(
        min_heap_bytes=12 << 30,
        max_heap_bytes=12 << 30,
        region_size=8 << 20,
        cores=16,
        broken_no_cohort_retention=True,
        survivor_retention_override=0.95,
    )
    fixed_ret = HelixHeapPacingSim(
        min_heap_bytes=12 << 30,
        max_heap_bytes=12 << 30,
        region_size=8 << 20,
        cores=16,
        survivor_retention_override=0.95,
    )
    for _ in range(25):
        broken_ret.allocate_small_burst(512, alloc_rate_bps=4e9, survival_ratio=0.01, old_death_ratio=0.30)
        fixed_ret.allocate_small_burst(512, alloc_rate_bps=4e9, survival_ratio=0.01, old_death_ratio=0.30)
    assert broken_ret.young_gc_count >= 5 and fixed_ret.young_gc_count >= 5, (
        f"Self-test 6 vacuous: broken_ygc={broken_ret.young_gc_count}, fixed_ygc={fixed_ret.young_gc_count}"
    )
    assert fixed_ret.total_young_copied_bytes > 0, (
        "Self-test 6 vacuous: fixed_ret copied 0 bytes!"
    )
    assert broken_ret.max_tenuring_seen == HELIX_MAX_PROMOTION_AGE, (
        f"Self-test 6 failed: expected broken tenuring to climb to 8, got {broken_ret.max_tenuring_seen}"
    )
    assert fixed_ret.tenuring_threshold == HELIX_PROMOTION_AGE, (
        f"Self-test 6 failed: expected cohort-retention check to hold tenuring at 2, got {fixed_ret.tenuring_threshold}"
    )
    assert broken_ret.total_young_copied_bytes >= fixed_ret.total_young_copied_bytes * 2, (
        f"Self-test 6 failed: expected >=2x copying amplification without cohort retention "
        f"(broken={broken_ret.total_young_copied_bytes}, fixed={fixed_ret.total_young_copied_bytes})"
    )
    print(
        f"  [Self-Test 6 PASS] Caught 12G immortal-cache 4x Survivor copying amplification "
        f"(broken maxTenure={broken_ret.max_tenuring_seen}, copied={broken_ret.total_young_copied_bytes // (1 << 20)}MB "
        f"vs fixed tenure={fixed_ret.tenuring_threshold}, copied={fixed_ret.total_young_copied_bytes // (1 << 20)}MB)."
    )

    # 7. Adversarial bimodal distribution (400 x 64 KiB sparse + 8,600 x 1.6 MiB
    # denser regions on >= 2 GiB heap): legacy uncapped-final-group + fixed
    # groupSize blows past 256 MiB on Group 31 (~870 MiB), whereas unified
    # strict-cap HOH enforces <= 256 MiB on ALL 32 groups while maximizing
    # sparse-first compaction yield.
    def _build_bimodal_sim(broken_flag: bool) -> HelixHeapPacingSim:
        sim = HelixHeapPacingSim(
            min_heap_bytes=9512 * (2 << 20),
            max_heap_bytes=9512 * (2 << 20),
            region_size=2 << 20,
            cores=16,
            broken_uncapped_last_group=broken_flag,
        )
        sim.old_regions = [
            OldRegionSim(
                region_id=i + 1,
                live_bytes=(64 << 10) if i < 400 else (1638 << 10),
                pinned=False,
            )
            for i in range(9000)
        ]
        sim.recompute_free_regions()
        return sim

    broken_bm = _build_bimodal_sim(True)
    fixed_bm = _build_bimodal_sim(False)
    broken_plan = broken_bm.grouping_construct_groups()
    fixed_plan = fixed_bm.grouping_construct_groups()
    broken_max_grp = max(sum(r.live_bytes for r in g) for g in broken_plan.groups)
    fixed_max_grp = max(sum(r.live_bytes for r in g) for g in fixed_plan.groups)
    assert broken_max_grp > HELIX_OLD_GROUP_MAX_LIVE_BYTES * 2, (
        f"Self-test 7 failed: expected broken bimodal Group 31 > 512 MiB, got {broken_max_grp // (1 << 20)} MiB"
    )
    assert len(fixed_plan.groups) == HELIX_MAX_GROUPS, (
        f"Self-test 7 failed: expected 32 groups, got {len(fixed_plan.groups)}"
    )
    assert fixed_max_grp <= HELIX_OLD_GROUP_MAX_LIVE_BYTES, (
        f"Self-test 7 failed: fixed bimodal max group {fixed_max_grp // (1 << 20)} MiB > 256 MiB!"
    )
    assert fixed_plan.total_selected_regions >= 5400, (
        f"Self-test 7 failed: fixed bimodal selected only {fixed_plan.total_selected_regions} regions"
    )
    print(
        f"  [Self-Test 7 PASS] Caught bimodal Group-31 cap blowout "
        f"(broken maxGrp={broken_max_grp // (1 << 20)}MB vs fixed maxGrp={fixed_max_grp // (1 << 20)}MB, "
        f"groups={len(fixed_plan.groups)}, selected={fixed_plan.total_selected_regions})."
    )

    # 7b. < 2 GiB bimodal heap (1 GiB: 400 sparse 1-5% + 400 dense 70-84%, 128
    # free): legacy >= 2 GiB-only cap left < 2 GiB heaps uncapped (Group 1 =
    # 301 MiB > 256 MiB!), whereas continuous proportional cap
    # `clamp(totalHeapBytes >> 3, regionSize, 256 MiB)` caps every group at
    # <= 128 MiB (12.5% of heap) without breaking tight 512 MiB 92% snowball.
    def _build_sub2g_bimodal_sim(broken_flag: bool) -> HelixHeapPacingSim:
        sim = HelixHeapPacingSim(
            min_heap_bytes=1024 << 20,
            max_heap_bytes=1024 << 20,
            region_size=1 << 20,
            cores=8,
            broken_uncapped_last_group=broken_flag,
        )
        sim.old_regions = [
            OldRegionSim(
                region_id=i + 1,
                live_bytes=(
                    ((1 << 20) * (1 + (i * 4) // 399)) // 100
                    if i < 400
                    else ((1 << 20) * (70 + ((i - 400) * 14) // 399)) // 100
                ),
                pinned=False,
            )
            for i in range(800)
        ]
        sim.recompute_free_regions()
        return sim

    broken_sub2g = _build_sub2g_bimodal_sim(True).grouping_construct_groups()
    fixed_sub2g = _build_sub2g_bimodal_sim(False).grouping_construct_groups()
    broken_sub2g_max = max(sum(r.live_bytes for r in g) for g in broken_sub2g.groups)
    fixed_sub2g_max = max(sum(r.live_bytes for r in g) for g in fixed_sub2g.groups)
    assert broken_sub2g_max > HELIX_OLD_GROUP_MAX_LIVE_BYTES, (
        f"Self-test 7b failed: expected broken 1G bimodal max > 256 MiB, got {broken_sub2g_max // (1 << 20)} MiB"
    )
    assert fixed_sub2g_max <= (128 << 20), (
        f"Self-test 7b failed: fixed 1G bimodal max {fixed_sub2g_max // (1 << 20)} MiB > 128 MiB"
    )
    assert fixed_sub2g.total_selected_regions == 800, (
        f"Self-test 7b failed: expected 800 selected regions, got {fixed_sub2g.total_selected_regions}"
    )
    print(
        f"  [Self-Test 7b PASS] Caught < 2 GiB bimodal Group-1 blowout "
        f"(broken 1G maxGrp={broken_sub2g_max // (1 << 20)}MB > 256MB vs "
        f"fixed maxGrp={fixed_sub2g_max // (1 << 20)}MB <= 128MB, groups={len(fixed_sub2g.groups)})."
    )

    # 8. Caffeine WindowClimber-inspired fixed-point Young-ratio climber:
    #    Verify anchor rollback triggers immediately on regression (catching a
    #    broken no-rollback climber that lingers in a degraded basin) AND
    #    converges cleanly across 5% -> 75% -> 10% survival phase transitions.
    def _climber_phase_metrics(
        offset: int,
        base_surv: int,
        opt_offset: int,
        slope_scale: int = 3,
    ) -> Tuple[int, int, int]:
        dist = abs(offset - opt_offset)
        # Moving away from the workload's optimal Young offset raises pause
        # overhead and premature promotion deterministically in permille.
        pause_ov = min(1000, 50 + dist * slope_scale)
        promo = min(1000, 40 + (dist * slope_scale * 2) // 3)
        return base_surv, promo, pause_ov

    # 8a. Regression rollback contrast (broken no-rollback step climber vs real C climber)
    # Build a cliff landscape where offset <= 0 is healthy (score 959) and
    # offset > 0 enters a degraded basin (score 785): a naive step-only climber
    # that reverses with a damped step without anchor rollback stays stranded in
    # the degraded basin (+15), whereas real C WindowClimber snaps immediately
    # back to anchorOffsetPermille (0) and enters AUDIT.
    def _cliff_metrics(offset: int) -> Tuple[int, int, int]:
        if offset <= 0:
            return 50, 20, 40
        return 50, 350, 400

    naive_off = 0
    naive_step = HELIX_CLIMBER_INIT_STEP_PERMILLE
    naive_dir = HELIX_CLIMBER_DIR_GROW
    s0, p0, o0 = _cliff_metrics(naive_off)
    naive_prev = 1000 - ((s0 * 8 + p0 * 3 + o0 * 5) >> 4)
    naive_off += (1 if naive_dir == HELIX_CLIMBER_DIR_GROW else -1) * naive_step
    s1, p1, o1 = _cliff_metrics(naive_off)
    naive_cur = 1000 - ((s1 * 8 + p1 * 3 + o1 * 5) >> 4)
    if naive_cur + HELIX_CLIMBER_DEADBAND_PERMILLE < naive_prev:
        naive_dir = (
            HELIX_CLIMBER_DIR_SHRINK
            if naive_dir == HELIX_CLIMBER_DIR_GROW
            else HELIX_CLIMBER_DIR_GROW
        )
        naive_step = max(HELIX_CLIMBER_MIN_STEP_PERMILLE, naive_step // 2)
        naive_off += (1 if naive_dir == HELIX_CLIMBER_DIR_GROW else -1) * naive_step  # stranded at +15 in cliff!

    c_real = _HelixWindowClimberC()
    _POLICY_LIB.HelixPolicy_ClimberInit(ctypes.byref(c_real))
    off0 = int(_POLICY_LIB.HelixPolicy_ClimberObserve(ctypes.byref(c_real), s0, p0, o0))
    assert off0 == HELIX_CLIMBER_INIT_STEP_PERMILLE
    assert c_real.anchorOffsetPermille == 0
    pre_dir = c_real.direction
    pre_step = c_real.stepPermille
    s_reg, p_reg, o_reg = _cliff_metrics(off0)
    off_after_reg = int(
        _POLICY_LIB.HelixPolicy_ClimberObserve(ctypes.byref(c_real), s_reg, p_reg, o_reg)
    )
    assert naive_off > 0 and naive_off != c_real.anchorOffsetPermille, (
        f"Self-test 8a vacuous: naive climber unexpectedly escaped cliff ({naive_off})"
    )
    assert off_after_reg == 0, (
        f"Self-test 8a failed: expected anchor rollback to 0, got {off_after_reg}"
    )
    assert c_real.direction != pre_dir, "Self-test 8a failed: direction did not reverse!"
    assert c_real.stepPermille < pre_step, (
        f"Self-test 8a failed: step did not shrink ({pre_step} -> {c_real.stepPermille})!"
    )
    assert c_real.state == HELIX_CLIMBER_STATE_AUDIT, (
        f"Self-test 8a failed: expected AUDIT state after rollback, got {c_real.state}"
    )

    # 8b. 3-phase convergence (5% -> 75% -> 10% survival) across distinct optima
    c_phase = _HelixWindowClimberC()
    _POLICY_LIB.HelixPolicy_ClimberInit(ctypes.byref(c_phase))
    phases = [
        ("5%_ephemeral", 50, 105),
        ("75%_burst", 750, -105),
        ("10%_recovery", 100, 90),
    ]
    phase_anchors: List[int] = []
    for phase_name, surv_pm, opt_off in phases:
        cur_off = c_phase.offsetPermille
        for _ in range(32):
            s_pm, p_pm, o_pm = _climber_phase_metrics(cur_off, surv_pm, opt_off)
            cur_off = int(
                _POLICY_LIB.HelixPolicy_ClimberObserve(
                    ctypes.byref(c_phase), s_pm, p_pm, o_pm
                )
            )
            assert (
                -HELIX_CLIMBER_MAX_OFFSET_PERMILLE
                <= cur_off
                <= HELIX_CLIMBER_MAX_OFFSET_PERMILLE
            )
        assert abs(c_phase.anchorOffsetPermille - opt_off) <= 30, (
            f"Self-test 8b failed in {phase_name}: anchor={c_phase.anchorOffsetPermille} "
            f"too far from optimum {opt_off}"
        )
        phase_anchors.append(int(c_phase.anchorOffsetPermille))
    assert phase_anchors[0] > 60 and phase_anchors[1] < -60 and phase_anchors[2] > 50, (
        f"Self-test 8b failed to track phase reversals: anchors={phase_anchors}"
    )
    print(
        f"  [Self-Test 8 PASS] Verified WindowClimber anchor rollback "
        f"(step {pre_step}->{c_real.stepPermille}, state=AUDIT) and 3-phase "
        f"convergence (5%->{phase_anchors[0]:+d}, 75%->{phase_anchors[1]:+d}, "
        f"10%->{phase_anchors[2]:+d})."
    )

    # 9. Starved-nursery Old preference & OOM escalation negative self-test:
    #    Legacy `minRegionsNeeded >= 2` missed small-TLAB stalls at `free == reserve`,
    #    and legacy `stalls < 2` jumped straight to Full STW without trying a fresh Old GC.
    legacy_prefer_old = (1 >= 2) and (4 < 4) and (476 * 2 >= 512)
    assert not legacy_prefer_old, "Self-test 9a vacuous: legacy check unexpectedly triggered"
    p9 = _HelixStallOldPreferenceInputC(
        committed=512,
        maxRegions=512,
        oldR=476,
        evacYoungR=4,
        freeR=32,
        baseReserveR=32,
        activeStripes=4,
        minRegionsNeeded=1,
        forceOld=0,
        triedFreshOldThisStall=0,
        repeatedZeroReclaimOld=0,
        pad=0,
    )
    assert _POLICY_LIB.HelixPolicy_ShouldPreferOldOnStall(ctypes.byref(p9)) is True, (
        "Self-test 9a failed: starved nursery at free==reserve did not prefer Old GC"
    )
    # Pure-Young control (oldR == 0) must NEVER spuriously trigger Old GC.
    p9_young = _HelixStallOldPreferenceInputC(
        committed=512,
        maxRegions=512,
        oldR=0,
        evacYoungR=4,
        freeR=32,
        baseReserveR=32,
        activeStripes=4,
        minRegionsNeeded=1,
        forceOld=0,
        triedFreshOldThisStall=0,
        repeatedZeroReclaimOld=0,
        pad=0,
    )
    assert _POLICY_LIB.HelixPolicy_ShouldPreferOldOnStall(ctypes.byref(p9_young)) is False
    # Escalation self-test: stalls==2 with dead Old must force fresh Old GC, NOT Full STW,
    # and after forcedOldThisAlloc==1 or repeatedZeroReclaimOld==1 must bound cleanly to Full STW.
    e9 = _HelixAllocEscalationInputC(
        entryOldTarget=6,
        curOldGcCount=5,
        stalls=2,
        activeStripes=4,
        oldR=476,
        gcActiveOrPending=0,
        forcedOldThisAlloc=0,
        hasUsableRecycledGaps=0,
        repeatedZeroReclaimOld=0,
    )
    assert (
        _POLICY_LIB.HelixPolicy_ChooseAllocEscalation(ctypes.byref(e9))
        == HELIX_ESCALATE_STALL_FORCE_OLD
    )
    e9_rep = _HelixAllocEscalationInputC(
        entryOldTarget=6,
        curOldGcCount=5,
        stalls=2,
        activeStripes=4,
        oldR=476,
        gcActiveOrPending=0,
        forcedOldThisAlloc=0,
        hasUsableRecycledGaps=0,
        repeatedZeroReclaimOld=1,
    )
    assert (
        _POLICY_LIB.HelixPolicy_ChooseAllocEscalation(ctypes.byref(e9_rep))
        == HELIX_ESCALATE_FULL_STW
    )
    print(
        "  [Self-Test 9 PASS] Caught legacy starved-nursery small-TLAB Full-STW bypass; "
        "verified adaptive Old preference, fresh-Old escalation, and bounded 0-reclaim OOM exit."
    )

    # 10. Cold-start (youngGcCount == 0) nursery cap & 12G proportional PLAB slack:
    #     Legacy youngGcCount == 0 bypassed nurseryCapR (letting 12G accumulate 384+
    #     regions = 3+ GiB before calibration) and budgeted only `workers + ageSlack + 2 = 12`
    #     slack regions out of toSpaceBudget=440 (aborting with 49 open/frag regions).
    y10 = _HelixYoungTriggerInputC(
        committed=1536,
        maxRegions=1536,
        minRegions=1536,
        regionShift=23,  # 8 MiB regions (12 GiB fixed)
        regionSize=8 << 20,
        heapMaxBytes=12 << 30,
        youngR=128,      # 1 GiB (8.3% < 25% youngTriggerRatio!)
        freeR=1408,
        pinnedYoung=0,
        consecutiveYoungSkips=0,
        youngGcCount=0,
        youngSurvivalPermille=800,
        youngSurvivalPeakPermille=800,
        estimatedYoungGcNs=1_000_000,
        maxRecentYoungGcNs=1_000_000,
        youngAllocRateBps=0,
        youngTriggerRatio=0.25,
        minYoungRatio=0.25,
        maxYoungRatio=0.50,
        youngTriggerExplicit=0,
        maxYoungRatioExplicit=0,
        oldGcActive=0,
        hasUsableRecycledGaps=0,
        stressEvacEnabled=0,
        maxYoungCapRegions=0,
        softMaxCeiling=1536,
        climberOffsetPermille=0,
    )
    # Just below 1 GiB calibration cap (`youngR = 127 < 128`) MUST stay silent.
    y10.youngR = 127
    y10.freeR = 1536 - 127
    assert _POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y10)) is False, (
        "Self-test 10a failed: 12G cold-start spuriously fired below 1 GiB calibration cap"
    )
    # Exactly at 1 GiB calibration cap (`youngR = 128`) MUST trigger cycle #0.
    y10.youngR = 128
    y10.freeR = 1536 - 128
    assert _POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y10)) is True, (
        "Self-test 10a failed: 12G cold-start did not trigger at 1 GiB calibration cap"
    )
    # Explicit user `maxYoungCapRegions = 256` (> auto calib 128) MUST take precedence.
    y10.maxYoungCapRegions = 256
    assert _POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y10)) is False, (
        "Self-test 10a failed: explicit maxYoungCapRegions=256 overridden by auto calib cap"
    )
    y10.youngR = 256
    y10.freeR = 1536 - 256
    assert _POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y10)) is True, (
        "Self-test 10a failed: explicit maxYoungCapRegions=256 did not fire at 256"
    )
    b10_in = _HelixYoungBudgetInputC(
        committed=1536,
        freeNow=612,
        growableR=0,
        reserveR=96,
        youngSurvivalPermille=800,
        youngSurvivalPeakPermille=800,
        youngGcCount=0,
        normalWorkers=4,
        maxPromotionAge=8,
    )
    b10_out = _HelixYoungBudgetOutputC()
    _POLICY_LIB.HelixPolicy_ComputeYoungCSetBudget(
        ctypes.byref(b10_in), ctypes.byref(b10_out)
    )
    assert b10_out.estSurv == 1.0, (
        f"Self-test 10b failed: cold-start nearMaxCap estSurv={b10_out.estSurv} != 1.0"
    )
    assert b10_out.toSpaceBudgetCap == 440 and b10_out.maxYoungCSet == 397, (
        f"Self-test 10b failed: expected (cap=440, maxCSet=397), got ({b10_out.toSpaceBudgetCap}, {b10_out.maxYoungCSet})"
    )
    print(
        "  [Self-Test 10 PASS] Caught legacy 12G cold-start nursery-cap bypass & tiny PLAB slack "
        f"(coldStart 1GiB trigger=True, estSurv={b10_out.estSurv:.2f}, maxCSet={b10_out.maxYoungCSet}/{b10_out.toSpaceBudgetCap})."
    )


# =============================================================================
# Gate B: 7 Adversarial Multi-Cycle DES Scenarios (8M .. 128G) + Scenario 8 WindowClimber
# =============================================================================
def run_gate_b_scenarios() -> None:
    print(
        "\n=== [Pacing Gate B] 7 Adversarial Production Multi-Cycle DES Scenarios "
        "+ Scenario 8 WindowClimber ==="
    )
    header = (
        f"  {'Scenario':<40} {'Heap':>6} | {'YGC':>5} {'OGC':>4} {'Full':>4} {'OOM':>3} "
        f"| {'Tenure':>6} {'MaxGrp':>6} {'MinFree':>7}"
    )
    print(header)
    print("  " + "-" * (len(header) - 2))

    # Scenario 1: 32 MB tight fixed-cap survival jump 5% -> 75% -> 5%
    s1 = HelixHeapPacingSim(32 << 20, 32 << 20, 256 << 10, cores=8)
    s1_peak_during_jump = 0
    for cycle in range(60):
        surv = 0.05 if cycle < 20 else (0.75 if cycle < 30 else 0.05)
        s1.allocate_small_burst(24, alloc_rate_bps=120e6, survival_ratio=surv, old_death_ratio=0.60)
        if 20 <= cycle < 30:
            s1_peak_during_jump = max(s1_peak_during_jump, s1.young_survival_peak_permille)
        if cycle % 5 == 0:
            s1.kill_old_fraction(0.55)
    assert s1.oom_events == 0
    assert s1.full_gc_count == 0, f"S1 unexpected Full GC: {s1.full_gc_count}"
    assert s1_peak_during_jump >= 650, (
        f"S1 failed to observe 75% survival jump: peak_during_jump={s1_peak_during_jump}"
    )
    assert s1.young_survival_peak_permille <= 150, (
        f"S1 survival peak failed to decay back after burst: peak={s1.young_survival_peak_permille}"
    )
    assert s1.tenuring_threshold == 2, f"S1 expected tenuring==2 on 32MB heap, got {s1.tenuring_threshold}"
    _print_row("1. 32M_Tight_Survival_Jump_5_to_75", "32M", s1)

    # Scenario 2: 4 GB http4s /service container (4 cores, 2.5 GB/s burst) with
    # warm live Old cache + 16 MB Humongous session arrays injected mid-Old-Phase-4,
    # verifying genuine Phase-4 (old_gc_plan != None) preemptive YGC & Humongous
    # overlap with zero Full-STW collapse.
    s2 = HelixHeapPacingSim(4 << 30, 4 << 30, 2 << 20, cores=4)
    for wave in range(320):
        s2.allocate_small_burst(64, alloc_rate_bps=2.5e9, survival_ratio=0.38, old_death_ratio=0.35)
        if wave % 2 == 0:
            ok = s2.allocate_humongous(8, survival_ratio=0.38, old_death_ratio=0.35)  # 16 MB
            assert ok
        if wave % 2 == 1:
            s2.free_humongous(8)
        if wave % 12 == 0:
            s2.kill_old_fraction(0.25)
    assert s2.oom_events == 0
    assert s2.old_gc_count >= 1, f"S2 expected concurrent Old GC cycles, got {s2.old_gc_count}"
    assert s2.preemptive_ygc_during_old_phase4 >= 1, (
        f"S2 expected preemptive YGC during Phase 4 (old_gc_plan != None), got "
        f"phase4={s2.preemptive_ygc_during_old_phase4}, mark={s2.co_run_ygc_during_old_mark}"
    )
    assert s2.humongous_during_old_phase4 >= 1, (
        f"S2 expected 16MB Humongous during Phase 4 (old_gc_plan != None), got "
        f"phase4={s2.humongous_during_old_phase4}, mark={s2.humongous_during_old_mark}"
    )
    assert s2.full_gc_count == 0, f"S2 unexpected Full GC: {s2.full_gc_count}"
    assert s2.emergency_pin_events == 0, f"S2 unexpected emergency pin: {s2.emergency_pin_events}"
    _print_row("2. 4G_http4s_16M_Humongous_MidPhase4", "4G", s2)

    # Scenario 3: 128 GB / 64-core Pekko Actor burst (tenuring climbs 2 -> 8, drops back to 2)
    s3 = HelixHeapPacingSim(32 << 30, 128 << 30, 64 << 20, cores=64)
    for _ in range(35):
        s3.allocate_small_burst(64, alloc_rate_bps=8e9, survival_ratio=0.06, old_death_ratio=0.70)
    assert s3.max_tenuring_seen == HELIX_MAX_PROMOTION_AGE, (
        f"S3 dynamic tenuring expected to reach 8, got max={s3.max_tenuring_seen}"
    )
    for _ in range(10):
        s3.allocate_small_burst(64, alloc_rate_bps=8e9, survival_ratio=0.55, old_death_ratio=0.50)
        s3.kill_old_fraction(0.45)
    assert s3.tenuring_threshold == HELIX_PROMOTION_AGE, (
        f"S3 tenuring failed to drop to 2 under burst: {s3.tenuring_threshold}"
    )
    assert s3.oom_events == 0
    assert s3.full_gc_count == 0, f"S3 unexpected Full GC: {s3.full_gc_count}"
    _print_row("3. 128G_64C_Pekko_Actor_Tenuring", "128G", s3)

    # Scenario 4: 16 GB high-promotion Old fragmentation -> concurrent Old grouping
    s4 = HelixHeapPacingSim(16 << 30, 16 << 30, 8 << 20, cores=16)
    for wave in range(140):
        s4.allocate_small_burst(96, alloc_rate_bps=600e6, survival_ratio=0.40, old_death_ratio=0.55)
        if wave % 4 == 0:
            s4.kill_old_fraction(0.45)
    assert s4.oom_events == 0
    assert s4.full_gc_count == 0, f"S4 unexpected Full GC: {s4.full_gc_count}"
    assert s4.old_gc_count >= 1
    assert 1 <= s4.max_groups_in_cycle <= HELIX_MAX_GROUPS
    assert s4.total_old_regions_reclaimed > 0
    _print_row("4. 16G_HighPromo_Old_HOH_Grouping", "16G", s4)

    # Scenario 5: 8 MB tight VT pin-rescue recycled gaps + real 4-miss Humongous escape
    s5 = HelixHeapPacingSim(8 << 20, 8 << 20, 256 << 10, cores=8)
    for _ in range(26):
        s5.old_regions.append(OldRegionSim(s5.next_old_id, 12 * 1024, pinned=True))
        s5.next_old_id += 1
    s5.recompute_free_regions()
    s5.run_full_stw()
    assert s5.recycled_gap_bytes >= 4 << 20, (
        f"S5 expected >=4MB recycled gaps, got {s5.recycled_gap_bytes}"
    )
    published = s5.recycled_gap_bytes
    # Stream small allocations with proactive trigger polling -> must consume >=90%
    # of recycled gaps with ZERO proactive GC wipe!
    s5.allocate_small_burst(24, alloc_rate_bps=50e6, survival_ratio=0.05)
    assert s5.proactive_gc_wasted_gaps == 0, f"S5 wasted gaps: {s5.proactive_gc_wasted_gaps}"
    assert s5.recycled_gaps_consumed_total >= int(published * 0.90), (
        f"S5 under-consumed gaps: {s5.recycled_gaps_consumed_total} / {published}"
    )
    # Re-publish gaps, then issue 4 REAL allocate_humongous(1) calls:
    # misses 1..3 keep gap headroom usable (proactive Young & Old GC stay
    # suppressed and recycled_gap_bytes stays intact), miss 4 lifts suppression,
    # lets Init-Young tenure swept pinned Young back to Old (HelixYoungGC.c:1165-1170),
    # and genuinely resumes proactive Old GC!
    s5.run_full_stw()
    published2 = s5.recycled_gap_bytes
    assert published2 >= 4 << 20
    assert len(s5.swept_pinned_young) == 26
    assert s5.has_usable_recycled_gap_headroom() is True
    old_before = s5.old_gc_count
    for m in range(4):
        assert s5.allocate_humongous(1, survival_ratio=0.05, old_death_ratio=0.0)
        if m < 3:
            assert s5.recycled_gap_misses == m + 1
            assert s5.recycled_gap_bytes == published2
            assert len(s5.swept_pinned_young) == 26
            assert s5.has_usable_recycled_gap_headroom() is True
            assert s5.old_gc_count == old_before and not s5.old_gc_active
    assert s5.has_usable_recycled_gap_headroom() is False
    assert s5.recycled_gap_bytes == 0
    assert len(s5.swept_pinned_young) == 0
    assert len(s5.old_regions) == 26
    assert s5.old_gc_active or s5.old_gc_count > old_before, (
        f"S5 miss #4 failed to resume proactive Old GC (active={s5.old_gc_active}, "
        f"old_gc_count={s5.old_gc_count}, old={len(s5.old_regions)}, hum={s5.humongous_regions})"
    )
    assert s5.proactive_gc_wasted_gaps == 0
    _print_row("5. 8M_Tight_VT_PinRescue_RecycledGaps", "8M", s5)

    # Scenario 6: 64 GB oscillating sawtooth phase transitions + 32 MB Humongous spikes
    s6 = HelixHeapPacingSim(16 << 30, 64 << 30, 32 << 20, cores=32)
    for wave in range(50):
        surv = 0.08 if (wave % 10) < 6 else 0.65
        s6.allocate_small_burst(48, alloc_rate_bps=3e9, survival_ratio=surv, old_death_ratio=0.60)
        if wave % 7 == 0:
            assert s6.allocate_humongous(1, survival_ratio=surv, old_death_ratio=0.60)
        if wave % 7 == 3:
            s6.free_humongous(1)
        if wave % 4 == 0:
            s6.kill_old_fraction(0.45)
    assert s6.oom_events == 0
    assert s6.full_gc_count == 0, f"S6 unexpected Full GC: {s6.full_gc_count}"
    _print_row("6. 64G_Sawtooth_PhaseShift_Humongous", "64G", s6)

    # Scenario 7: 16 GB tight multi-group Hand-Over-Hand expansion (need_hoh_scale == True)
    s7 = HelixHeapPacingSim(16 << 30, 16 << 30, 8 << 20, cores=16)
    for i in range(1600):
        s7.old_regions.append(
            OldRegionSim(i + 1, (3600 << 10) + ((i % 7) * (200 << 10)), pinned=False)
        )
    s7.next_old_id = 1601
    s7.young_eden_regions = 328
    s7.recompute_free_regions()
    plan7 = s7.grouping_construct_groups()
    assert 4 <= len(plan7.groups) <= HELIX_MAX_GROUPS, (
        f"S7 expected multi-group HOH expansion (4..32 groups), got {len(plan7.groups)}"
    )
    assert plan7.total_selected_regions >= 1200, (
        f"S7 HOH grouping selected too few fragmented regions: {plan7.total_selected_regions}"
    )
    s7.start_old_gc(old_death_ratio=0.10, proactive=True)
    s7.drain_old_gc_sync()
    assert s7.oom_events == 0 and s7.full_gc_count == 0
    assert s7.free_regions >= 800, f"S7 HOH Old GC failed to reclaim free space: free={s7.free_regions}"
    _print_row("7. 16G_Tight_MultiGroup_HOH_Expansion", "16G", s7)

    # Scenario 8: Real C WindowClimber closed-loop multi-phase (5% -> 75% -> 10%
    # survival) + genuine sub-shift gentle drift verifying periodic PROBE escape,
    # single-spike immunity, flat-noise non-drift, & ApplyClimberYoungTarget
    # wall clamping (including min>max, 0, INT32_MIN/MAX, UINT32_MAX, .5 ties).
    c8 = _HelixWindowClimberC()
    _POLICY_LIB.HelixPolicy_ClimberInit(ctypes.byref(c8))
    seen_probe_state = False
    seen_audit_state = False
    min_y, max_y, base_y = 64, 512, 256

    def _run_climber_phase(
        surv_pm: int, opt_off: int, steps: int
    ) -> Tuple[List[int], List[int]]:
        nonlocal seen_probe_state, seen_audit_state
        offs: List[int] = []
        targets: List[int] = []
        for _ in range(steps):
            dist = abs(c8.offsetPermille - opt_off)
            pause_ov = min(1000, 45 + dist * 3)
            promo_pm = min(1000, 30 + dist * 2)
            nxt = int(
                _POLICY_LIB.HelixPolicy_ClimberObserve(
                    ctypes.byref(c8), surv_pm, promo_pm, pause_ov
                )
            )
            if c8.state == HELIX_CLIMBER_STATE_PROBE:
                seen_probe_state = True
            if c8.state == HELIX_CLIMBER_STATE_AUDIT:
                seen_audit_state = True
            tgt = int(
                _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(
                    base_y, min_y, max_y, nxt
                )
            )
            assert min_y <= tgt <= max_y
            offs.append(nxt)
            targets.append(tgt)
        return offs, targets

    offs_p1, tgts_p1 = _run_climber_phase(50, 120, 40)
    assert c8.anchorOffsetPermille >= 90, f"S8 Phase 1 failed to expand: {c8.anchorOffsetPermille}"
    assert tgts_p1[-1] > base_y
    # Tail after convergence stays within +/- probe step around anchor (span <= 2 * probe step)
    p1_tail_span = max(offs_p1[20:]) - min(offs_p1[20:])
    assert p1_tail_span <= HELIX_CLIMBER_PROBE_STEP_PERMILLE * 2, (
        f"S8 Phase 1 tail oscillated excessively: span={p1_tail_span}, tail={offs_p1[20:]}"
    )

    offs_p2, tgts_p2 = _run_climber_phase(750, -120, 40)
    assert c8.anchorOffsetPermille <= -90, f"S8 Phase 2 failed to shrink: {c8.anchorOffsetPermille}"
    assert tgts_p2[-1] < base_y
    p2_tail_span = max(offs_p2[20:]) - min(offs_p2[20:])
    assert p2_tail_span <= HELIX_CLIMBER_PROBE_STEP_PERMILLE * 2, (
        f"S8 Phase 2 tail oscillated excessively: span={p2_tail_span}"
    )

    offs_p3, tgts_p3 = _run_climber_phase(100, 105, 40)
    assert c8.anchorOffsetPermille >= 75, f"S8 Phase 3 failed to re-expand: {c8.anchorOffsetPermille}"
    assert tgts_p3[-1] > base_y

    # Genuine gentle sub-shift drift while settled at anchor=0 (aScore=800):
    # true score at 0 drops gently by -24 (< SHIFT_THRESHOLD=50) to 776 while
    # moving positive rises linearly (+9 at +15, peaking at +120 with score 848).
    # Symmetric EWMA must smoothly decay anchorScore from 788 -> 776 so periodic
    # PROBE escapes without any majorDrop reset (catches stale-anchor livelock!).
    c_drift = _HelixWindowClimberC()
    _POLICY_LIB.HelixPolicy_ClimberInit(ctypes.byref(c_drift))
    c_drift.offsetPermille = 0
    c_drift.anchorOffsetPermille = 0
    c_drift.anchorScorePermille = 800
    c_drift.prevScorePermille = 800
    c_drift.sampleCount = 12
    c_drift.stableCount = 1
    c_drift.regressedSteps = 2
    c_drift.stepPermille = HELIX_CLIMBER_MIN_STEP_PERMILLE
    c_drift.direction = HELIX_CLIMBER_DIR_SHRINK
    drift_entered_probe = False
    for _ in range(45):
        off_cur = int(c_drift.offsetPermille)
        # Map desired score(off) = 848 - abs(off - 120)*3//5 into (surv, promo, pause)
        target_score = max(0, min(1000, 848 - (abs(off_cur - 120) * 3) // 5))
        # Using surv = promo = pause = 1000 - target_score yields exact target_score
        metric = 1000 - target_score
        _POLICY_LIB.HelixPolicy_ClimberObserve(
            ctypes.byref(c_drift), metric, metric, metric
        )
        if c_drift.state == HELIX_CLIMBER_STATE_PROBE:
            drift_entered_probe = True
    assert drift_entered_probe, "S8 gentle drift did not invoke PROBE!"
    assert abs(c_drift.anchorOffsetPermille - 120) <= 25, (
        f"S8 gentle sub-shift drift failed to escape via EWMA+PROBE: "
        f"anchor={c_drift.anchorOffsetPermille}, aScore={c_drift.anchorScorePermille}"
    )

    # Single lucky outlier stability at settled anchor (catches upward-only ratchet):
    # settled at 0 (score 900); one transient +35 spike (935) followed by normal 900
    # must NOT ratchet anchorScore above 900+DEADBAND or cause offset thrashing.
    c_spike = _HelixWindowClimberC()
    _POLICY_LIB.HelixPolicy_ClimberInit(ctypes.byref(c_spike))
    c_spike.offsetPermille = 0
    c_spike.anchorOffsetPermille = 0
    c_spike.anchorScorePermille = 900
    c_spike.prevScorePermille = 900
    c_spike.sampleCount = 12
    c_spike.stableCount = 1
    c_spike.regressedSteps = 2
    c_spike.stepPermille = HELIX_CLIMBER_MIN_STEP_PERMILLE
    assert _POLICY_LIB.HelixPolicy_ClimberObserve(ctypes.byref(c_spike), 65, 65, 65) == 0
    assert c_spike.anchorScorePermille <= 900 + HELIX_CLIMBER_DEADBAND_PERMILLE, (
        f"S8 upward-only ratchet poisoned anchorScore: {c_spike.anchorScorePermille}"
    )
    for _ in range(5):
        assert _POLICY_LIB.HelixPolicy_ClimberObserve(ctypes.byref(c_spike), 100, 100, 100) == 0
        assert c_spike.state == HELIX_CLIMBER_STATE_CLIMB
        assert c_spike.stepPermille == HELIX_CLIMBER_MIN_STEP_PERMILLE
    assert c_spike.anchorScorePermille <= 905, (
        f"S8 anchorScore failed to decay back toward 900: {c_spike.anchorScorePermille}"
    )

    # Flat zero-gradient plateau with alternating sub-deadband noise (800 / 792
    # over 100 steps, plus short-horizon 800 / 790 CLIMB-B rebound guard):
    # must NOT drift monotonically into the +/-150 boundary wall!
    c_flat = _HelixWindowClimberC()
    _POLICY_LIB.HelixPolicy_ClimberInit(ctypes.byref(c_flat))
    for i in range(100):
        m = 200 if (i % 2 == 0) else 208  # score 800 / 792 (8-permille noise)
        _POLICY_LIB.HelixPolicy_ClimberObserve(ctypes.byref(c_flat), m, m, m)
    assert abs(c_flat.anchorOffsetPermille) <= HELIX_CLIMBER_INIT_STEP_PERMILLE, (
        f"S8 flat alternating noise drifted anchor: {c_flat.anchorOffsetPermille}"
    )

    # Direct non-vacuous ApplyClimberYoungTarget wall, edge, and .5 tie-rounding checks
    assert _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(512, 64, 512, 150) == 512
    assert _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(64, 64, 512, -150) == 64
    assert _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(10, 64, 512, 0) == 64
    assert _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(1000, 64, 512, 0) == 512
    assert _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(100, 200, 50, 150) == 50
    assert _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(100, 0, 0, 150) == 0
    assert _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget((1 << 32) - 1, 0, (1 << 32) - 1, 150) == (1 << 32) - 1
    assert _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(1000, 100, 2000, -(1 << 31)) == 850
    assert _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(1000, 100, 2000, (1 << 31) - 1) == 1150
    assert _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(10, 0, 100, 50) == 11   # 10.5 -> 11
    assert _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(10, 0, 100, -50) == 10  # 9.5 -> 10

    assert seen_probe_state and seen_audit_state, (
        f"S8 vacuous: probe={seen_probe_state}, audit={seen_audit_state}"
    )

    # Scenario 9: Scale-invariant starved-nursery & multi-core OOM escalation sweep
    # across 8M/1C .. 128G/64C (post-TAMS high-Old -> 0 Full STW; 100%-live -> bounded exit).
    s9_geometries = [
        ("8M/1C", 64, 64, 1),
        ("16M/2C", 128, 128, 2),
        ("128M/4C", 512, 512, 4),
        ("512M/8C", 1024, 1024, 8),
        ("16G/64C", 8192, 8192, 16),
        ("128G/64C", 2048, 2048, 16),
    ]
    for label, comm, max_r, stripes in s9_geometries:
        res_r = int(_POLICY_LIB.HelixPolicy_MinFreeReserveForCommitted(comm, max_r))
        cap_r = int(_POLICY_LIB.HelixPolicy_ComputeStarvedNurseryCap(comm, stripes))
        active_cap = int(_POLICY_LIB.HelixPolicy_ComputeMaxActiveStalls(stripes))
        assert 2 <= cap_r <= 32, f"S9 {label}: cap={cap_r} out of [2, 32]"
        assert 8 <= active_cap <= 16, f"S9 {label}: activeCap={active_cap} out of [8, 16]"
        old_r = comm - res_r - min(cap_r, comm - res_r - 1)
        evac_y = comm - res_r - old_r
        assert old_r * 2 >= comm and evac_y <= cap_r
        pref = _HelixStallOldPreferenceInputC(
            committed=comm,
            maxRegions=max_r,
            oldR=old_r,
            evacYoungR=evac_y,
            freeR=res_r,
            baseReserveR=res_r,
            activeStripes=stripes,
            minRegionsNeeded=1,
            forceOld=0,
            triedFreshOldThisStall=0,
            repeatedZeroReclaimOld=0,
            pad=0,
        )
        assert _POLICY_LIB.HelixPolicy_ShouldPreferOldOnStall(ctypes.byref(pref)) is True, (
            f"S9 {label}: failed to prefer Old GC at free==reserve (cap={cap_r})"
        )
        # Simulate worst-case 100%-live OOM loop: must force at most 1 Old GC and reach Full STW
        # in <= active_cap + 1 steps (zero livelock).
        stalls = 0
        forced = 0
        steps = 0
        while True:
            steps += 1
            assert steps <= active_cap + 2, f"S9 {label}: OOM escalation exceeded bound ({steps})"
            esc = _HelixAllocEscalationInputC(
                entryOldTarget=2,
                curOldGcCount=1,
                stalls=stalls,
                activeStripes=stripes,
                oldR=old_r,
                gcActiveOrPending=1 if stalls < active_cap else 0,
                forcedOldThisAlloc=forced,
                hasUsableRecycledGaps=0,
                repeatedZeroReclaimOld=0,
            )
            act = int(_POLICY_LIB.HelixPolicy_ChooseAllocEscalation(ctypes.byref(esc)))
            if act == HELIX_ESCALATE_STALL_NORMAL:
                stalls += 1
            elif act == HELIX_ESCALATE_STALL_FORCE_OLD:
                assert forced == 0, f"S9 {label}: forced Old GC more than once!"
                forced = 1
                stalls += 1
            else:
                assert act == HELIX_ESCALATE_FULL_STW
                assert forced == 1, f"S9 {label}: reached Full STW without forcing fresh Old GC!"
                break

    # Scenario 10: Cold-start calibration cap & 100%-live near-cap To-Space safety
    # across 4G / 8G / 12G / 32G / 64G fixed heaps (plus 128M / 1G non-clamped checks).
    s10_geoms = [
        ("4G", 2048, 21, 4 << 30, 512),     # 2M reg -> 1 GiB = 512 reg
        ("8G", 2048, 22, 8 << 30, 256),     # 4M reg -> 1 GiB = 256 reg
        ("12G", 1536, 23, 12 << 30, 128),   # 8M reg -> 1 GiB = 128 reg
        ("32G", 8192, 22, 32 << 30, 512),   # 4M reg -> 2 GiB = 512 reg
        ("64G", 8192, 23, 64 << 30, 512),   # 8M reg -> 4 GiB = 512 reg
    ]
    for lbl, comm, rshift, hbytes, exp_calib_r in s10_geoms:
        reg_sz = 1 << rshift
        y_cold = _HelixYoungTriggerInputC(
            committed=comm,
            maxRegions=comm,
            minRegions=comm,
            regionShift=rshift,
            regionSize=reg_sz,
            heapMaxBytes=hbytes,
            youngR=exp_calib_r - 1,
            freeR=comm - (exp_calib_r - 1),
            pinnedYoung=0,
            consecutiveYoungSkips=0,
            youngGcCount=0,
            youngSurvivalPermille=800,
            youngSurvivalPeakPermille=800,
            estimatedYoungGcNs=1_000_000,
            maxRecentYoungGcNs=1_000_000,
            youngAllocRateBps=0,
            youngTriggerRatio=0.25,
            minYoungRatio=0.25,
            maxYoungRatio=0.50,
            youngTriggerExplicit=0,
            maxYoungRatioExplicit=0,
            oldGcActive=0,
            hasUsableRecycledGaps=0,
            stressEvacEnabled=0,
            maxYoungCapRegions=0,
            softMaxCeiling=comm,
            climberOffsetPermille=0,
        )
        # Just-below-cap negative control (ensures no unconditional cycle-#0 trigger).
        assert _POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y_cold)) is False, (
            f"S10 {lbl}: cold-start spuriously fired below cap at {exp_calib_r - 1} regions"
        )
        y_cold.youngR = exp_calib_r
        y_cold.freeR = comm - exp_calib_r
        assert _POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y_cold)) is True, (
            f"S10 {lbl}: cold-start calibration failed at {exp_calib_r} regions"
        )
        # Explicit user cap smaller than calib cap must STILL be honored on cycle #0.
        y_cold.maxYoungCapRegions = max(8, exp_calib_r // 4)
        y_cold.youngR = y_cold.maxYoungCapRegions - 1
        y_cold.freeR = comm - y_cold.youngR
        assert _POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y_cold)) is False, (
            f"S10 {lbl}: explicit maxYoungCapRegions={y_cold.maxYoungCapRegions} fired early at -1"
        )
        y_cold.youngR = y_cold.maxYoungCapRegions
        y_cold.freeR = comm - y_cold.youngR
        assert _POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y_cold)) is True, (
            f"S10 {lbl}: explicit maxYoungCapRegions={y_cold.maxYoungCapRegions} ignored on cycle #0"
        )
        res_r = int(_POLICY_LIB.HelixPolicy_MinFreeReserveForCommitted(comm, comm))
        free_now = comm // 2
        b_in = _HelixYoungBudgetInputC(
            committed=comm,
            freeNow=free_now,
            growableR=0,
            reserveR=res_r,
            youngSurvivalPermille=100,
            youngSurvivalPeakPermille=100,
            youngGcCount=0,
            normalWorkers=8,
            maxPromotionAge=8,
        )
        b_out = _HelixYoungBudgetOutputC()
        _POLICY_LIB.HelixPolicy_ComputeYoungCSetBudget(
            ctypes.byref(b_in), ctypes.byref(b_out)
        )
        assert b_out.estSurv == 1.0, f"S10 {lbl}: estSurv={b_out.estSurv} != 1.0"
        # Verify 100%-live + 6.25% frag + chasing-worker slack fits strictly in toSpaceBudgetCap.
        demand = b_out.maxYoungCSet + (b_out.maxYoungCSet >> 4) + (8 * 2 + 6 + 2)
        assert demand <= b_out.toSpaceBudgetCap <= free_now, (
            f"S10 {lbl}: 100%-live demand {demand} > toSpaceBudget {b_out.toSpaceBudgetCap}"
        )

    # Scenario 11: Multi-Pulse 120%..200% Square-Wave, Post-Idle Dilution
    # Immunity, Peak-Hold Valley, Redline Zero-Abort & <=99% 2-Cycle Snap-Back
    assert _POLICY_LIB.HelixPolicy_Isqrt64((1 << 64) - 1) == 0xFFFFFFFF
    # 30s idle + 100ms pulse: active window must measure 100ms, not 30.1s (301x dilution).
    act_ns = int(
        _POLICY_LIB.HelixPolicy_ActiveBurstElapsedNs(
            30_100_000_000, 0, 30_000_000_000, 100_000
        )
    )
    assert act_ns == 100_000_000, f"S11 active burst window diluted: {act_ns}"
    env_c = _POLICY_LIB._HelixPulseEnvelopeC(envRateBps=0, holdTicks=0, reserved0=0)
    pulse_bps = 2_000_000_000  # 2.0 GB/s (200% pulse)
    _POLICY_LIB.HelixPolicy_UpdatePulseEnvelope(
        ctypes.byref(env_c), pulse_bps, 3, 600, 240
    )
    assert env_c.envRateBps == (pulse_bps * 3) // 4 and env_c.holdTicks == 3
    _POLICY_LIB.HelixPolicy_UpdatePulseEnvelope(
        ctypes.byref(env_c), pulse_bps, 3, 600, 240
    )
    assert env_c.envRateBps >= (pulse_bps * 15) // 16  # >= 93.75% in 2 YGCs
    peak_env = int(env_c.envRateBps)
    # Valley drop with healthy host RAM holds peak across inter-pulse gap:
    _POLICY_LIB.HelixPolicy_UpdatePulseEnvelope(ctypes.byref(env_c), 0, 3, 600, 240)
    assert env_c.envRateBps == peak_env and env_c.holdTicks == 2
    # Tight host RAM (< 240 permille) collapses holdTicks = 0 immediately:
    _POLICY_LIB.HelixPolicy_UpdatePulseEnvelope(ctypes.byref(env_c), 0, 3, 120, 240)
    assert env_c.holdTicks == 0 and env_c.envRateBps < peak_env
    # Steady-state plateau convergence (no inst-1 asymptote pinning holdTicks):
    for steady_inst, n_ticks in ((8, 20), (1_000_000_000, 32)):
        st_env = _POLICY_LIB._HelixPulseEnvelopeC(envRateBps=0, holdTicks=0, reserved0=0)
        for _ in range(n_ticks):
            _POLICY_LIB.HelixPolicy_UpdatePulseEnvelope(
                ctypes.byref(st_env), steady_inst, 3, 600, 240
            )
        assert st_env.envRateBps == steady_inst and st_env.holdTicks == 0, (
            f"S11 steady plateau failed to converge: inst={steady_inst} "
            f"env={st_env.envRateBps} hold={st_env.holdTicks}"
        )
    # Anti-windup PI saturation freeze at softMaxCeiling:
    pi_i = ctypes.c_int32(0)
    for _ in range(10):
        sm = int(
            _POLICY_LIB.HelixPolicy_StepElasticSoftMaxPi(
                ctypes.byref(pi_i), 180, 32, 200, 350, 50
            )
        )
        assert sm == 200
    assert pi_i.value == 0, f"S11 anti-windup failed to freeze integral at ceiling: {pi_i.value}"
    # Redline 1000-permille CSet cap & global reclaimProgressEpoch Full-STW gate:
    z_red = int(_POLICY_LIB.HelixPolicy_ClassifyPressureZone(14, 8, 24, 0))
    assert z_red == 2  # HELIX_PRESSURE_REDLINE
    assert int(_POLICY_LIB.HelixPolicy_ComputeElasticYoungCSetCap(z_red, 14, 8, 150)) == 6
    esc_prog = _HelixAllocEscalationInputC(
        entryOldTarget=4,
        curOldGcCount=5,
        stalls=32,
        activeStripes=4,
        oldR=200,
        gcActiveOrPending=1,
        forcedOldThisAlloc=1,
        hasUsableRecycledGaps=0,
        repeatedZeroReclaimOld=2,
    )
    assert (
        int(_POLICY_LIB.HelixPolicy_ChooseElasticAllocEscalation(ctypes.byref(esc_prog), 10, 14))
        == HELIX_ESCALATE_STALL_NORMAL
    )
    assert (
        int(_POLICY_LIB.HelixPolicy_ChooseElasticAllocEscalation(ctypes.byref(esc_prog), 10, 10))
        == HELIX_ESCALATE_FULL_STW
    )
    # 2-cycle clean snap-back heals 850‰ overload scar at <=99% steady load in 4 cycles:
    streak_c = ctypes.c_uint32(0)
    inst_c = ctypes.c_uint32(0)
    ewma_c = ctypes.c_uint64(400)
    peak_c = ctypes.c_uint64(850)
    reg_sz = 256 << 10
    for _ in range(4):
        _POLICY_LIB.HelixPolicy_UpdateYoungSurvivalMetricsElastic(
            10,
            ewma_c.value,
            peak_c.value,
            ctypes.byref(streak_c),
            0,
            16,
            reg_sz,
            (16 * reg_sz * 40) // 1000,
            0,
            0,
            ctypes.byref(inst_c),
            ctypes.byref(ewma_c),
            ctypes.byref(peak_c),
        )
    assert peak_c.value <= 130, f"S11 scar healing too slow after 4 clean cycles: {peak_c.value}"
    # Scenario 11b: 1000% (10x) square-wave hardening (TB proactive growth,
    # Humongous Redline pacing separation, and 256-core progressBudget scaling):
    tb_comm = 4096
    for _ in range(6):
        tb_comm += int(
            _POLICY_LIB.HelixPolicy_ComputeProactiveYoungGrowStep(
                tb_comm, 8192, 128 << 20
            )
        )
    assert tb_comm == 8192, f"S11b 1TiB proactive growth failed to converge in 6 steps: {tb_comm}"
    assert int(_POLICY_LIB.HelixPolicy_ComputeProactiveYoungGrowStep(256, 1024, 1 << 20)) == 256
    assert int(_POLICY_LIB.HelixPolicy_ComputeProactiveYoungGrowStep(16384, 32768, 128 << 20)) == 1024
    assert int(_POLICY_LIB.HelixPolicy_ComputeRedlinePaceSlices(524288, 16, 8, 250)) == 16
    assert int(_POLICY_LIB.HelixPolicy_ComputeRedlinePaceSlices(524288, 10, 8, 250)) == 32
    assert int(_POLICY_LIB.HelixPolicy_ComputeRedlinePaceSlices(1 << 20, 16, 8, 250)) == 17
    assert int(_POLICY_LIB.HelixPolicy_ComputeRedlinePaceSlices(16 << 20, 16, 8, 250)) == 47
    assert int(_POLICY_LIB.HelixPolicy_ComputeRedlinePaceSlices(16 << 20, 10, 8, 250)) == 94
    assert int(_POLICY_LIB.HelixPolicy_ComputeRedlinePaceSlices(32 << 20, 10, 8, 250)) == 128
    assert int(_POLICY_LIB.HelixPolicy_ComputeProgressBudget(1, 1)) == 64
    assert int(_POLICY_LIB.HelixPolicy_ComputeProgressBudget(8, 32)) == 64
    assert int(_POLICY_LIB.HelixPolicy_ComputeProgressBudget(16, 64)) == 128
    assert int(_POLICY_LIB.HelixPolicy_ComputeProgressBudget(16, 128)) == 256
    assert int(_POLICY_LIB.HelixPolicy_ComputeProgressBudget(16, 256)) == 512
    assert int(_POLICY_LIB.HelixPolicy_ComputeProgressBudget(16, 1024)) == 512

    # Scenario 12: A heap being filled (nearly everything survives) promotes on
    # the first copy, and stops doing so once survival drops.
    s12 = HelixHeapPacingSim(
        1 << 30, 16 << 30, 1 << 20, cores=8, survivor_retention_override=1.0
    )
    for _ in range(12):
        s12.allocate_small_burst(256, alloc_rate_bps=2e9, survival_ratio=0.99, old_death_ratio=0.0)
    assert s12.min_tenuring_seen == 1 and s12.tenuring_threshold == 1, (
        f"S12 expected tenuring==1 while filling, got {s12.tenuring_threshold}"
    )
    s12.survivor_retention_override = None
    for _ in range(6):
        s12.allocate_small_burst(256, alloc_rate_bps=2e9, survival_ratio=0.10, old_death_ratio=0.0)
    assert s12.tenuring_threshold >= HELIX_PROMOTION_AGE, (
        f"S12 tenuring failed to leave 1 after filling: {s12.tenuring_threshold}"
    )
    assert s12.oom_events == 0
    _print_row("12. 16G_Filling_Then_Steady", "16G", s12)

    print(
        "  [Gate B PASS] All 7 multi-cycle production DES scenarios + Scenario 8 "
        "WindowClimber + Scenario 9 scale-invariant stall escalation (8M/1C..128G/64C) "
        "+ Scenario 10 large-heap cold-start calibration & To-Space slack (4G..64G) "
        "+ Scenario 11 multi-pulse 120%..200% square-wave & <=99% snap-back + Scenario 12 heap filling passed "
        f"(S2 Phase-4 preemptYGC={s2.preemptive_ygc_during_old_phase4} "
        f"[mark={s2.co_run_ygc_during_old_mark}], "
        f"Phase-4 hum={s2.humongous_during_old_phase4} "
        f"[mark={s2.humongous_during_old_mark}], "
        f"S8 climber P1={offs_p1[-1]:+d}/P2={offs_p2[-1]:+d}/P3={offs_p3[-1]:+d}/gentleDrift={c_drift.anchorOffsetPermille:+d}, "
        "0 OOM, 0 Full-STW collapse)."
    )


def _print_row(name: str, heap_lbl: str, s: HelixHeapPacingSim) -> None:
    t_range = f"{s.min_tenuring_seen}..{s.max_tenuring_seen}"
    print(
        f"  {name:<40} {heap_lbl:>6} | {s.young_gc_count:>5} {s.old_gc_count:>4} "
        f"{s.full_gc_count:>4} {s.oom_events:>3} | {t_range:>6} {s.max_groups_in_cycle:>6} "
        f"{s.min_free_regions_seen:>7}"
    )


# =============================================================================
# Gate C: Hypothesis RuleBasedStateMachine Adversarial Phase-Transition Fuzzer
# =============================================================================
GATE_C_COVERAGE: Dict[str, int] = {
    "traces": 0,
    "old_gc_traces": 0,
    "hysteresis_floor_checks": 0,
    "fixed_cap_traces": 0,
    "recycled_gap_cycles": 0,
    "recycled_gap_escapes": 0,
    "tenuring_climb_traces": 0,
}


class HelixPacingStateMachine(RuleBasedStateMachine):
    """Stateful Hypothesis fuzzer exploring adversarial multi-cycle workload phase shifts."""

    @initialize(
        config=st.sampled_from([
            (32 << 20, 32 << 20, 256 << 10, 8),
            (64 << 20, 256 << 20, 1 << 20, 8),
            (512 << 20, 4 << 30, 2 << 20, 16),
            (4 << 30, 4 << 30, 2 << 20, 16),
            (4 << 30, 16 << 30, 8 << 20, 16),
            (16 << 30, 16 << 30, 8 << 20, 16),
            (16 << 30, 64 << 30, 32 << 20, 32),
            (32 << 30, 128 << 30, 64 << 20, 64),
        ]),
        young_bounds=st.sampled_from([
            (0.25, 0.50),
            (0.15, 0.40),
            (0.20, 0.50),
            (0.30, 0.55),
        ]),
    )
    def init_heap(
        self,
        config: Tuple[int, int, int, int],
        young_bounds: Tuple[float, float],
    ) -> None:
        min_b, max_b, reg_b, cores = config
        min_yr, max_yr = young_bounds
        self.sim = HelixHeapPacingSim(
            min_b,
            max_b,
            reg_b,
            cores=cores,
            min_young_ratio=min_yr,
            max_young_ratio=max_yr,
            max_young_ratio_explicit=(max_yr != HELIX_DEFAULT_MAX_YOUNG_RATIO),
        )
        self.active_hum_spans: List[int] = []
        GATE_C_COVERAGE["traces"] += 1
        if min_b == max_b:
            GATE_C_COVERAGE["fixed_cap_traces"] += 1
        self._seen_old_gc = False
        self._seen_tenuring_climb = False

    def _burst_regions(self, pct: int) -> int:
        # Scale burst size proportionally to committed regions so 4G..128G heaps
        # genuinely traverse multiple Young & Old GC cycles within 35..55 steps.
        return max(1, (self.sim.committed * pct) // 100)

    @rule(
        burst_pct=st.integers(min_value=8, max_value=32),
        rate_mb_s=st.integers(min_value=200, max_value=4000),
        surv_pct=st.integers(min_value=2, max_value=22),
    )
    def ephemeral_wave(self, burst_pct: int, rate_mb_s: int, surv_pct: int) -> None:
        self.sim.allocate_small_burst(
            self._burst_regions(burst_pct),
            alloc_rate_bps=rate_mb_s * 1e6,
            survival_ratio=surv_pct / 100.0,
            old_death_ratio=0.50,
        )

    @rule(
        burst_pct=st.integers(min_value=12, max_value=30),
        surv_pct=st.integers(min_value=38, max_value=72),
    )
    def survival_jump_burst(self, burst_pct: int, surv_pct: int) -> None:
        # Keep steady live set within provisioned envelope (<= 48% of max_heap)
        if self.sim.total_live_bytes() > int(self.sim.max_heap_bytes * 0.45):
            self.sim.kill_old_fraction(0.60)
        self.sim.allocate_small_burst(
            self._burst_regions(burst_pct),
            alloc_rate_bps=800e6,
            survival_ratio=surv_pct / 100.0,
            old_death_ratio=0.55,
        )

    @rule(span=st.integers(min_value=1, max_value=4))
    def humongous_inject(self, span: int) -> None:
        if (
            (self.sim.humongous_regions + span) * self.sim.region_size
            > int(self.sim.max_heap_bytes * 0.12)
        ):
            return
        ok = self.sim.allocate_humongous(span, survival_ratio=0.15, old_death_ratio=0.50)
        if ok:
            self.active_hum_spans.append(span)

    @rule()
    def humongous_release(self) -> None:
        if self.active_hum_spans:
            span = self.active_hum_spans.pop(0)
            self.sim.free_humongous(span)

    @rule(death_pct=st.integers(min_value=30, max_value=80))
    def old_death_wave(self, death_pct: int) -> None:
        self.sim.kill_old_fraction(death_pct / 100.0)

    @rule(
        fill_pct=st.integers(min_value=68, max_value=92),
        live_pct=st.integers(min_value=20, max_value=70),
    )
    def high_old_occupancy_hysteresis_step(self, fill_pct: int, live_pct: int) -> None:
        """Directly exercise fixed-cap / high-occupancy Old hysteresisFloor & grouping."""
        s = self.sim
        if s.old_gc_active:
            s.drain_old_gc_sync()
        # In real C, Old occupancy grows via Young GC promotion (or Humongous
        # allocations that poll young triggers at young >= availR/2); flush any
        # pending Young regions before synthesizing post-major-GC Old occupancy
        # so we do not teleport free_regions below an uncollected nursery.
        if s.young_region_count() > 0 and not s.has_usable_recycled_gap_headroom():
            s.run_young_gc(survival_ratio=0.10, proactive=True)
        target_old = (s.committed * fill_pct) // 100
        # Keep within available free regions while respecting both reserve and
        # To-Space headroom for any surviving Young regions so we never
        # synthetically teleport free_regions below an existing nursery.
        keep_free = max(
            s.min_free_reserve_regions() + 4,
            s.young_region_count() + 4,
        )
        max_add = max(s.free_regions - keep_free, 0)
        add = min(max(target_old - len(s.old_regions), 0), max_add)
        per_live = (s.region_size * live_pct) // 100
        for _ in range(add):
            s.old_regions.append(OldRegionSim(s.next_old_id, per_live, pinned=False))
            s.next_old_id += 1
        s.recompute_free_regions()
        s.update_old_trigger_after_major_gc()
        if s.old_trigger_min_regions > 0:
            GATE_C_COVERAGE["hysteresis_floor_checks"] += 1

    @rule(miss_count=st.integers(min_value=0, max_value=4))
    def pin_rescue_recycled_gap_cycle(self, miss_count: int) -> None:
        """Exercise pin-swept recycledGaps consumption + 4-miss unfit Humongous escape."""
        s = self.sim
        if s.old_gc_active:
            s.drain_old_gc_sync()
        # Inject synthetic pinned sparse Old regions so post-Full-STW free_regions
        # drops below min_free_target (committed // 4), genuinely triggering
        # pin-aware dead sweep, gap consumption, and the 4-miss Humongous escape,
        # then release pins cleanly so subsequent rules stay provisioned.
        pin_target = max((s.committed * 4) // 5, 4)
        # Leave >= 5 free regions (still far below min_free_target >= 16 on all
        # Gate C configs) so all 4 Humongous miss allocations can actually execute.
        max_add = max(s.free_regions - 5, 0)
        added_ids = set()
        for _ in range(min(pin_target, max_add)):
            rid = s.next_old_id
            s.old_regions.append(OldRegionSim(rid, max(s.region_size // 16, 4096), pinned=True))
            added_ids.add(rid)
            s.next_old_id += 1
        s.recompute_free_regions()
        if not added_ids:
            return
        s.run_full_stw(explicit=True)
        if s.recycled_gap_bytes >= s.tlab_min_refill_size:
            GATE_C_COVERAGE["recycled_gap_cycles"] += 1
            if s.recycled_gap_bytes >= 2 * s.region_size:
                s.allocate_small_burst(1, alloc_rate_bps=200e6, survival_ratio=0.05)
            for _ in range(miss_count):
                if s.recycled_gap_bytes >= s.tlab_min_refill_size and s.free_regions >= 1:
                    if s.allocate_humongous(1, survival_ratio=0.05):
                        self.active_hum_spans.append(1)
            if miss_count == HELIX_UNFIT_MISS_THRESHOLD and not s.has_usable_recycled_gap_headroom():
                GATE_C_COVERAGE["recycled_gap_escapes"] += 1
        # Unpin & drop synthetic pinned regions so subsequent rules stay provisioned
        if s.old_gc_active:
            s.drain_old_gc_sync()
        s.old_regions = [r for r in s.old_regions if r.region_id not in added_ids]
        s.swept_pinned_young = [r for r in s.swept_pinned_young if r.region_id not in added_ids]
        s.last_young_pinned_regions = len(s.swept_pinned_young)
        s.recycled_gap_bytes = 0
        s.recycled_gap_misses = 0
        s.recompute_free_regions()
        s.update_old_trigger_after_major_gc()

    @rule()
    def check_grouping_feasibility(self) -> None:
        plan = self.sim.grouping_construct_groups()
        assert len(plan.groups) <= self.sim.max_groups
        total_heap_bytes = self.sim.committed * self.sim.region_size
        if self.sim.max_groups >= 4:
            prop_cap = max(total_heap_bytes >> 3, self.sim.region_size)
            group_live_cap = min(prop_cap, HELIX_OLD_GROUP_MAX_LIVE_BYTES)
        else:
            group_live_cap = 1 << 62
        for idx, g in enumerate(plan.groups):
            grp_live = sum(r.live_bytes for r in g)
            max_single = max(r.live_bytes for r in g)
            assert grp_live <= max(group_live_cap, max_single), (
                f"Group {idx} live bytes ({grp_live}) breached cap ({group_live_cap})!"
            )
        eligible = [
            r
            for r in self.sim.old_regions
            if (not r.pinned)
            and r.live_bytes > 0
            and (r.live_bytes / float(self.sim.region_size)) < self.sim.live_threshold
        ]
        if eligible and self.sim.free_regions > 0:
            assert len(plan.groups) >= 1, (
                "Grouping selected 0 groups despite eligible Old regions & free space!"
            )
            assert plan.total_selected_regions >= 1

    @invariant()
    def inv_region_accounting_conservation(self) -> None:
        s = self.sim
        used = s.young_region_count() + len(s.old_regions) + s.humongous_regions
        assert s.min_regions <= s.committed <= s.max_regions
        assert used + s.free_regions == s.committed
        assert s.free_regions >= 0
        assert 0 <= s.last_young_pinned_regions <= s.young_region_count()
        assert s.oom_events == 0
        if s.old_gc_count > 0 and not self._seen_old_gc:
            self._seen_old_gc = True
            GATE_C_COVERAGE["old_gc_traces"] += 1
        if s.max_tenuring_seen > HELIX_PROMOTION_AGE and not self._seen_tenuring_climb:
            self._seen_tenuring_climb = True
            GATE_C_COVERAGE["tenuring_climb_traces"] += 1

    @invariant()
    def inv_tenuring_bounds(self) -> None:
        s = self.sim
        min_age = max(min(s.max_promotion_age, HELIX_PROMOTION_AGE), HELIX_MIN_PROMOTION_AGE)
        # A heap being filled promotes on the first copy.
        if s.tenuring_threshold == 1 and min_age > 1:
            assert s.committed >= 64 and s.young_survival_permille >= 850
            return
        assert min_age <= s.tenuring_threshold <= s.max_promotion_age
        if s.young_gc_count > 0 and (s.committed < 64 or s.young_survival_permille >= 350):
            assert s.tenuring_threshold == min_age

    @invariant()
    def inv_no_proactive_gap_thrashing(self) -> None:
        assert self.sim.proactive_gc_wasted_gaps == 0

    @invariant()
    def inv_old_trigger_reachable_before_stall(self) -> None:
        s = self.sim
        reserve_r = s.min_free_reserve_regions()
        if s.committed > reserve_r + 2 and s.old_trigger_min_regions > 0:
            assert s.old_trigger_min_regions <= s.committed - reserve_r - 2, (
                f"oldTriggerMinRegions ({s.old_trigger_min_regions}) exceeds non-stall cap "
                f"committed({s.committed}) - reserve({reserve_r}) - 2!"
            )

    @invariant()
    def inv_no_unjustified_full_gc_collapse(self) -> None:
        assert self.sim.unjustified_full_gc_count == 0, (
            f"Pacing collapse! Triggered unjustified Full STW GC with live set <= 55% "
            f"and pinned <= 25%: committed={self.sim.committed}/{self.sim.max_regions}, "
            f"young={self.sim.young_region_count()}, old={len(self.sim.old_regions)}, "
            f"hum={self.sim.humongous_regions}, free={self.sim.free_regions}, "
            f"oldTriggerMin={self.sim.old_trigger_min_regions}, "
            f"baseOld={self.sim.compute_base_old_trigger_regions()}"
        )


def run_gate_c_only(quick: bool) -> None:
    for k in GATE_C_COVERAGE:
        GATE_C_COVERAGE[k] = 0
    max_examples = 80 if quick else 150
    step_count = 45 if quick else 55
    print(
        f"\n=== [Pacing Gate C] Hypothesis RuleBasedStateMachine Fuzzer "
        f"(examples={max_examples}, steps={step_count}) ==="
    )
    run_state_machine_as_test(
        HelixPacingStateMachine,
        settings=settings(
            max_examples=max_examples,
            stateful_step_count=step_count,
            derandomize=True,
            database=None,
            deadline=None,
            suppress_health_check=[HealthCheck.too_slow],
            verbosity=Verbosity.quiet,
        ),
    )
    assert GATE_C_COVERAGE["traces"] >= max_examples, (
        f"Gate C vacuous: executed traces={GATE_C_COVERAGE['traces']} < {max_examples}"
    )
    # Non-vacuity coverage assertions: ensure Gate C actually exercised every
    # major subsystem instead of silently skipping them!
    assert GATE_C_COVERAGE["old_gc_traces"] >= 5, (
        f"Gate C vacuous: old_gc_traces={GATE_C_COVERAGE['old_gc_traces']} < 5"
    )
    assert GATE_C_COVERAGE["hysteresis_floor_checks"] >= 10, (
        f"Gate C vacuous: hysteresis_floor_checks={GATE_C_COVERAGE['hysteresis_floor_checks']} < 10"
    )
    assert GATE_C_COVERAGE["fixed_cap_traces"] >= 5, (
        f"Gate C vacuous: fixed_cap_traces={GATE_C_COVERAGE['fixed_cap_traces']} < 5"
    )
    assert GATE_C_COVERAGE["recycled_gap_cycles"] >= 5, (
        f"Gate C vacuous: recycled_gap_cycles={GATE_C_COVERAGE['recycled_gap_cycles']} < 5"
    )
    assert GATE_C_COVERAGE["recycled_gap_escapes"] >= 2, (
        f"Gate C vacuous: recycled_gap_escapes={GATE_C_COVERAGE['recycled_gap_escapes']} < 2"
    )
    assert GATE_C_COVERAGE["tenuring_climb_traces"] >= 5, (
        f"Gate C vacuous: tenuring_climb_traces={GATE_C_COVERAGE['tenuring_climb_traces']} < 5"
    )
    print(
        f"  [Gate C PASS] Zero counterexamples across {GATE_C_COVERAGE['traces']} traces "
        f"(oldGCTraces={GATE_C_COVERAGE['old_gc_traces']}, "
        f"hysteresisChecks={GATE_C_COVERAGE['hysteresis_floor_checks']}, "
        f"fixedCapTraces={GATE_C_COVERAGE['fixed_cap_traces']}, "
        f"recycledGapCycles={GATE_C_COVERAGE['recycled_gap_cycles']}, "
        f"recycledGapEscapes={GATE_C_COVERAGE['recycled_gap_escapes']}, "
        f"tenuringClimbTraces={GATE_C_COVERAGE['tenuring_climb_traces']})."
    )


def run_gate_c2_climber_properties(quick: bool) -> None:
    # Gate C2: Hypothesis Property Tests for compiled C `HelixWindowClimber`
    # (bounds, determinism, anchor-rollback invariant, target-clamp monotonicity,
    # and phase-transition non-oscillation across 5% -> 75% -> 10% survival).
    climber_examples = 100 if quick else 200
    prop_settings = settings(
        max_examples=climber_examples,
        derandomize=True,
        database=None,
        deadline=None,
        suppress_health_check=[HealthCheck.too_slow],
        verbosity=Verbosity.quiet,
    )

    climber_cov = {"rollbacks": 0, "probes": 0, "phase_runs": 0}

    @given(
        samples=st.lists(
            st.tuples(
                st.one_of(
                    st.integers(min_value=0, max_value=1000),
                    st.integers(min_value=0, max_value=(1 << 32) - 1),
                    st.sampled_from([0, 1000, 1001, (1 << 29), (1 << 32) - 1]),
                ),
                st.one_of(
                    st.integers(min_value=0, max_value=1000),
                    st.integers(min_value=0, max_value=(1 << 32) - 1),
                    st.sampled_from([0, 1000, 1001, (1 << 32) - 1]),
                ),
                st.one_of(
                    st.integers(min_value=0, max_value=1000),
                    st.integers(min_value=0, max_value=(1 << 32) - 1),
                    st.sampled_from([0, 1000, 1001, (1 << 32) - 1]),
                ),
            ),
            min_size=1,
            max_size=40,
        )
    )
    @prop_settings
    def prop_climber_bounds_determinism_and_rollback(
        samples: List[Tuple[int, int, int]],
    ) -> None:
        c1 = _HelixWindowClimberC()
        c2 = _HelixWindowClimberC()
        _POLICY_LIB.HelixPolicy_ClimberInit(ctypes.byref(c1))
        _POLICY_LIB.HelixPolicy_ClimberInit(ctypes.byref(c2))
        for surv, promo, pause_ov in samples:
            pre_off = int(c1.offsetPermille)
            pre_anchor = int(c1.anchorOffsetPermille)
            pre_anchor_score = int(c1.anchorScorePermille)
            pre_step = int(c1.stepPermille)
            pre_dir = int(c1.direction)
            pre_state = int(c1.state)
            pre_samples = int(c1.sampleCount)

            o1 = int(
                _POLICY_LIB.HelixPolicy_ClimberObserve(
                    ctypes.byref(c1), surv, promo, pause_ov
                )
            )
            o2 = int(
                _POLICY_LIB.HelixPolicy_ClimberObserve(
                    ctypes.byref(c2), surv, promo, pause_ov
                )
            )
            # Determinism: bit-identical offset & internal state
            assert o1 == o2
            assert bytes(c1) == bytes(c2)
            # Strict bounds
            assert (
                -HELIX_CLIMBER_MAX_OFFSET_PERMILLE
                <= o1
                <= HELIX_CLIMBER_MAX_OFFSET_PERMILLE
            )
            assert (
                -HELIX_CLIMBER_MAX_OFFSET_PERMILLE
                <= c1.anchorOffsetPermille
                <= HELIX_CLIMBER_MAX_OFFSET_PERMILLE
            )
            assert (
                HELIX_CLIMBER_MIN_STEP_PERMILLE
                <= c1.stepPermille
                <= HELIX_CLIMBER_MAX_STEP_PERMILLE
            )
            assert 0 <= c1.anchorScorePermille <= 1000
            assert 0 <= c1.prevScorePermille <= 1000
            assert c1.state in (
                HELIX_CLIMBER_STATE_CLIMB,
                HELIX_CLIMBER_STATE_PROBE,
                HELIX_CLIMBER_STATE_AUDIT,
            )
            assert c1.direction in (
                HELIX_CLIMBER_DIR_SHRINK,
                HELIX_CLIMBER_DIR_GROW,
            )
            # Per-step movement bound: either rolled back to anchor or moved by <= MAX_STEP
            if o1 != pre_anchor:
                assert abs(o1 - pre_off) <= HELIX_CLIMBER_MAX_STEP_PERMILLE
            if c1.state == HELIX_CLIMBER_STATE_PROBE:
                climber_cov["probes"] += 1

            cs = min(surv, 1000)
            cp = min(promo, 1000)
            co = min(pause_ov, 1000)
            exp_score = 1000 - ((cs * 8 + cp * 3 + co * 5) >> 4)
            assert c1.prevScorePermille == exp_score

            # Anchor-rollback invariant on regression away from anchor
            if (
                pre_samples > 0
                and pre_state != HELIX_CLIMBER_STATE_AUDIT
                and pre_off != pre_anchor
                and exp_score + HELIX_CLIMBER_DEADBAND_PERMILLE < pre_anchor_score
            ):
                climber_cov["rollbacks"] += 1
                assert o1 == pre_anchor
                assert c1.anchorOffsetPermille == pre_anchor
                assert c1.direction != pre_dir
                assert c1.stepPermille <= pre_step
                if pre_step > HELIX_CLIMBER_MIN_STEP_PERMILLE:
                    assert c1.stepPermille < pre_step
                assert c1.state == HELIX_CLIMBER_STATE_AUDIT

    @given(
        base1=st.one_of(
            st.integers(min_value=0, max_value=100_000),
            st.sampled_from([0, 1, 1000, (1 << 31) - 1, (1 << 32) - 1]),
        ),
        base2=st.one_of(
            st.integers(min_value=0, max_value=100_000),
            st.sampled_from([0, 1, 1000, (1 << 31) - 1, (1 << 32) - 1]),
        ),
        min_y=st.one_of(
            st.integers(min_value=0, max_value=100_000),
            st.sampled_from([0, 1, (1 << 32) - 1]),
        ),
        max_y=st.one_of(
            st.integers(min_value=0, max_value=100_000),
            st.sampled_from([0, 1, (1 << 32) - 1]),
        ),
        off1=st.one_of(
            st.integers(min_value=-500, max_value=500),
            st.sampled_from([-(1 << 31), -150, 0, 150, (1 << 31) - 1]),
        ),
        off2=st.one_of(
            st.integers(min_value=-500, max_value=500),
            st.sampled_from([-(1 << 31), -150, 0, 150, (1 << 31) - 1]),
        ),
    )
    @prop_settings
    def prop_apply_climber_target_monotonic_clamp(
        base1: int, base2: int, min_y: int, max_y: int, off1: int, off2: int
    ) -> None:
        r1 = int(
            _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(base1, min_y, max_y, off1)
        )
        r2 = int(
            _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(base1, min_y, max_y, off2)
        )
        rb = int(
            _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(base2, min_y, max_y, off1)
        )
        r0 = int(
            _POLICY_LIB.HelixPolicy_ApplyClimberYoungTarget(base1, min_y, max_y, 0)
        )
        assert r1 <= max_y
        assert r2 <= max_y
        assert rb <= max_y
        assert r0 <= max_y
        if min_y <= max_y:
            assert min_y <= r1 <= max_y
            assert min_y <= r2 <= max_y
            assert min_y <= rb <= max_y
            assert min_y <= r0 <= max_y
            if base1 < min_y:
                assert r0 == min_y
            elif base1 > max_y:
                assert r0 == max_y
            else:
                assert r0 == base1
        else:
            assert r1 == max_y
            assert r2 == max_y
            assert rb == max_y
            assert r0 == max_y
        if off1 <= off2:
            assert r1 <= r2
        if base1 <= base2:
            assert r1 <= rb

    @given(
        opt1=st.integers(min_value=45, max_value=135),
        opt2=st.integers(min_value=-135, max_value=-45),
        opt3=st.integers(min_value=45, max_value=135),
        noise_amp=st.integers(min_value=0, max_value=8),
    )
    @prop_settings
    def prop_climber_phase_transition_non_oscillation(
        opt1: int, opt2: int, opt3: int, noise_amp: int
    ) -> None:
        climber_cov["phase_runs"] += 1
        c = _HelixWindowClimberC()
        _POLICY_LIB.HelixPolicy_ClimberInit(ctypes.byref(c))
        phase_specs = [(50, opt1), (750, opt2), (100, opt3)]
        for surv_pm, opt_off in phase_specs:
            tail: List[int] = []
            anchor_tail: List[int] = []
            # The anchor settles after at most 52 samples of a phase over the
            # whole input space (91 * 91 * 91 * 9 phase triples checked), so
            # the steady tail starts behind that: 48 samples cut off a late
            # but converged climber, for example (46, -131, 120) with noise 1.
            for step in range(72):
                dist = abs(c.offsetPermille - opt_off)
                jitter = noise_amp if (step % 2 == 0) else 0
                pause_ov = min(1000, 40 + dist * 3 + jitter)
                promo_pm = min(1000, 30 + dist * 2)
                off = int(
                    _POLICY_LIB.HelixPolicy_ClimberObserve(
                        ctypes.byref(c), surv_pm, promo_pm, pause_ov
                    )
                )
                assert (
                    -HELIX_CLIMBER_MAX_OFFSET_PERMILLE
                    <= off
                    <= HELIX_CLIMBER_MAX_OFFSET_PERMILLE
                )
                if c.state == HELIX_CLIMBER_STATE_PROBE:
                    climber_cov["probes"] += 1
                if step >= 54:
                    tail.append(off)
                    anchor_tail.append(int(c.anchorOffsetPermille))
            # Converged near phase optimum and non-oscillating in steady tail
            assert len(tail) == len(anchor_tail) and len(tail) >= 16
            assert abs(c.anchorOffsetPermille - opt_off) <= 30, (
                f"Phase optimum {opt_off} not tracked: anchor={c.anchorOffsetPermille}"
            )
            assert (
                max(anchor_tail) - min(anchor_tail)
            ) <= HELIX_CLIMBER_PROBE_STEP_PERMILLE, (
                f"Anchor oscillated in steady tail: anchor_tail={anchor_tail}"
            )
            max_dev_from_anchor = max(
                abs(o - a) for o, a in zip(tail, anchor_tail)
            )
            assert max_dev_from_anchor <= HELIX_CLIMBER_PROBE_STEP_PERMILLE, (
                f"Steady tail deviated from anchor by {max_dev_from_anchor} > "
                f"{HELIX_CLIMBER_PROBE_STEP_PERMILLE}: tail={tail}, anchors={anchor_tail}"
            )
            # Rule out sustained limit cycles: settled climber must hold
            # motionless at anchorOffsetPermille for a full >= PROBE_INTERVAL-1
            # consecutive run (rejects period-2/4/6 oscillation witnesses).
            max_anchor_run = 0
            cur_run = 0
            for o, a in zip(tail, anchor_tail):
                if o == a:
                    cur_run += 1
                    if cur_run > max_anchor_run:
                        max_anchor_run = cur_run
                else:
                    cur_run = 0
            assert max_anchor_run >= HELIX_CLIMBER_PROBE_INTERVAL - 1, (
                f"Climber sustained limit-cycle oscillation (max_anchor_run={max_anchor_run} "
                f"< {HELIX_CLIMBER_PROBE_INTERVAL - 1}): tail={tail}, anchors={anchor_tail}"
            )

    @given(
        base_metric=st.integers(min_value=100, max_value=800),
        jitter_pm=st.integers(min_value=4, max_value=8),
    )
    @prop_settings
    def prop_climber_flat_noise_no_wall_drift(
        base_metric: int, jitter_pm: int
    ) -> None:
        c = _HelixWindowClimberC()
        _POLICY_LIB.HelixPolicy_ClimberInit(ctypes.byref(c))
        settled_anchors: List[int] = []
        for step in range(100):
            m = base_metric if (step % 2 == 0) else (base_metric + jitter_pm)
            _POLICY_LIB.HelixPolicy_ClimberObserve(ctypes.byref(c), m, m, m)
            if step >= 6:
                settled_anchors.append(int(c.anchorOffsetPermille))
        assert abs(c.anchorOffsetPermille) <= HELIX_CLIMBER_INIT_STEP_PERMILLE, (
            f"Flat sub-deadband noise drifted anchor over 100 steps: {c.anchorOffsetPermille}"
        )
        assert len(set(settled_anchors)) == 1, (
            f"Flat sub-deadband noise ratcheted anchor after warmup: {settled_anchors[:12]}..{settled_anchors[-6:]}"
        )

    esc_cov = {"prefer_old": 0, "force_old": 0, "full_stw": 0}
    esc_examples = 500 if quick else 1000
    esc_settings = settings(
        max_examples=esc_examples,
        derandomize=True,
        database=None,
        deadline=None,
        suppress_health_check=[HealthCheck.too_slow],
        verbosity=Verbosity.quiet,
    )

    @given(
        committed=st.integers(min_value=16, max_value=65536),
        extra_max=st.integers(min_value=0, max_value=4096),
        old_frac=st.one_of(
            st.integers(min_value=0, max_value=100),
            st.integers(min_value=50, max_value=95),
        ),
        evac_y=st.one_of(
            st.integers(min_value=0, max_value=24),
            st.integers(min_value=0, max_value=6),
        ),
        free_delta=st.one_of(
            st.integers(min_value=-8, max_value=8),
            st.integers(min_value=-4, max_value=0),
        ),
        stripes=st.integers(min_value=0, max_value=64),
        min_reg=st.integers(min_value=1, max_value=4),
        stalls=st.one_of(
            st.integers(min_value=0, max_value=24),
            st.integers(min_value=2, max_value=20),
        ),
        gc_active=st.sampled_from([False, False, True]),
        forced_old=st.sampled_from([False, False, True]),
        has_gaps=st.sampled_from([False, False, True]),
        rep_zero=st.sampled_from([False, False, True]),
        cur_old=st.integers(min_value=0, max_value=100),
        target_delta=st.sampled_from([0, 1, 1, 2]),
    )
    @esc_settings
    def prop_stall_escalation_scale_invariants(
        committed: int,
        extra_max: int,
        old_frac: int,
        evac_y: int,
        free_delta: int,
        stripes: int,
        min_reg: int,
        stalls: int,
        gc_active: bool,
        forced_old: bool,
        has_gaps: bool,
        rep_zero: bool,
        cur_old: int,
        target_delta: int,
    ) -> None:
        max_r = committed + extra_max
        res_r = int(_POLICY_LIB.HelixPolicy_MinFreeReserveForCommitted(committed, max_r))
        cap_r = int(_POLICY_LIB.HelixPolicy_ComputeStarvedNurseryCap(committed, stripes))
        active_cap = int(_POLICY_LIB.HelixPolicy_ComputeMaxActiveStalls(stripes))
        assert 2 <= cap_r <= 32
        assert 8 <= active_cap <= 16
        old_r = (committed * old_frac) // 100
        free_r = max(0, res_r + free_delta)
        pref = _HelixStallOldPreferenceInputC(
            committed=committed,
            maxRegions=max_r,
            oldR=old_r,
            evacYoungR=evac_y,
            freeR=free_r,
            baseReserveR=res_r,
            activeStripes=stripes,
            minRegionsNeeded=min_reg,
            forceOld=0,
            triedFreshOldThisStall=0,
            repeatedZeroReclaimOld=1 if rep_zero else 0,
            pad=0,
        )
        got_pref = bool(_POLICY_LIB.HelixPolicy_ShouldPreferOldOnStall(ctypes.byref(pref)))
        if got_pref:
            esc_cov["prefer_old"] += 1
        if old_r == 0 or rep_zero or old_r * 2 < committed:
            assert not got_pref
        elif (min_reg >= 2 and evac_y < 4) or (free_r <= res_r and evac_y <= cap_r):
            assert got_pref
        else:
            assert not got_pref

        entry_target = cur_old + target_delta
        esc = _HelixAllocEscalationInputC(
            entryOldTarget=entry_target,
            curOldGcCount=cur_old,
            stalls=stalls,
            activeStripes=stripes,
            oldR=old_r,
            gcActiveOrPending=1 if gc_active else 0,
            forcedOldThisAlloc=1 if forced_old else 0,
            hasUsableRecycledGaps=1 if has_gaps else 0,
            repeatedZeroReclaimOld=1 if rep_zero else 0,
        )
        act = int(_POLICY_LIB.HelixPolicy_ChooseAllocEscalation(ctypes.byref(esc)))
        if act == HELIX_ESCALATE_STALL_FORCE_OLD:
            esc_cov["force_old"] += 1
        elif act == HELIX_ESCALATE_FULL_STW:
            esc_cov["full_stw"] += 1
        if stalls < 2 or (gc_active and stalls < active_cap):
            assert act == HELIX_ESCALATE_STALL_NORMAL
        elif (
            not forced_old
            and not has_gaps
            and old_r > 0
            and cur_old < entry_target
            and not rep_zero
        ):
            assert act == HELIX_ESCALATE_STALL_FORCE_OLD
        else:
            assert act == HELIX_ESCALATE_FULL_STW

    cold_cov = {"checked": 0, "calib_fired": 0, "near_cap_100": 0}

    @settings(
        max_examples=climber_examples,
        derandomize=True,
        database=None,
        deadline=None,
    )
    @given(
        comm=st.integers(min_value=64, max_value=8192),
        free_pct=st.integers(min_value=15, max_value=80),
        workers=st.integers(min_value=1, max_value=16),
        max_promo=st.integers(min_value=2, max_value=8),
        heap_gb=st.sampled_from([1, 4, 8, 12, 16, 32, 64]),
    )
    def prop_cold_start_and_plab_slack_invariants(
        comm: int,
        free_pct: int,
        workers: int,
        max_promo: int,
        heap_gb: int,
    ) -> None:
        cold_cov["checked"] += 1
        free_now = max(8, (comm * free_pct) // 100)
        res_r = int(_POLICY_LIB.HelixPolicy_MinFreeReserveForCommitted(comm, comm))
        b_in = _HelixYoungBudgetInputC(
            committed=comm,
            freeNow=free_now,
            growableR=0,
            reserveR=res_r,
            youngSurvivalPermille=100,
            youngSurvivalPeakPermille=100,
            youngGcCount=0,
            normalWorkers=workers,
            maxPromotionAge=max_promo,
        )
        b_out = _HelixYoungBudgetOutputC()
        _POLICY_LIB.HelixPolicy_ComputeYoungCSetBudget(
            ctypes.byref(b_in), ctypes.byref(b_out)
        )
        assert b_out.estSurv == 1.0
        if free_pct <= 40:
            cold_cov["near_cap_100"] += 1
        bud = int(b_out.toSpaceBudgetCap)
        assert bud <= free_now
        age_s = max(0, max_promo - 2)
        raw_s = workers * 2 + age_s + 2 + (bud >> 4)
        max_s = bud >> 2
        exp_slack = min(raw_s, max_s) if bud >= 8 else 0
        exp_cset = max(bud - exp_slack, min(4, free_now))
        assert int(b_out.maxYoungCSet) == exp_cset
        if bud >= 8 and raw_s <= max_s:
            assert exp_cset + (exp_cset >> 4) + workers * 2 + age_s + 2 <= bud
        else:
            # In tight/clamped small-budget regimes, CSet never exceeds max(bud, min(4, free_now)).
            assert int(b_out.maxYoungCSet) <= max(bud, min(4, free_now))

        # Also check >= 4 GiB auto calibration trigger cap & below-cap silence on cycle #0.
        if heap_gb >= 4:
            auto_gb = 8 if heap_gb > 32 else (4 if heap_gb > 16 else 2)
            rshift = 23 if heap_gb >= 12 else 21
            calib_r = ((auto_gb // 2) << 30) >> rshift
            tot_r = (heap_gb << 30) >> rshift
            if calib_r >= 8 and calib_r < tot_r:
                y_in = _HelixYoungTriggerInputC(
                    committed=tot_r,
                    maxRegions=tot_r,
                    minRegions=tot_r,
                    regionShift=rshift,
                    regionSize=1 << rshift,
                    heapMaxBytes=heap_gb << 30,
                    youngR=calib_r - 1,
                    freeR=tot_r - (calib_r - 1),
                    pinnedYoung=0,
                    consecutiveYoungSkips=0,
                    youngGcCount=0,
                    youngSurvivalPermille=800,
                    youngSurvivalPeakPermille=800,
                    estimatedYoungGcNs=1_000_000,
                    maxRecentYoungGcNs=1_000_000,
                    youngAllocRateBps=0,
                    youngTriggerRatio=0.25,
                    minYoungRatio=0.25,
                    maxYoungRatio=0.50,
                    youngTriggerExplicit=0,
                    maxYoungRatioExplicit=0,
                    oldGcActive=0,
                    hasUsableRecycledGaps=0,
                    stressEvacEnabled=0,
                    maxYoungCapRegions=0,
                    softMaxCeiling=tot_r,
                    climberOffsetPermille=0,
                )
                assert _POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y_in)) is False
                y_in.youngR = calib_r
                y_in.freeR = tot_r - calib_r
                assert _POLICY_LIB.HelixPolicy_ShouldTriggerYoungGC(ctypes.byref(y_in)) is True
                cold_cov["calib_fired"] += 1

    prop_climber_bounds_determinism_and_rollback()
    prop_apply_climber_target_monotonic_clamp()
    prop_climber_phase_transition_non_oscillation()
    prop_climber_flat_noise_no_wall_drift()
    prop_stall_escalation_scale_invariants()
    prop_cold_start_and_plab_slack_invariants()
    assert climber_cov["rollbacks"] >= 20, (
        f"Gate C2 vacuous: rollbacks={climber_cov['rollbacks']} < 20"
    )
    assert climber_cov["probes"] >= 50, (
        f"Gate C2 vacuous: probes={climber_cov['probes']} < 50"
    )
    assert climber_cov["phase_runs"] >= 50, (
        f"Gate C2 vacuous: phase_runs={climber_cov['phase_runs']} < 50"
    )
    assert (
        esc_cov["prefer_old"] >= 10
        and esc_cov["force_old"] >= 10
        and esc_cov["full_stw"] >= 20
    ), f"Gate C2 stall-escalation vacuous: {esc_cov}"
    assert cold_cov["near_cap_100"] >= 20 and cold_cov["calib_fired"] >= 20, (
        f"Gate C2 cold-start/slack vacuous: {cold_cov}"
    )
    print(
        f"  [Gate C2 PASS] Hypothesis WindowClimber, Stall-Escalation & Cold-Start/Slack properties passed "
        f"(examples={climber_examples}, escExamples={esc_examples}, rollbacks={climber_cov['rollbacks']}, "
        f"probes={climber_cov['probes']}, phaseRuns={climber_cov['phase_runs']}, "
        f"preferOld={esc_cov['prefer_old']}, forceOld={esc_cov['force_old']}, fullStw={esc_cov['full_stw']}, "
        f"coldNearCap={cold_cov['near_cap_100']}, coldCalib={cold_cov['calib_fired']})."
    )


def run_gate_c_hypothesis(quick: bool) -> None:
    run_gate_c_only(quick)
    run_gate_c2_climber_properties(quick)


def _run_worker_to_files(kind: str, quick: bool, out_path: str, err_path: str) -> None:
    if hasattr(os, "setsid"):
        try:
            os.setsid()
        except OSError:
            pass
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            if kind == "A":
                run_gate_a_self_test()
            elif kind == "B":
                run_gate_b_scenarios()
            elif kind == "C":
                run_gate_c_only(quick)
            elif kind == "C2":
                run_gate_c2_climber_properties(quick)
            else:
                raise RuntimeError(f"Unknown gate kind: {kind}")
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(buf.getvalue())
    except BaseException:
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(buf.getvalue())
        with open(err_path, "w", encoding="utf-8") as f:
            f.write(traceback.format_exc())
        os._exit(1)


def _terminate_worker_group(proc: multiprocessing.Process) -> None:
    pid = proc.pid
    if pid is None or not proc.is_alive():
        return
    if hasattr(os, "killpg"):
        try:
            os.killpg(pid, signal.SIGTERM)
        except OSError:
            try:
                proc.terminate()
            except OSError:
                pass
    else:
        try:
            proc.terminate()
        except OSError:
            pass
    proc.join(timeout=1.5)
    if proc.is_alive():
        sigkill = getattr(signal, "SIGKILL", signal.SIGTERM)
        if hasattr(os, "killpg"):
            try:
                os.killpg(pid, sigkill)
            except OSError:
                try:
                    proc.kill()
                except OSError:
                    pass
        else:
            try:
                proc.kill()
            except OSError:
                pass
        proc.join(timeout=1.5)


def _parse_positive_jobs(raw: str, source: str) -> int:
    if not re.fullmatch(r"0*[1-9][0-9]{0,2}", raw) or len(raw) > 9:
        raise ValueError(
            f"{source} must be an integer in 1..256 (strict digits), got {raw!r}"
        )
    val = int(raw, 10)
    if val < 1 or val > 256:
        raise ValueError(f"{source} must be in 1..256, got {raw!r}")
    return val


def _iter_cgroup_ancestor_paths(mount_root: str, rel_path: str) -> List[str]:
    paths: List[str] = []
    cur = rel_path.strip()
    if cur:
        for _ in range(32):
            joined = os.path.normpath(mount_root + "/" + cur.lstrip("/"))
            if joined not in paths:
                paths.append(joined)
            if cur in ("", "/"):
                break
            cur = cur.rsplit("/", 1)[0] or "/"
    if mount_root not in paths:
        paths.append(mount_root)
    return paths


def _read_self_cgroup_paths() -> Tuple[str, str, str]:
    v2_rel, v1_cpu_rel, v1_mem_rel = "", "", ""
    if os.path.exists("/proc/self/cgroup"):
        try:
            with open("/proc/self/cgroup", "r", encoding="utf-8") as f:
                for line in f:
                    parts = line.rstrip("\n").split(":", 2)
                    if len(parts) != 3:
                        continue
                    hid, ctrls, rel = parts
                    if hid == "0" and ctrls == "":
                        v2_rel = rel
                    else:
                        ctrl_set = set(ctrls.split(","))
                        if "cpu" in ctrl_set:
                            v1_cpu_rel = rel
                        if "memory" in ctrl_set:
                            v1_mem_rel = rel
        except OSError:
            pass
    return v2_rel, v1_cpu_rel, v1_mem_rel


def _detect_effective_cpus() -> int:
    cpus = os.cpu_count() or 1
    if hasattr(os, "sched_getaffinity"):
        try:
            aff = len(os.sched_getaffinity(0))  # type: ignore[attr-defined]
            if aff >= 1:
                cpus = min(cpus, aff)
        except OSError:
            pass
    v2_rel, v1_cpu_rel, _ = _read_self_cgroup_paths()
    if os.path.isdir("/sys/fs/cgroup"):
        for cg_dir in _iter_cgroup_ancestor_paths("/sys/fs/cgroup", v2_rel):
            cpu_max = os.path.join(cg_dir, "cpu.max")
            if os.path.exists(cpu_max):
                try:
                    with open(cpu_max, "r", encoding="utf-8") as f:
                        parts = f.read().strip().split()
                    if len(parts) == 2 and parts[0] != "max":
                        quota = int(parts[0], 10)
                        period = int(parts[1], 10)
                        if quota > 0 and period > 0:
                            cpus = min(cpus, max(1, (quota + period - 1) // period))
                except (OSError, ValueError):
                    pass
    for v1_base in ("/sys/fs/cgroup/cpu", "/sys/fs/cgroup/cpu,cpuacct"):
        if os.path.isdir(v1_base):
            for cg_dir in _iter_cgroup_ancestor_paths(v1_base, v1_cpu_rel):
                qf = os.path.join(cg_dir, "cpu.cfs_quota_us")
                pf = os.path.join(cg_dir, "cpu.cfs_period_us")
                if os.path.exists(qf) and os.path.exists(pf):
                    try:
                        with open(qf, "r", encoding="utf-8") as fq:
                            quota = int(fq.read().strip(), 10)
                        with open(pf, "r", encoding="utf-8") as fp:
                            period = int(fp.read().strip(), 10)
                        if quota > 0 and period > 0:
                            cpus = min(cpus, max(1, (quota + period - 1) // period))
                    except (OSError, ValueError):
                        pass
    return max(1, cpus)


def _detect_effective_mem_gib() -> int:
    mem_mib = 0
    if sys.platform == "darwin" or sys.platform.startswith("freebsd"):
        for key in ("hw.memsize", "hw.physmem"):
            try:
                out = subprocess.check_output(
                    ["sysctl", "-n", key], text=True, stderr=subprocess.DEVNULL
                ).strip()
                mem_mib = int(out, 10) // (1024 * 1024)
                if mem_mib > 0:
                    break
            except (OSError, ValueError, subprocess.SubprocessError):
                mem_mib = 0
    elif os.path.exists("/proc/meminfo"):
        try:
            with open("/proc/meminfo", "r", encoding="utf-8") as f:
                for line in f:
                    if line.startswith("MemTotal:"):
                        parts = line.split()
                        if len(parts) >= 2:
                            mem_mib = int(parts[1], 10) // 1024
                        break
        except (OSError, ValueError):
            mem_mib = 0
    if mem_mib <= 0:
        mem_mib = 4096

    v2_rel, _, v1_mem_rel = _read_self_cgroup_paths()
    cg_mem_files: List[str] = []
    if os.path.isdir("/sys/fs/cgroup"):
        for cg_dir in _iter_cgroup_ancestor_paths("/sys/fs/cgroup", v2_rel):
            cg_mem_files.append(os.path.join(cg_dir, "memory.max"))
    if os.path.isdir("/sys/fs/cgroup/memory"):
        for cg_dir in _iter_cgroup_ancestor_paths("/sys/fs/cgroup/memory", v1_mem_rel):
            cg_mem_files.append(os.path.join(cg_dir, "memory.limit_in_bytes"))

    for cg_path in cg_mem_files:
        if os.path.exists(cg_path):
            try:
                with open(cg_path, "r", encoding="utf-8") as f:
                    raw = f.read().strip()
                if raw and raw != "max" and raw.isascii() and raw.isdigit():
                    cg_mib = int(raw, 10) // (1024 * 1024)
                    if 0 < cg_mib < mem_mib:
                        mem_mib = cg_mib
            except (OSError, ValueError):
                pass

    # Conservative GiB floor with 192 MiB kernel-reserve tolerance (exact parity
    # with `scripts/helix-host-resources.sh`; never rounds up x.5 GiB).
    gib = max(1, (mem_mib + 192) // 1024)
    limit_env = os.environ.get("HELIX_MEM_LIMIT_GIB")
    if limit_env is not None:
        if (
            not (limit_env.isascii() and limit_env.isdigit())
            or len(limit_env) > 7
            or int(limit_env, 10) < 1
            or int(limit_env, 10) > 1048576
        ):
            raise ValueError(
                f"HELIX_MEM_LIMIT_GIB must be an integer in 1..1048576, got {limit_env!r}"
            )
        gib = min(gib, int(limit_env, 10))
    return max(1, gib)


def main() -> int:
    def _handle_sigterm(signum, _frame) -> None:
        raise SystemExit(128 + int(signum))

    signal.signal(signal.SIGTERM, _handle_sigterm)

    quick = False
    jobs: Optional[int] = None
    cli_jobs_seen = False

    argv = sys.argv[1:]
    if "-h" in argv or "--help" in argv:
        print(
            "Usage: scripts/check-helix-pacing.py [--quick] [--jobs N]\n"
            "Environment: PACING_JOBS=1..256 (default: min(effective_cpus, 4); capped to 4 parallel gates)"
        )
        return 0

    env_jobs = os.environ.get("PACING_JOBS")
    if env_jobs is not None:
        try:
            jobs = _parse_positive_jobs(env_jobs, "PACING_JOBS")
        except ValueError as exc:
            print(f"ERROR: {exc}", file=sys.stderr)
            return 2

    idx = 0
    while idx < len(argv):
        arg = argv[idx]
        if arg == "--quick":
            quick = True
        elif arg == "--jobs":
            if cli_jobs_seen:
                print("ERROR: duplicate --jobs argument", file=sys.stderr)
                return 2
            if idx + 1 >= len(argv):
                print("ERROR: --jobs requires a positive integer argument", file=sys.stderr)
                return 2
            idx += 1
            cli_jobs_seen = True
            try:
                jobs = _parse_positive_jobs(argv[idx], "--jobs")
            except ValueError as exc:
                print(f"ERROR: {exc}", file=sys.stderr)
                return 2
        elif arg.startswith("--jobs="):
            if cli_jobs_seen:
                print("ERROR: duplicate --jobs argument", file=sys.stderr)
                return 2
            cli_jobs_seen = True
            try:
                jobs = _parse_positive_jobs(arg.split("=", 1)[1], "--jobs")
            except ValueError as exc:
                print(f"ERROR: {exc}", file=sys.stderr)
                return 2
        else:
            print(f"ERROR: unknown argument: {arg}", file=sys.stderr)
            return 2
        idx += 1

    try:
        mem_gib = _detect_effective_mem_gib()
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2

    if jobs is None:
        mem_cap = max(1, mem_gib // 2)
        jobs = max(1, min(_detect_effective_cpus(), mem_cap, 4))

    print(
        f"=== [Zero-Drift C Backend] Loaded compiled HelixPolicy.c + HelixGrouping.c "
        f"({os.path.relpath(_POLICY_LIB_PATH, REPO_ROOT)}, mem={mem_gib}GiB, jobs={jobs}) ==="
    )
    sys.stdout.flush()
    if jobs <= 1:
        run_gate_a_self_test()
        run_gate_b_scenarios()
        run_gate_c_hypothesis(quick=quick)
    else:
        # Execute the 4 independent deterministic gates concurrently without
        # splitting Gate C's derandomized RuleBasedStateMachine trajectory
        # (HelixPolicy.c + HelixGrouping.c have zero mutable globals, and both
        # Hypothesis suites run with derandomize=True, database=None), so
        # --jobs=1 and --jobs=N verify the exact bit-identical trace corpus.
        max_w = min(jobs, 4)
        run_base = os.path.join(REPO_ROOT, "target", "Debug", "formal-runs", "policy")
        os.makedirs(run_base, exist_ok=True)
        run_tmp = tempfile.mkdtemp(prefix="pacing_run.", dir=run_base)
        # Launch LPT-ordered (C, C2, B, A), replay in canonical order (A, B, C, C2).
        launch_order = ["C", "C2", "B", "A"]
        canonical_order = ["A", "B", "C", "C2"]
        out_files = {k: os.path.join(run_tmp, f"{k}.out") for k in canonical_order}
        err_files = {k: os.path.join(run_tmp, f"{k}.err") for k in canonical_order}
        procs: Dict[str, multiprocessing.Process] = {}
        active: List[str] = []
        pending = list(launch_order)
        failed_kind: Optional[str] = None
        try:
            while pending or active:
                while pending and len(active) < max_w:
                    k = pending.pop(0)
                    p = multiprocessing.Process(
                        target=_run_worker_to_files,
                        args=(k, quick, out_files[k], err_files[k]),
                    )
                    p.start()
                    procs[k] = p
                    active.append(k)
                still_active: List[str] = []
                progressed = False
                for k in active:
                    p = procs[k]
                    ec = p.exitcode
                    if ec is None:
                        still_active.append(k)
                    else:
                        p.join()
                        progressed = True
                        if ec != 0 and failed_kind is None:
                            failed_kind = k
                active = still_active
                if failed_kind is not None:
                    break
                if not progressed and (pending or active):
                    time.sleep(0.025)

            if failed_kind is not None:
                for k in active:
                    _terminate_worker_group(procs[k])
                for k in canonical_order:
                    if os.path.exists(out_files[k]):
                        with open(out_files[k], "r", encoding="utf-8") as f:
                            txt = f.read()
                        if txt:
                            sys.stderr.write(txt)
                    if os.path.exists(err_files[k]):
                        with open(err_files[k], "r", encoding="utf-8") as f:
                            err_txt = f.read()
                        if err_txt:
                            sys.stderr.write(err_txt)
                sys.stderr.flush()
                return 1

            try:
                for k in canonical_order:
                    with open(out_files[k], "r", encoding="utf-8") as f:
                        sys.stdout.write(f.read())
                sys.stdout.flush()
            except BrokenPipeError:
                devnull = os.open(os.devnull, os.O_WRONLY)
                os.dup2(devnull, sys.stdout.fileno())
                os.close(devnull)
                return 141
        except BaseException:
            for p in procs.values():
                _terminate_worker_group(p)
            raise
        finally:
            for p in procs.values():
                if p.is_alive():
                    _terminate_worker_group(p)
            shutil.rmtree(run_tmp, ignore_errors=True)

    print("\nALL HELIX GC LAYER-5 PACING & GROUPING DES/HYPOTHESIS GATES PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
