#!/usr/bin/env python3
"""
Helix GC Static Gate 7: Compile-Time LLVM IR Transitive Call-Graph Gate.

Emits LLVM IR (`clang -emit-llvm -S -O1`) for every `gc/helix/*.c` TU in
multithreaded mode, builds the full cross-TU direct/indirect call graph plus
`__attribute__((annotate("helix_calls_checked")))` cold-path annotations, and
enforces strictly isolated per-category safety contracts:

  1. SIGNAL_HANDLER_ROOTS:
     Strict async-signal-safe allowlist ONLY, zero indirect calls, and NO
     `helix_calls_checked` bypass (prevents malloc/stdio/mutex deadlocks in
     SIGSEGV/SIGBUS crash handlers).
  2. SWITCH_STATE_AND_BARRIER_FAST_ROOTS:
     Transitive fast-path closure (stopping at audited `HELIX_CALLS_CHECKED`
     cold helpers) must never reach heap allocation, libc stdio, or GC cycles.
  3. STW_COORDINATOR_ROOTS:
     STW world-stop coordinator (`HelixSynchronizer_Acquire` / `Release`)
     must never reach `scalanative_GC_yield`, heap allocations, `malloc`, or
     recursive GC cycles (outside audited `HELIX_CALLS_CHECKED` timeout logs).

Includes built-in Gate A negative self-tests verifying all 4 defect classes fail
deterministically before auditing production IR (Gate B).
"""

import argparse
import concurrent.futures
import os
import re
import shutil
import subprocess
import sys
import tempfile
from collections import deque
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

# Category 1: Signal handlers (strict external allowlist; zero indirect calls;
# NO `helix_calls_checked` bypass permitted).
SIGNAL_HANDLER_ROOTS = [
    "helixSignalFatal",
    "HelixSynchronizer_WalkCrashFrames",
]

SIGNAL_SAFE_EXTERNAL_EXACT = {
    "write",
    "getpid",
    "syscall",
    "sigemptyset",
    "sigaddset",
    "sigprocmask",
    "sigaction",
    "raise",
    "_exit",
    "_Exit",
    "memset",
    "memcpy",
    "memmove",
    "__stack_chk_fail",
}

LLVM_INTRINSIC_BENIGN_PREFIXES = (
    "llvm.dbg.",
    "llvm.lifetime.",
    "llvm.assume",
    "llvm.expect.",
    "llvm.prefetch",
    "llvm.invariant.",
    "llvm.annotation.",
    "llvm.var.annotation",
    "llvm.ptr.annotation",
    "llvm.memset.",
    "llvm.memcpy.",
    "llvm.memmove.",
    "llvm.ctlz.",
    "llvm.cttz.",
    "llvm.ctpop.",
    "llvm.fshl.",
    "llvm.fshr.",
    "llvm.umin.",
    "llvm.umax.",
    "llvm.smin.",
    "llvm.smax.",
    "llvm.usub.sat.",
    "llvm.uadd.sat.",
    "llvm.bswap.",
    "llvm.bitreverse.",
    "llvm.abs.",
    "llvm.trap",
    "llvm.ubsantrap",
    "llvm.threadlocal.address",
    "llvm.x86.",
    "llvm.aarch64.",
    "llvm.arm.",
)

# Category 2: State switching & GC barrier fast paths.
SWITCH_STATE_AND_BARRIER_FAST_ROOTS = [
    "HelixMutatorThread_SwitchState",
    "HelixMutatorThread_IsAtSafepoint",
    "scalanative_GC_helix_load_barrier_fast",
    "scalanative_GC_helix_load_barrier",
    "scalanative_GC_helix_load_barrier_wide_fast",
    "scalanative_GC_helix_load_barrier_wide",
    "scalanative_GC_helix_satb_barrier",
    "scalanative_GC_helix_satb_barrier_wide",
]

BARRIER_FORBIDDEN_CALLEES = {
    "malloc",
    "calloc",
    "realloc",
    "free",
    "fprintf",
    "printf",
    "vprintf",
    "vfprintf",
    "snprintf",
    "vsnprintf",
    "puts",
    "fwrite",
    "fflush",
    "pthread_create",
    "pthread_join",
    "scalanative_GC_alloc",
    "scalanative_GC_alloc_small",
    "scalanative_GC_alloc_large",
    "scalanative_GC_alloc_array",
    "scalanative_GC_collect",
    "HelixCollector_CollectYoung",
    "HelixCollector_CollectOld",
    "HelixCollector_CollectFullSTW",
}

# Category 3: STW world-stop coordinator paths.
STW_COORDINATOR_ROOTS = [
    "HelixSynchronizer_Acquire",
    "HelixSynchronizer_Release",
]

STW_COORDINATOR_FORBIDDEN_CALLEES = {
    "scalanative_GC_yield",
    "scalanative_GC_alloc",
    "scalanative_GC_alloc_small",
    "scalanative_GC_alloc_large",
    "scalanative_GC_alloc_array",
    "scalanative_GC_collect",
    "malloc",
    "calloc",
    "realloc",
    "pthread_create",
    "pthread_join",
    "HelixCollector_CollectYoung",
    "HelixCollector_CollectOld",
    "HelixCollector_CollectFullSTW",
}

DEFINE_RE = re.compile(
    r'^\s*define\b.*?@(?:"([^"]+)"|([A-Za-z0-9_.$\\-]+))\s*\('
)
CALL_LINE_RE = re.compile(r"\b(?:musttail\s+|tail\s+|notail\s+)?(?:call|invoke)\b")
INLINE_ASM_RE = re.compile(r"\basm\b")
DIRECT_CALLEE_RE = re.compile(
    r'@(?:"([^"]+)"|([A-Za-z0-9_.$\\-]+))\s*\('
)
BITCAST_CALLEE_RE = re.compile(
    r'bitcast\s*\([^@]*@(?:"([^"]+)"|([A-Za-z0-9_.$\\-]+))\b'
)
INDIRECT_CALLEE_RE = re.compile(r'\s(%[A-Za-z0-9_.$"-]+)\s*\(')
STR_GLOBAL_RE = re.compile(
    r'^@(?:"([^"]+)"|([A-Za-z0-9_.$\\-]+))\s*=\s*.*c"([^"]*)"'
)
GLOBAL_ANNOT_RE = re.compile(
    r"@llvm\.global\.annotations\s*=\s*appending\s+global\s+[^[]*\[(.*)\]",
    re.DOTALL,
)
ANNOT_ENTRY_RE = re.compile(
    r"\{\s*ptr\s+@(?:\"([^\"]+)\"|([A-Za-z0-9_.$\\-]+))\s*,\s*ptr\s+@(?:\"([^\"]+)\"|([A-Za-z0-9_.$\\-]+))"
)
ANNOT_BITCAST_ENTRY_RE = re.compile(
    r"bitcast\s*\([^@]*@(?:\"([^\"]+)\"|([A-Za-z0-9_.$\\-]+))\b[^}]*getelementptr[^@]*@(?:\"([^\"]+)\"|([A-Za-z0-9_.$\\-]+))"
)


def is_benign_llvm_intrinsic(name: str) -> bool:
    return any(name.startswith(p) for p in LLVM_INTRINSIC_BENIGN_PREFIXES)


class CallGraph:
    def __init__(self) -> None:
        self.defined: Set[str] = set()
        self.callees: Dict[str, Set[str]] = {}
        self.indirect_callers: Set[str] = set()
        self.checked_funcs: Set[str] = set()

    def parse_ir_text(self, ir_text: str) -> None:
        checked_str_globals: Set[str] = set()
        for line in ir_text.splitlines():
            m_str = STR_GLOBAL_RE.match(line)
            if m_str:
                gname = m_str.group(1) or m_str.group(2)
                content = m_str.group(3)
                if content.startswith("helix_calls_checked"):
                    checked_str_globals.add(gname)

        # Parse @llvm.global.annotations (supports both opaque-ptr LLVM 15+ and
        # typed-ptr bitcast forms).
        m_ann = GLOBAL_ANNOT_RE.search(ir_text)
        if m_ann and checked_str_globals:
            body = m_ann.group(1)
            for m_e in ANNOT_ENTRY_RE.finditer(body):
                fn = m_e.group(1) or m_e.group(2)
                sglob = m_e.group(3) or m_e.group(4)
                if sglob in checked_str_globals:
                    self.checked_funcs.add(fn)
            for m_e in ANNOT_BITCAST_ENTRY_RE.finditer(body):
                fn = m_e.group(1) or m_e.group(2)
                sglob = m_e.group(3) or m_e.group(4)
                if sglob in checked_str_globals:
                    self.checked_funcs.add(fn)

        cur_fn: Optional[str] = None
        for line in ir_text.splitlines():
            m_def = DEFINE_RE.match(line)
            if m_def:
                cur_fn = m_def.group(1) or m_def.group(2)
                self.defined.add(cur_fn)
                self.callees.setdefault(cur_fn, set())
                continue
            if cur_fn is None:
                continue
            if line.startswith("}"):
                cur_fn = None
                continue
            if not CALL_LINE_RE.search(line):
                continue
            if INLINE_ASM_RE.search(line):
                continue

            # Extract direct callee right before `(` (handling optional bitcast
            # wrapper). Only inspect the portion after `call`/`invoke`.
            m_ci = CALL_LINE_RE.search(line)
            after_call = line[m_ci.end():]
            # Strip metadata tail (`!dbg`, `!tbaa`, etc.) so we don't confuse
            # metadata with arguments.
            call_head = after_call.split("!", 1)[0]

            m_bc = BITCAST_CALLEE_RE.search(call_head)
            if m_bc:
                callee = m_bc.group(1) or m_bc.group(2)
                if not is_benign_llvm_intrinsic(callee):
                    self.callees[cur_fn].add(callee)
                continue

            m_dir = DIRECT_CALLEE_RE.search(call_head)
            if m_dir:
                callee = m_dir.group(1) or m_dir.group(2)
                if not is_benign_llvm_intrinsic(callee):
                    self.callees[cur_fn].add(callee)
                continue

            # No direct `@symbol(` found -> check for indirect `%reg(` call.
            if INDIRECT_CALLEE_RE.search(call_head):
                self.indirect_callers.add(cur_fn)


def bfs_closure(
    cg: CallGraph,
    root: str,
    allow_checked_stop: bool,
) -> Tuple[Dict[str, List[str]], Set[str]]:
    """
    Returns (path_to_node, indirect_nodes_reached).
    If `allow_checked_stop` is True, traversal does not expand callees inside
    functions annotated with `HELIX_CALLS_CHECKED`.
    """
    paths: Dict[str, List[str]] = {root: [root]}
    indirect_reached: Set[str] = set()
    queue: deque = deque([root])
    while queue:
        fn = queue.popleft()
        if fn in cg.indirect_callers:
            indirect_reached.add(fn)
        if allow_checked_stop and fn != root and fn in cg.checked_funcs:
            continue
        for callee in sorted(cg.callees.get(fn, ())):
            if callee not in paths:
                paths[callee] = paths[fn] + [callee]
                if callee in cg.defined:
                    queue.append(callee)
    return paths, indirect_reached


def audit_call_graph(cg: CallGraph, require_all_roots: bool = True) -> List[str]:
    violations: List[str] = []

    # 1. SIGNAL_HANDLER_ROOTS (strict external allowlist + zero indirect calls +
    #    no `helix_calls_checked` bypass).
    for root in SIGNAL_HANDLER_ROOTS:
        if root not in cg.defined:
            if require_all_roots:
                violations.append(
                    f"[SIGNAL_HANDLER_ROOTS] missing root function @{root} in emitted IR"
                )
            continue
        paths, indirect_reached = bfs_closure(cg, root, allow_checked_stop=False)
        for ind in sorted(indirect_reached):
            chain = " -> ".join(paths[ind])
            violations.append(
                f"[SIGNAL_HANDLER_ROOTS] indirect call forbidden in signal path: {chain}"
            )
        for callee, chain_list in sorted(paths.items()):
            if callee == root or callee in cg.defined:
                continue
            if callee not in SIGNAL_SAFE_EXTERNAL_EXACT:
                chain = " -> ".join(chain_list)
                violations.append(
                    f"[SIGNAL_HANDLER_ROOTS] non-async-signal-safe external call @{callee}: {chain}"
                )

    # 2. SWITCH_STATE_AND_BARRIER_FAST_ROOTS
    for root in SWITCH_STATE_AND_BARRIER_FAST_ROOTS:
        if root not in cg.defined:
            if require_all_roots:
                violations.append(
                    f"[SWITCH_STATE_AND_BARRIER_FAST_ROOTS] missing root function @{root} in emitted IR"
                )
            continue
        paths, _ = bfs_closure(cg, root, allow_checked_stop=True)
        for callee, chain_list in sorted(paths.items()):
            if callee in BARRIER_FORBIDDEN_CALLEES:
                chain = " -> ".join(chain_list)
                violations.append(
                    f"[SWITCH_STATE_AND_BARRIER_FAST_ROOTS] forbidden callee @{callee}: {chain}"
                )

    # 3. STW_COORDINATOR_ROOTS
    for root in STW_COORDINATOR_ROOTS:
        if root not in cg.defined:
            if require_all_roots:
                violations.append(
                    f"[STW_COORDINATOR_ROOTS] missing root function @{root} in emitted IR"
                )
            continue
        paths, _ = bfs_closure(cg, root, allow_checked_stop=True)
        for callee, chain_list in sorted(paths.items()):
            if callee in STW_COORDINATOR_FORBIDDEN_CALLEES:
                chain = " -> ".join(chain_list)
                violations.append(
                    f"[STW_COORDINATOR_ROOTS] forbidden callee @{callee}: {chain}"
                )

    return violations


def run_negative_self_tests() -> None:
    print("=== [Call-Graph Gate A] Negative Self-Tests ===")

    # 1. Signal handler calling malloc (must fail even if annotated checked).
    ir_sig_malloc = """
@.str.chk = private unnamed_addr constant [20 x i8] c"helix_calls_checked\\00"
@llvm.global.annotations = appending global [1 x { ptr, ptr, ptr, i32, ptr }] [
  { ptr, ptr, ptr, i32, ptr } { ptr @badSigHelper, ptr @.str.chk, ptr null, i32 1, ptr null }
]
define void @badSigHelper() {
  %p = call ptr @malloc(i64 64)
  ret void
}
define void @helixSignalFatal() {
  call void @badSigHelper()
  ret void
}
"""
    cg1 = CallGraph()
    cg1.parse_ir_text(ir_sig_malloc)
    v1 = audit_call_graph(cg1, require_all_roots=False)
    assert any("SIGNAL_HANDLER_ROOTS" in v and "@malloc" in v for v in v1), (
        f"Self-test 1 failed to catch signal->malloc: {v1}"
    )
    print("  [Self-Test 1 PASS] Caught signal handler transitive @malloc (ignoring helix_calls_checked).")

    # 2. Signal handler indirect call.
    ir_sig_ind = """
define void @helixSignalFatal(ptr %cb) {
  call void %cb()
  ret void
}
"""
    cg2 = CallGraph()
    cg2.parse_ir_text(ir_sig_ind)
    v2 = audit_call_graph(cg2, require_all_roots=False)
    assert any("indirect call forbidden" in v for v in v2), (
        f"Self-test 2 failed to catch signal indirect call: {v2}"
    )
    print("  [Self-Test 2 PASS] Caught indirect call inside signal handler.")

    # 3. Unannotated barrier calling fprintf vs annotated cold helper allowed.
    ir_barrier_bad = """
define void @unannotatedSlow() {
  call i32 (ptr, ptr, ...) @fprintf(ptr null, ptr null)
  ret void
}
define void @scalanative_GC_helix_satb_barrier() {
  call void @unannotatedSlow()
  ret void
}
"""
    cg3 = CallGraph()
    cg3.parse_ir_text(ir_barrier_bad)
    v3 = audit_call_graph(cg3, require_all_roots=False)
    assert any("SWITCH_STATE_AND_BARRIER_FAST_ROOTS" in v and "@fprintf" in v for v in v3), (
        f"Self-test 3 failed to catch barrier->fprintf: {v3}"
    )
    print("  [Self-Test 3 PASS] Caught unannotated SATB-barrier transitive @fprintf.")

    # 4. STW coordinator reaching scalanative_GC_yield.
    ir_stw_bad = """
define void @stwSubHelper() {
  call void @scalanative_GC_yield()
  ret void
}
define void @HelixSynchronizer_Acquire() {
  call void @stwSubHelper()
  ret void
}
"""
    cg4 = CallGraph()
    cg4.parse_ir_text(ir_stw_bad)
    v4 = audit_call_graph(cg4, require_all_roots=False)
    assert any("STW_COORDINATOR_ROOTS" in v and "@scalanative_GC_yield" in v for v in v4), (
        f"Self-test 4 failed to catch STW->scalanative_GC_yield: {v4}"
    )
    print("  [Self-Test 4 PASS] Caught STW coordinator transitive @scalanative_GC_yield.")


def compile_tu_to_ir(
    cc: str, src: Path, out_ll: Path, flags: List[str]
) -> Tuple[Path, Optional[str]]:
    cmd = [cc, "-std=gnu11", "-O1", "-emit-llvm", "-S", *flags, str(src), "-o", str(out_ll)]
    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if res.returncode != 0:
        return out_ll, f"Failed emitting LLVM IR for {src.name}:\n{res.stderr}"
    return out_ll, None


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Helix GC Static Gate 7: LLVM IR Transitive Call-Graph Checker"
    )
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    parser.add_argument("--jobs", type=int, default=min(os.cpu_count() or 4, 8))
    parser.add_argument("--dump-graph", action="store_true")
    args = parser.parse_args()

    run_negative_self_tests()

    root = Path(args.root).resolve()
    helix_dir = root / "nativelib/src/main/resources/scala-native/gc/helix"
    c_files = sorted(helix_dir.glob("*.c"))
    if not c_files:
        print(f"FAIL [Call-Graph Gate B]: no C files found in {helix_dir}", file=sys.stderr)
        return 1

    flags = [
        "-Wall",
        "-Wextra",
        "-Wno-unused-parameter",
        "-Wno-sign-compare",
        "-DSCALANATIVE_GC_HELIX",
        "-DSCALANATIVE_MULTITHREADING_ENABLED",
        "-DSCALANATIVE_GC_USE_YIELDPOINT_TRAPS",
        "-DSCALANATIVE_GC_CONFIG_LOG_LEVEL=0",
        "-DSCALANATIVE_GC_CONFIG_TIME_RATIO=0.05",
        "-DSCALANATIVE_GC_CONFIG_MAX_FREE_RATIO=0.7",
        "-DSCALANATIVE_GC_CONFIG_FREE_RATIO=0.5",
        "-DSCALANATIVE_GC_CONFIG_SYNC_TIMEOUT_MS=5000",
        "-DSCALANATIVE_GC_CONFIG_SYNC_WARNING_INTERVAL_MS=1000",
        "-DSCALANATIVE_GC_CONFIG_STATS_ENABLED=0",
        "-DSCALANATIVE_GC_CONFIG_METRICS_ENABLED=1",
        f"-I{root / 'nativelib/src/main/resources/scala-native'}",
        f"-I{root / 'nativelib/src/main/resources/scala-native/gc'}",
        f"-I{helix_dir}",
    ]

    tmp_base = root / "target/Debug"
    tmp_base.mkdir(parents=True, exist_ok=True)
    tmp_dir = Path(tempfile.mkdtemp(prefix="helix_calls_gate.", dir=str(tmp_base)))
    try:
        print("")
        print(f"=== [Call-Graph Gate B] Production LLVM IR Audit ({len(c_files)} TUs) ===")
        cg = CallGraph()
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
            futs = [
                ex.submit(compile_tu_to_ir, args.cc, src, tmp_dir / f"{src.stem}.ll", flags)
                for src in c_files
            ]
            for fut in concurrent.futures.as_completed(futs):
                out_ll, err = fut.result()
                if err is not None:
                    print(f"FAIL [Call-Graph Gate B]: {err}", file=sys.stderr)
                    return 1
                cg.parse_ir_text(out_ll.read_text(encoding="utf-8", errors="replace"))

        if args.dump_graph:
            for cat_name, roots, stop in [
                ("SIGNAL", SIGNAL_HANDLER_ROOTS, False),
                ("BARRIER/SWITCH", SWITCH_STATE_AND_BARRIER_FAST_ROOTS, True),
                ("STW_COORD", STW_COORDINATOR_ROOTS, True),
            ]:
                print(f"  [Graph {cat_name}]")
                for r in roots:
                    if r in cg.defined:
                        paths, inds = bfs_closure(cg, r, allow_checked_stop=stop)
                        exts = sorted(k for k in paths if k != r and k not in cg.defined)
                        print(f"    @{r}: reached={len(paths)} indirect={sorted(inds)} externals={exts}")

        violations = audit_call_graph(cg, require_all_roots=True)
        if violations:
            print(f"FAIL [Call-Graph Gate B]: {len(violations)} call-graph violation(s):", file=sys.stderr)
            for v in violations:
                print(f"  - {v}", file=sys.stderr)
            return 1

        print(
            f"  [Gate B PASS] Audited {len(c_files)} Helix LLVM IR TUs "
            f"({len(cg.defined)} functions, {len(cg.checked_funcs)} HELIX_CALLS_CHECKED cold helpers) "
            f"across SIGNAL ({len(SIGNAL_HANDLER_ROOTS)}), "
            f"SWITCH/BARRIER ({len(SWITCH_STATE_AND_BARRIER_FAST_ROOTS)}), "
            f"STW_COORD ({len(STW_COORDINATOR_ROOTS)}) roots — 0 violations."
        )
        return 0
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
