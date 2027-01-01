#!/usr/bin/env python3
"""
Helix GC Static Gate 7: Compile-Time LLVM IR Transitive Call-Graph & Sanitizer Gate.

Emits LLVM IR (`clang -emit-llvm -S -O1`) for every `gc/helix/*.c` TU in
multithreaded mode (plus `-fsanitize=address` IR for conservative scanner TUs),
builds the full cross-TU direct/indirect call graph plus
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
  4. NOSANITIZE_SCANNER_ROOTS:
     Conservative stack/root/frame scanners compiled under `-fsanitize=address`
     (both 64-bit and compressed-reference modes) must NOT carry
     `sanitize_address` and must emit ZERO `@__asan_*`, `@__tsan_*`,
     `@__msan_*`, `@llvm.memcpy*`, `@llvm.memmove*`, `@memcpy`, or `@memmove`
     calls (preventing intercepted `__asan_memcpy` aborts on stack redzones).

Includes built-in Gate A negative self-tests verifying all defect classes fail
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
    "scalanative_GC_helix_load_ref_compressed_cold",
    # Called from inline assembly on x86-64, which hides the call.
    "helixLoadBarrierEvacSlow",
    "scalanative_GC_helix_satb_barrier",
    "scalanative_GC_helix_satb_fast",
    "scalanative_GC_helix_satb_barrier_wide",
    "scalanative_GC_helix_satb_wide_fast",
    "scalanative_GC_helix_card_fast",
    "scalanative_GC_helix_pin",
    "scalanative_GC_helix_pin_raw_ptr",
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
    "scalanative_GC_helix_alloc_small_8",
    "scalanative_GC_helix_alloc_small_16",
    "scalanative_GC_helix_alloc_small_24",
    "scalanative_GC_helix_alloc_small_32",
    "scalanative_GC_helix_alloc_small_40",
    "scalanative_GC_helix_alloc_small_48",
    "scalanative_GC_helix_alloc_small_56",
    "scalanative_GC_helix_alloc_small_64",
    "scalanative_GC_helix_alloc_small_72",
    "scalanative_GC_helix_alloc_small_80",
    "scalanative_GC_helix_alloc_small_array",
    "scalanative_GC_helix_alloc_array_1",
    "scalanative_GC_helix_alloc_array_2",
    "scalanative_GC_helix_alloc_array_4",
    "scalanative_GC_helix_alloc_array_8",
    "scalanative_GC_helix_alloc_blob_array",
    "scalanative_GC_helix_copy_of_refs",
    "scalanative_GC_helix_copy_of_prim",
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
    "scalanative_GC_helix_yield_slow",
    "scalanative_GC_alloc",
    "scalanative_GC_alloc_small",
    "scalanative_GC_alloc_large",
    "scalanative_GC_alloc_array",
    "scalanative_GC_helix_alloc_small_8",
    "scalanative_GC_helix_alloc_small_16",
    "scalanative_GC_helix_alloc_small_24",
    "scalanative_GC_helix_alloc_small_32",
    "scalanative_GC_helix_alloc_small_40",
    "scalanative_GC_helix_alloc_small_48",
    "scalanative_GC_helix_alloc_small_56",
    "scalanative_GC_helix_alloc_small_64",
    "scalanative_GC_helix_alloc_small_72",
    "scalanative_GC_helix_alloc_small_80",
    "scalanative_GC_helix_alloc_small_array",
    "scalanative_GC_helix_alloc_array_1",
    "scalanative_GC_helix_alloc_array_2",
    "scalanative_GC_helix_alloc_array_4",
    "scalanative_GC_helix_alloc_array_8",
    "scalanative_GC_helix_alloc_blob_array",
    "scalanative_GC_helix_copy_of_refs",
    "scalanative_GC_helix_copy_of_prim",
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

# Category 4: NO_SANITIZE conservative stack/root/frame scanners audited under
# `-fsanitize=address` (must have no `sanitize_address` attribute and zero
# intercepted memory/sanitizer calls in their IR body).
NOSANITIZE_SCANNER_TUS = [
    "HelixRoots.c",
    "HelixStwRoots.c",
    "HelixVerify.c",
    "HelixSynchronizer.c",
    "HelixAllocProfile.c",
]

NOSANITIZE_SCANNER_ROOTS = [
    "HelixRoots_ScanConservativeRange",
    "HelixRoots_ScanCustomRootRange",
    "HelixRoots_DynamicRootScanAdapter",
    "helixScanAsanFakeFrame",
    "HelixRoots_ScanAsanFakeFrames",
    "HelixRoots_ScanThreadStack",
    "HelixRoots_ScanThreadStackWithChunking",
    "helix_scanSpecialConservativeRange",
    "HelixVerify_HashCurrentStack",
    "explainScanConservativeRange",
    "explainDynamicRootAdapter",
    "explainAsanFakeFrameAdapter",
    "explainScanAsanFakeFrames",
    "HelixSynchronizer_WalkCrashFrames",
    "HelixAllocProfile_CaptureStack",
]

DEFINE_RE = re.compile(
    r'^\s*define\b.*?@(?:"([^"]+)"|([A-Za-z0-9_.$\\-]+))\s*\('
)
ATTR_GROUP_DEF_RE = re.compile(r"^\s*attributes\s+#(\d+)\s*=\s*\{([^}]*)\}")
ATTR_GROUP_REF_RE = re.compile(r"#(\d+)\b")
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


def normalize_ir_symbol(name: str) -> str:
    """
    Normalizes Darwin Mach-O ASM-alias IR symbol names (e.g. `\\01_write`,
    `\\01_write$NOCANCEL`, `\\01_fwrite$UNIX2003`, `\\01__exit`) to their
    canonical C symbol names (`write`, `fwrite`, `_exit`) so allowlists and
    denylists apply identically across Linux ELF and macOS Mach-O IR.
    """
    if name.startswith(r"\01_"):
        name = name[4:]
    elif name.startswith("\x01_"):
        name = name[2:]
    if "$" in name:
        base, suffix = name.split("$", 1)
        if base and (
            suffix.startswith("NOCANCEL")
            or suffix.startswith("UNIX2003")
            or suffix.startswith("DARWIN_EXTSN")
            or suffix.startswith("INODE64")
            or suffix.startswith("LDBL128")
        ):
            name = base
    return name


def is_benign_llvm_intrinsic(name: str) -> bool:
    return any(name.startswith(p) for p in LLVM_INTRINSIC_BENIGN_PREFIXES)


# Pure read-only ASan introspection queries used inside NO_SANITIZE stack
# scanners (shared/Asan.h + HelixRoots.c/HelixVerify.c) to locate live ASan
# fake frames and skip poisoned redzones/freed fake slots without triggering
# instrumented memory reads or intercepted memcpy checks.
NOSANITIZE_ALLOWED_ASAN_QUERIES = {
    "__asan_addr_is_in_fake_stack",
    "__asan_address_is_poisoned",
}


def is_forbidden_nosanitize_callee(name: str) -> bool:
    if name in NOSANITIZE_ALLOWED_ASAN_QUERIES:
        return False
    return (
        name.startswith("__asan_")
        or name.startswith("__tsan_")
        or name.startswith("__msan_")
        or name.startswith("llvm.memcpy")
        or name.startswith("llvm.memmove")
        or name in ("memcpy", "memmove", "__memcpy_chk", "__memmove_chk")
    )


class CallGraph:
    def __init__(self) -> None:
        self.defined: Set[str] = set()
        self.callees: Dict[str, Set[str]] = {}
        self.raw_callees: Dict[str, Set[str]] = {}
        self.indirect_callers: Set[str] = set()
        self.checked_funcs: Set[str] = set()
        self.sanitize_address_funcs: Set[str] = set()

    def parse_ir_text(self, ir_text: str) -> None:
        checked_str_globals: Set[str] = set()
        asan_attr_groups: Set[str] = set()
        lines = ir_text.splitlines()
        for line in lines:
            m_str = STR_GLOBAL_RE.match(line)
            if m_str:
                gname = m_str.group(1) or m_str.group(2)
                content = m_str.group(3)
                if content.startswith("helix_calls_checked"):
                    checked_str_globals.add(gname)
                continue
            m_ag = ATTR_GROUP_DEF_RE.match(line)
            if m_ag:
                gid, attrs = m_ag.group(1), m_ag.group(2)
                if re.search(r"\bsanitize_address\b", attrs):
                    asan_attr_groups.add(gid)

        # Parse @llvm.global.annotations (supports both opaque-ptr LLVM 15+ and
        # typed-ptr bitcast forms).
        m_ann = GLOBAL_ANNOT_RE.search(ir_text)
        if m_ann and checked_str_globals:
            body = m_ann.group(1)
            for m_e in ANNOT_ENTRY_RE.finditer(body):
                fn = normalize_ir_symbol(m_e.group(1) or m_e.group(2))
                sglob = m_e.group(3) or m_e.group(4)
                if sglob in checked_str_globals:
                    self.checked_funcs.add(fn)
            for m_e in ANNOT_BITCAST_ENTRY_RE.finditer(body):
                fn = normalize_ir_symbol(m_e.group(1) or m_e.group(2))
                sglob = m_e.group(3) or m_e.group(4)
                if sglob in checked_str_globals:
                    self.checked_funcs.add(fn)

        cur_fn: Optional[str] = None
        for line in lines:
            m_def = DEFINE_RE.match(line)
            if m_def:
                cur_fn = normalize_ir_symbol(m_def.group(1) or m_def.group(2))
                self.defined.add(cur_fn)
                self.callees.setdefault(cur_fn, set())
                self.raw_callees.setdefault(cur_fn, set())
                tail = line[m_def.end() :]
                if re.search(r"\bsanitize_address\b", tail) or any(
                    m_ref.group(1) in asan_attr_groups
                    for m_ref in ATTR_GROUP_REF_RE.finditer(tail)
                ):
                    self.sanitize_address_funcs.add(cur_fn)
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
            after_call = line[m_ci.end() :]
            # Strip metadata tail (`!dbg`, `!tbaa`, etc.) so we don't confuse
            # metadata with arguments.
            call_head = after_call.split("!", 1)[0]

            m_bc = BITCAST_CALLEE_RE.search(call_head)
            if m_bc:
                callee = normalize_ir_symbol(m_bc.group(1) or m_bc.group(2))
                self.raw_callees[cur_fn].add(callee)
                if not is_benign_llvm_intrinsic(callee):
                    self.callees[cur_fn].add(callee)
                continue

            m_dir = DIRECT_CALLEE_RE.search(call_head)
            if m_dir:
                callee = normalize_ir_symbol(m_dir.group(1) or m_dir.group(2))
                self.raw_callees[cur_fn].add(callee)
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


def audit_nosanitize_scanners(
    cg: CallGraph, mode_label: str, require_all_roots: bool = True
) -> List[str]:
    violations: List[str] = []
    for root in NOSANITIZE_SCANNER_ROOTS:
        if root not in cg.defined:
            if require_all_roots:
                violations.append(
                    f"[NOSANITIZE_SCANNER_ROOTS|{mode_label}] missing scanner @{root} in ASan IR"
                )
            continue
        if root in cg.sanitize_address_funcs:
            violations.append(
                f"[NOSANITIZE_SCANNER_ROOTS|{mode_label}] @{root} carries sanitize_address (missing NO_SANITIZE)"
            )
        for callee in sorted(cg.raw_callees.get(root, ())):
            if is_forbidden_nosanitize_callee(callee):
                violations.append(
                    f"[NOSANITIZE_SCANNER_ROOTS|{mode_label}] forbidden intercepted/memcpy call @{callee} inside @{root}"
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

    # 5. NO_SANITIZE scanner calling __asan_memcpy / llvm.memcpy or carrying sanitize_address
    #    (while permitting read-only __asan_addr_is_in_fake_stack queries).
    ir_nosan_bad = """
define void @HelixRoots_ScanConservativeRange(ptr %dst, ptr %src) #0 {
  call ptr @__asan_memcpy(ptr %dst, ptr %src, i64 64)
  call void @llvm.memcpy.p0.p0.i64(ptr %dst, ptr %src, i64 8, i1 false)
  ret void
}
define void @HelixRoots_ScanAsanFakeFrames(ptr %fs, ptr %addr, ptr %beg, ptr %end) #0 {
  %q = call ptr @__asan_addr_is_in_fake_stack(ptr %fs, ptr %addr, ptr %beg, ptr %end)
  %p = call i32 @__asan_address_is_poisoned(ptr %addr)
  ret void
}
define void @HelixRoots_ScanCustomRootRange(ptr %a) #1 {
  ret void
}
attributes #0 = { nounwind uwtable }
attributes #1 = { nounwind sanitize_address uwtable }
"""
    cg5 = CallGraph()
    cg5.parse_ir_text(ir_nosan_bad)
    v5 = audit_nosanitize_scanners(cg5, "self-test", require_all_roots=False)
    assert any("@__asan_memcpy" in v for v in v5), (
        f"Self-test 5 failed to catch @__asan_memcpy in NO_SANITIZE scanner: {v5}"
    )
    assert any("@llvm.memcpy.p0.p0.i64" in v for v in v5), (
        f"Self-test 5 failed to catch @llvm.memcpy in NO_SANITIZE scanner: {v5}"
    )
    assert any("carries sanitize_address" in v and "@HelixRoots_ScanCustomRootRange" in v for v in v5), (
        f"Self-test 5 failed to catch sanitize_address attribute on scanner: {v5}"
    )
    assert not any("__asan_addr_is_in_fake_stack" in v for v in v5), (
        f"Self-test 5 falsely rejected read-only __asan_addr_is_in_fake_stack query: {v5}"
    )
    assert not any("__asan_address_is_poisoned" in v for v in v5), (
        f"Self-test 5 falsely rejected read-only __asan_address_is_poisoned query: {v5}"
    )
    print("  [Self-Test 5 PASS] Caught @__asan_memcpy, @llvm.memcpy, and missing NO_SANITIZE in conservative scanners.")


def compile_tu_to_ir(
    cc: str, src: Path, out_ll: Path, flags: List[str], tmp_dir: Path
) -> Tuple[Path, Optional[str]]:
    cmd = [cc, "-std=gnu11", "-O1", "-emit-llvm", "-S", *flags, str(src), "-o", str(out_ll)]
    env = os.environ.copy()
    env["TMPDIR"] = str(tmp_dir)
    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env)
    if res.returncode != 0:
        return out_ll, f"Failed emitting LLVM IR for {src.name}:\n{res.stderr}"
    return out_ll, None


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
            for line in Path("/proc/self/cgroup").read_text(encoding="utf-8").splitlines():
                parts = line.split(":", 2)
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
            cpu_max = Path(cg_dir) / "cpu.max"
            if cpu_max.exists():
                try:
                    parts = cpu_max.read_text(encoding="utf-8").strip().split()
                    if len(parts) == 2 and parts[0] != "max":
                        q, p = int(parts[0], 10), int(parts[1], 10)
                        if q > 0 and p > 0:
                            cpus = min(cpus, max(1, (q + p - 1) // p))
                except (OSError, ValueError):
                    pass
    for v1_base in ("/sys/fs/cgroup/cpu", "/sys/fs/cgroup/cpu,cpuacct"):
        if os.path.isdir(v1_base):
            for cg_dir in _iter_cgroup_ancestor_paths(v1_base, v1_cpu_rel):
                qf = Path(cg_dir) / "cpu.cfs_quota_us"
                pf = Path(cg_dir) / "cpu.cfs_period_us"
                if qf.exists() and pf.exists():
                    try:
                        q = int(qf.read_text(encoding="utf-8").strip(), 10)
                        p = int(pf.read_text(encoding="utf-8").strip(), 10)
                        if q > 0 and p > 0:
                            cpus = min(cpus, max(1, (q + p - 1) // p))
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
    elif sys.platform == "win32":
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
                mem_mib = int(st.ullTotalPhys) // (1024 * 1024)
        except Exception:
            mem_mib = 0
    elif os.path.exists("/proc/meminfo"):
        try:
            for line in Path("/proc/meminfo").read_text(encoding="utf-8").splitlines():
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
    cg_mem_files: List[Path] = []
    if os.path.isdir("/sys/fs/cgroup"):
        for cg_dir in _iter_cgroup_ancestor_paths("/sys/fs/cgroup", v2_rel):
            cg_mem_files.append(Path(cg_dir) / "memory.max")
    if os.path.isdir("/sys/fs/cgroup/memory"):
        for cg_dir in _iter_cgroup_ancestor_paths("/sys/fs/cgroup/memory", v1_mem_rel):
            cg_mem_files.append(Path(cg_dir) / "memory.limit_in_bytes")
    for cg_path in cg_mem_files:
        if cg_path.exists():
            try:
                raw = cg_path.read_text(encoding="utf-8").strip()
                if raw and raw != "max" and raw.isascii() and raw.isdigit():
                    cg_mib = int(raw, 10) // (1024 * 1024)
                    if 0 < cg_mib < mem_mib:
                        mem_mib = cg_mib
            except (OSError, ValueError):
                pass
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
    parser = argparse.ArgumentParser(
        description="Helix GC Static Gate 7: LLVM IR Transitive Call-Graph & Sanitizer Checker"
    )
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    parser.add_argument("--root", default=str(Path(__file__).resolve().parent.parent))
    parser.add_argument("--jobs", type=int, default=None)
    parser.add_argument("--dump-graph", action="store_true")
    args = parser.parse_args()
    try:
        mem_gib = _detect_effective_mem_gib()
    except ValueError as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    if args.jobs is None:
        args.jobs = max(1, min(_detect_effective_cpus(), max(1, mem_gib // 2), 32))
    elif args.jobs < 1 or args.jobs > 256:
        print(f"ERROR: --jobs must be in 1..256, got {args.jobs}", file=sys.stderr)
        return 2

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

    scanner_srcs = [helix_dir / name for name in NOSANITIZE_SCANNER_TUS]
    for s in scanner_srcs:
        if not s.exists():
            print(f"FAIL [Call-Graph Gate B]: missing scanner TU {s}", file=sys.stderr)
            return 1

    asan_flags = [*flags, "-fsanitize=address"]
    asan_comp_flags = [
        *asan_flags,
        "-DSCALANATIVE_HELIX_COMPRESSED_REFS=1",
        "-DSCALANATIVE_HELIX_COMPRESSED_SHIFT=3",
    ]

    tmp_base = root / "target/Debug"
    tmp_base.mkdir(parents=True, exist_ok=True)
    tmp_dir = Path(tempfile.mkdtemp(prefix="helix_calls_gate.", dir=str(tmp_base)))
    try:
        print("")
        print(f"=== [Call-Graph Gate B] Production & ASan LLVM IR Audit ({len(c_files)} TUs) ===")
        cg = CallGraph()
        cg_asan = CallGraph()
        cg_asan_comp = CallGraph()
        with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as ex:
            prod_futs = [
                ex.submit(compile_tu_to_ir, args.cc, src, tmp_dir / f"{src.stem}.ll", flags, tmp_dir)
                for src in c_files
            ]
            asan_futs = [
                ex.submit(
                    compile_tu_to_ir,
                    args.cc,
                    src,
                    tmp_dir / f"{src.stem}.asan.ll",
                    asan_flags,
                    tmp_dir,
                )
                for src in scanner_srcs
            ]
            asan_comp_futs = [
                ex.submit(
                    compile_tu_to_ir,
                    args.cc,
                    src,
                    tmp_dir / f"{src.stem}.asan_comp.ll",
                    asan_comp_flags,
                    tmp_dir,
                )
                for src in scanner_srcs
            ]

            for fut in concurrent.futures.as_completed(prod_futs):
                out_ll, err = fut.result()
                if err is not None:
                    print(f"FAIL [Call-Graph Gate B]: {err}", file=sys.stderr)
                    return 1
                cg.parse_ir_text(out_ll.read_text(encoding="utf-8", errors="replace"))

            for fut in concurrent.futures.as_completed(asan_futs):
                out_ll, err = fut.result()
                if err is not None:
                    print(f"FAIL [Call-Graph Gate B ASan]: {err}", file=sys.stderr)
                    return 1
                cg_asan.parse_ir_text(out_ll.read_text(encoding="utf-8", errors="replace"))

            for fut in concurrent.futures.as_completed(asan_comp_futs):
                out_ll, err = fut.result()
                if err is not None:
                    print(f"FAIL [Call-Graph Gate B ASan-Compressed]: {err}", file=sys.stderr)
                    return 1
                cg_asan_comp.parse_ir_text(out_ll.read_text(encoding="utf-8", errors="replace"))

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
            print("  [Graph NOSANITIZE_ASAN]")
            for r in NOSANITIZE_SCANNER_ROOTS:
                print(f"    @{r}: raw_callees={sorted(cg_asan.raw_callees.get(r, ()))}")

        violations = audit_call_graph(cg, require_all_roots=True)
        violations.extend(audit_nosanitize_scanners(cg_asan, "64bit-ASan", require_all_roots=True))
        violations.extend(
            audit_nosanitize_scanners(cg_asan_comp, "Compressed-ASan", require_all_roots=True)
        )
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
            f"STW_COORD ({len(STW_COORDINATOR_ROOTS)}), "
            f"NOSANITIZE_ASAN ({len(NOSANITIZE_SCANNER_ROOTS)} x 2 modes) roots - 0 violations."
        )
        return 0
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
