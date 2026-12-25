# Scala Native Helix GC — Agent Workspace Rules

> **Token-Saving Index**: This file carries only always-on invariants. All detailed 6-layer formal proofs, cross-platform Docker/32-bit commands, GenMC kernels, and pre-commit review commands live in [`nativelib/src/test/formal/helix/VALIDATION.md`](nativelib/src/test/formal/helix/VALIDATION.md) — **read and pass `VALIDATION.md` before every `git commit`**.

## 1. Always-On Workspace & Build Invariants

- **Binary Placement**: Never build or execute Mach-O / test / benchmark binaries in `/tmp` or `/var/folders`. Always use `target/Debug/` (debug/sanitizer/formal) or `target/Release/` (release/benchmark), and pass `TMPDIR="$PWD/target/Debug"` to test/build scripts.
- **Formatting & Linting**:
  - Export `CLANG_FORMAT_PATH=/Library/Developer/CommandLineTools/usr/bin/clang-format` and `CHECK_MODIFIED_ONLY=1` before running `./scripts/check-lint.sh`, `./scripts/scalafmt`, or `git commit`. Never use `--no-verify`.
  - Format ONLY modified C/H files via `/Library/Developer/CommandLineTools/usr/bin/clang-format -i <files>` (do not run `./scripts/clangfmt` globally over untouched upstream files).
- **32/64-bit Compile Guard**: Every Helix GC C file under `nativelib/src/main/resources/scala-native/gc/helix/` must start (after any optional `#ifdef __linux__`/`_GNU_SOURCE` or POSIX feature-test preamble) with `#include <stdint.h>` immediately followed by `#if defined(SCALANATIVE_GC_HELIX)` — **never** include platform headers (such as `<intrin.h>`) before this guard — and must compile & pass cleanly on BOTH 64-bit and 32-bit targets (including single-threaded `SCALANATIVE_GC_HELIX_NO_MMU=1` with zero OS-VM/pthread symbols, Apple `armv7k`/`arm64_32-apple-watchos`, and real 32-bit `i386/alpine` execution).
- **ABI & Modular Layout**: Preserve `sizeof(HelixRegion) == 64`, `HelixBarrierState` layout matching `Lower.scala` / `HelixLowering.scala` / `HelixBarriers.scala`, cache-line isolation on hot concurrent structures, and the modular Helix C layout (`HelixYoungGC.c`, `HelixOldMark.c`, `HelixOldEvac.c`, `HelixFullGC.c`, `HelixStwRoots.c`, `HelixAlloc.c`, `HelixDecay.c`, `HelixWorkers.c`, `HelixBackingStore.{h,c}`, `HelixCollectorInternal.h`, `HelixHeapInternal.h`).
- **Two-Gear Card Cursor Rule**: Never couple empty-region skip stride to active-card scan stride. All parallel card-scanning phases must use Fast Gear (monotonic CAS skipping `Inactive` runs and unallocated tails with zero DRAM reads) + Fine Gear (`64` cards = 32 KiB per claim, 64B cache-line aligned) so concentrated LAFF Old prefixes & Humongous arrays fan out across all cores at `t = 0`.
- **Commit & Push Hygiene**: Use MMR format (`Motivation / Modification / Result`), one logical change per commit, zero AI/`Co-authored-by` trailers, no force-push, never touch untracked `Agent.md`, and **never push to `origin`** unless explicitly instructed.

## 2. Mandatory Pre-Commit Gate (Enforced via `nativelib/src/test/formal/helix/VALIDATION.md`)

Before **every** `git commit`:
1. **Read [`nativelib/src/test/formal/helix/VALIDATION.md`](nativelib/src/test/formal/helix/VALIDATION.md)** and run all applicable gates for the changed code (6-layer formal/WorkSpan/Pacing/Roofline/MCA/GenMC, 4-config C tests `default`/`--asan`/`--ubsan`/`--tsan`, cross-platform 32-bit & Linux/Windows audits, and `check-lint.sh`).
2. **Stage 0 — Self-Adversarial Review First**: Audit the full `git diff` and new files line-by-line across all 6 dimensions and fix every self-identifiable defect until **0 self-found defects remain** (save external review tokens).
3. **Stage 1 — Parallel Dual Independent Review**: Only after Stage 0 is clean, run **both** in parallel:
   - Persistent read-only **independent review subagent** (reuse via `send_message` to preserve KV Cache; pass ONLY diff/files/test outputs, never author narrative), AND
   - External **`qodercli`** adversarial review (using `VALIDATION.md`'s single-pass sliced command).
   Fix every valid `BLOCKER`/`MAJOR` finding, re-verify affected gates, and obtain confirming `0 BLOCKERS / 0 MAJORS` passes from **both** gates before committing.
