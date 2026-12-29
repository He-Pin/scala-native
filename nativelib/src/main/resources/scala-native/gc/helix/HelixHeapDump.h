#ifndef HELIX_HEAP_DUMP_H
#define HELIX_HEAP_DUMP_H

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include <stdbool.h>

struct HelixHeap;

// Sentinel HPROF threadSerial markers used by Helix pin forensics roots
// (`GC_HPROF_FLAG_PIN_ROOTS`). Encoded in standard HPROF 1.0.2 `ROOT_JNI_LOCAL`
// sub-records alongside `frameNumber = regionId` so both Eclipse MAT / IntelliJ
// Profiler and `scripts/inspect-helix-hprof.py` attribute retained memory
// directly to pinned Helix regions without custom wire extensions.
#define HELIX_HPROF_THREAD_SERIAL_PERM_PIN ((uint32_t)0x50494E01U)
#define HELIX_HPROF_THREAD_SERIAL_CYCLE_PIN ((uint32_t)0x50494E02U)

// Write a streaming standard HPROF 1.0.2 binary heap snapshot to `path`.
// Safe to call from a Managed mutator, an Unmanaged mutator, or a non-mutator
// host/monitoring thread; opens/closes the output file outside STW and streams
// fixed-size segments during a single STW pause without GC-heap allocations.
// Returns true on complete flushed write, false on error or NO_MMU builds.
bool HelixHeapDump_WriteHprof(struct HelixHeap *heap, const char *path,
                              uint32_t flags);

// One-shot OOM heap snapshot hook invoked from `HelixHeap_ThrowOutOfMemory`
// when `GC_HELIX_DUMP_ON_OOM=<path>` is set in the environment. Optional
// `GC_HELIX_DUMP_FLAGS` overrides the default `GC_HPROF_FLAG_PIN_ROOTS` mode
// (accepts decimal/hex integer or comma-separated tokens: `omit`, `redact`,
// `live`, `pin`, `stall_timeout`, `none`). Stall-timeout OOMs skip HPROF
// snapshots by default unless `GC_HPROF_FLAG_ON_STALL_TIMEOUT`
// (`stall_timeout`) is explicitly enabled.
void HelixHeapDump_MaybeDumpOnOom(struct HelixHeap *heap);
void HelixHeapDump_MaybeDumpOnOomEx(struct HelixHeap *heap,
                                    bool isStallTimeout);

#endif // defined(SCALANATIVE_GC_HELIX)
#endif // HELIX_HEAP_DUMP_H
