#ifndef SCALANATIVE_NATIVE_MEMORY_H
#define SCALANATIVE_NATIVE_MEMORY_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

// Memory of zones, from both the Scala and the C (safe zone) allocators:
// open zones, bytes claimed by them, and bytes their pools hold.
void scalanative_zone_stats_add(int64_t zones, int64_t claimed,
                                int64_t reserved);
// Writes the count, claimed and reserved bytes
void scalanative_zone_stats(int64_t *stats);

// Off-heap direct buffer allocator primitives & BufferPoolMXBean("direct")
// telemetry (shared across all GCs: Helix, Commix, Immix, Boehm, None).
size_t scalanative_direct_memory_page_size(void);
void *scalanative_direct_memory_alloc_aligned(size_t size, size_t alignment);
void scalanative_direct_memory_free_aligned(void *ptr, size_t size,
                                            size_t alignment);
uint64_t scalanative_direct_memory_purge_idle(bool forceAll);
uint64_t scalanative_direct_memory_committed_bytes(void);
void scalanative_direct_memory_stats_add(int64_t countDelta,
                                         int64_t capacityDelta,
                                         int64_t usedDelta);
void scalanative_direct_memory_stats(int64_t *stats);

// Bytes in use and held by the C allocator (malloc); false if unknown
bool scalanative_native_heap_usage(int64_t *used, int64_t *committed);

#endif // SCALANATIVE_NATIVE_MEMORY_H
