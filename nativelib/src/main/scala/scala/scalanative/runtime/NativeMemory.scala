package scala.scalanative.runtime

import scala.scalanative.unsafe._

/** Memory outside the GC heap, see nativeMemory.h */
@extern
object NativeMemory {

  /** Adds to the open zones, the bytes they claimed and the bytes their pools
   *  hold.
   */
  @name("scalanative_zone_stats_add")
  def zoneStatsAdd(zones: Long, claimed: Long, reserved: Long): Unit = extern

  /** Writes the open zones, claimed and reserved bytes. */
  @name("scalanative_zone_stats")
  def zoneStats(stats: Ptr[Long]): Unit = extern

  /** OS page size in bytes for page-aligned direct buffers (`io_uring` /
   *  `O_DIRECT`).
   */
  @name("scalanative_direct_memory_page_size")
  def directMemoryPageSize(): CSize = extern

  /** Allocates `size` zeroed off-heap bytes with `alignment` (power of 2, or
   *  `0` for default `calloc` alignment). Must be freed with
   *  [[directMemoryFreeAligned]] passing the same `alignment`.
   */
  @name("scalanative_direct_memory_alloc_aligned")
  def directMemoryAllocAligned(size: CSize, alignment: CSize): Ptr[Byte] =
    extern

  /** Frees memory allocated by [[directMemoryAllocAligned]]. */
  @name("scalanative_direct_memory_free_aligned")
  def directMemoryFreeAligned(
      ptr: Ptr[Byte],
      size: CSize,
      alignment: CSize
  ): Unit = extern

  /** Purges idle off-heap PageStore slices back to the OS (`forceAll = true`
   *  reclaims all currently unused cached slices immediately on quota
   *  pressure). Returns bytes purged.
   */
  @name("scalanative_direct_memory_purge_idle")
  def directMemoryPurgeIdle(forceAll: CBool): Long = extern

  /** Total OS-committed off-heap direct PageStore bytes currently held. */
  @name("scalanative_direct_memory_committed_bytes")
  def directMemoryCommittedBytes(): Long = extern

  /** Adds deltas to live direct buffer count, total capacity, and memory used.
   */
  @name("scalanative_direct_memory_stats_add")
  def directMemoryStatsAdd(count: Long, capacity: Long, used: Long): Unit =
    extern

  /** Writes live direct buffer count, total capacity, and memory used. */
  @name("scalanative_direct_memory_stats")
  def directMemoryStats(stats: Ptr[Long]): Unit = extern

  /** Bytes in use and held by the C allocator; false if unknown. */
  @name("scalanative_native_heap_usage")
  def nativeHeapUsage(used: Ptr[Long], committed: Ptr[Long]): Boolean = extern
}
