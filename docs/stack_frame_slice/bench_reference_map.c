#define _POSIX_C_SOURCE 199309L
/*
 * bench_reference_map.c - Honest microbenchmark for ReferenceMap v2 &
 * StackFrameSlice v2 on real `.llvm_stackmaps` safepoint data.
 *
 * Includes:
 *   - Dedup pool + PC->mapOffset index table total memory
 *   - Real open-addressing PC hash table lookup (with SFS_StripCodePtr)
 *   - 256 rotated simulated frames & pre-initialized slices (hoisted out of loop)
 *   - Separate ns/all-sp and ns/nonempty reporting
 *   - REFMAP_WALK_RELOCATE and derived 3-step relocation benchmarks
 *   - Strict assert(rc == REFMAP_OK) and cross-mode count/sum parity
 *
 * License: Apache-2.0
 */

#include "ReferenceMap.h"
#include "StackFrameSlice.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
  uint32_t numRecords;
  uint32_t rawStackmapsBytes;
  uint32_t flat32Bytes;
  uint32_t flat64Bytes;
  uint32_t rmRawBytes;
  uint32_t rmDedupBytes;
  uint32_t rmDedupUnique;
} BenchHeader;

typedef struct {
  uint64_t pc;
  uint32_t flat32Off;
  uint32_t flat32Count;
  uint32_t rmRawOff;
  uint32_t rmDedupOff;
} BenchRec;

typedef struct {
  uint64_t keyPC;
  uint32_t mapOffset;
  uint32_t pad;
} PcHashEntry;

typedef struct {
  PcHashEntry *entries;
  uint32_t mask;
} PcHashTable;

static uint64_t mix64(uint64_t x) {
  x ^= x >> 33;
  x *= 0xff51afd7ed558ccdULL;
  x ^= x >> 33;
  x *= 0xc4ceb9fe1a85ec53ULL;
  x ^= x >> 33;
  return x;
}

static void pchash_init(PcHashTable *ht, uint32_t numItems) {
  uint32_t cap = 16U;
  while (cap < numItems * 2U) {
    cap <<= 1;
  }
  ht->entries = (PcHashEntry *)calloc(cap, sizeof(PcHashEntry));
  assert(ht->entries != NULL);
  ht->mask = cap - 1U;
}

static void pchash_insert(PcHashTable *ht, uint64_t pc, uint32_t off) {
  uint32_t idx = (uint32_t)mix64(pc) & ht->mask;
  while (ht->entries[idx].keyPC != 0U) {
    idx = (idx + 1U) & ht->mask;
  }
  ht->entries[idx].keyPC = pc;
  ht->entries[idx].mapOffset = off;
}

static uint32_t pchash_lookup(const PcHashTable *ht, uintptr_t ip) {
  uint64_t key = (uint64_t)SFS_StripCodePtr(ip);
  uint32_t idx = (uint32_t)mix64(key) & ht->mask;
  for (;;) {
    uint64_t k = ht->entries[idx].keyPC;
    if (k == key) {
      return ht->entries[idx].mapOffset;
    }
    if (k == 0U) {
      return REFMAP_UNKNOWN_OFFSET;
    }
    idx = (idx + 1U) & ht->mask;
  }
}

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

typedef struct {
  uintptr_t sum;
  uint64_t count;
} ScanCtx;

static void scan_slot(void *slotPtr, int32_t loc, bool isNarrow, bool isReg,
                      void *ctx) {
  (void)loc; (void)isNarrow; (void)isReg;
  ScanCtx *s = (ScanCtx *)ctx;
  s->sum += SFS_LoadPtrSlot(slotPtr);
  s->count++;
}

static void reloc_slot(void *slotPtr, int32_t loc, bool isNarrow, bool isReg,
                       void *ctx) {
  (void)loc; (void)isNarrow; (void)isReg;
  ScanCtx *s = (ScanCtx *)ctx;
  uintptr_t v = SFS_LoadPtrSlot(slotPtr);
  SFS_StorePtrSlot(slotPtr, v + 16U);
  s->count++;
}

static StackFrameLookupStatus ht_slice_lookup(uintptr_t strippedIP,
                                              SafepointFrameInfo *outInfo,
                                              void *ctx) {
  const PcHashTable *ht = (const PcHashTable *)ctx;
  uint32_t off = pchash_lookup(ht, strippedIP);
  if (off == REFMAP_UNKNOWN_OFFSET) {
    return SFS_LOOKUP_UNKNOWN;
  }
  outInfo->mapOffset = off;
  outInfo->frameSizeBytes = 65536U;
  outInfo->callerSpDeltaBytes = 65536U;
  outInfo->returnAddrOffset = 0;
  return SFS_LOOKUP_EXACT;
}

static void bench_derived_3step(void) {
  uintptr_t frame[16];
  memset(frame, 0, sizeof(frame));
  frame[1] = 0x1000U;
  frame[2] = 0x2000U;
  frame[5] = 0x1018U;
  frame[6] = 0x1040U;
  frame[7] = 0x2008U;

  ReferenceMapRun run = {1, 0U, 2U}; /* slots 1, 2 */
  ReferenceMapDerivedStack ds[3] = {
      {5, 0U}, /* derived slot 5 -> base 0 (slot 1) */
      {6, 0U}, /* derived slot 6 -> base 0 (slot 1) */
      {7, 1U}, /* derived slot 7 -> base 1 (slot 2) */
  };
  ReferenceMapDesc desc = {REFMAP_FLAG_HAS_DERIVED, 1U, &run, 0U, 3U, ds, 0U, NULL};
  uint8_t table[64];
  uint32_t w = 0U;
  assert(ReferenceMap_Encode(&desc, table, (uint32_t)sizeof(table), &w) == REFMAP_OK);

  const uint32_t iters = 200000U;
  ScanCtx ctx = {0, 0};
  uint64_t t0 = now_ns();
  for (uint32_t i = 0U; i < iters; ++i) {
    int rc = ReferenceMap_WalkBounded(table, w, 0U, (uintptr_t)frame,
                                      (uint32_t)sizeof(frame), NULL, 0U,
                                      REFMAP_WALK_RELOCATE, reloc_slot, NULL,
                                      &ctx);
    assert(rc == REFMAP_OK);
  }
  uint64_t elapsed = now_ns() - t0;
  printf("derived 3-step reloc:       %6.2f ns/sp (slots=%llu, d5=%#llx, d7=%#llx)\n",
         (double)elapsed / (double)iters, (unsigned long long)ctx.count,
         (unsigned long long)frame[5], (unsigned long long)frame[7]);
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "Usage: %s <snapshot_v2.bin>\n", argv[0]);
    return 1;
  }
  FILE *f = fopen(argv[1], "rb");
  if (!f) {
    perror("fopen");
    return 1;
  }

  BenchHeader hdr;
  assert(fread(&hdr, sizeof(hdr), 1, f) == 1);
  BenchRec *recs = (BenchRec *)malloc(hdr.numRecords * sizeof(BenchRec));
  int32_t *flat32 = (int32_t *)malloc(hdr.flat32Bytes ? hdr.flat32Bytes : 4U);
  uint8_t *rmRaw = (uint8_t *)malloc(hdr.rmRawBytes ? hdr.rmRawBytes : 4U);
  uint8_t *rmDedup = (uint8_t *)malloc(hdr.rmDedupBytes ? hdr.rmDedupBytes : 4U);
  assert(recs && flat32 && rmRaw && rmDedup);

  assert(fread(recs, sizeof(BenchRec), hdr.numRecords, f) == hdr.numRecords);
  assert(fread(flat32, 1, hdr.flat32Bytes, f) == hdr.flat32Bytes);
  assert(fread(rmRaw, 1, hdr.rmRawBytes, f) == hdr.rmRawBytes);
  assert(fread(rmDedup, 1, hdr.rmDedupBytes, f) == hdr.rmDedupBytes);
  fclose(f);

  PcHashTable ht;
  pchash_init(&ht, hdr.numRecords);
  uint32_t nonEmptyCount = 0U;
  for (uint32_t i = 0U; i < hdr.numRecords; ++i) {
    pchash_insert(&ht, recs[i].pc, recs[i].rmDedupOff);
    if (recs[i].flat32Count > 0U) {
      nonEmptyCount++;
    }
  }
  uint32_t pcIdx8 = hdr.numRecords * 8U;
  uint32_t pcIdx12 = hdr.numRecords * 12U;
  uint32_t htBytes = (ht.mask + 1U) * (uint32_t)sizeof(PcHashEntry);

  printf("=== Space Summary (n=%u SPs, %u non-empty, %u empty) ===\n",
         hdr.numRecords, nonEmptyCount, hdr.numRecords - nonEmptyCount);
  printf("raw .llvm_stackmaps:      %10u B (%6.2f B/sp)\n",
         hdr.rawStackmapsBytes, (double)hdr.rawStackmapsBytes / (double)hdr.numRecords);
  printf("flat int64 array:         %10u B (%6.2f B/sp)\n",
         hdr.flat64Bytes, (double)hdr.flat64Bytes / (double)hdr.numRecords);
  printf("flat int32 array:         %10u B (%6.2f B/sp)\n",
         hdr.flat32Bytes, (double)hdr.flat32Bytes / (double)hdr.numRecords);
  printf("ReferenceMap v2 raw pool: %10u B (%6.2f B/sp, %.2fx vs i32)\n",
         hdr.rmRawBytes, (double)hdr.rmRawBytes / (double)hdr.numRecords,
         (double)hdr.flat32Bytes / (double)hdr.rmRawBytes);
  printf("ReferenceMap v2 dedup:    %10u B (%6.2f B/sp, %u unique, %.2fx vs i32)\n",
         hdr.rmDedupBytes, (double)hdr.rmDedupBytes / (double)hdr.numRecords,
         hdr.rmDedupUnique, (double)hdr.flat32Bytes / (double)hdr.rmDedupBytes);
  printf("dedup + 8B/rec PC index:  %10u B (%6.2f B/sp, %.2fx vs raw)\n",
         hdr.rmDedupBytes + pcIdx8,
         (double)(hdr.rmDedupBytes + pcIdx8) / (double)hdr.numRecords,
         (double)hdr.rawStackmapsBytes / (double)(hdr.rmDedupBytes + pcIdx8));
  printf("dedup + 12B/rec PC index: %10u B (%6.2f B/sp, %.2fx vs raw)\n",
         hdr.rmDedupBytes + pcIdx12,
         (double)(hdr.rmDedupBytes + pcIdx12) / (double)hdr.numRecords,
         (double)hdr.rawStackmapsBytes / (double)(hdr.rmDedupBytes + pcIdx12));
  printf("open-addr PC hash table:  %10u B (%u slots)\n", htBytes, ht.mask + 1U);

  const uint32_t numFrames = 256U;
  const uint32_t frameBytes = 65536U;
  const uint32_t frameWords = frameBytes / (uint32_t)sizeof(uintptr_t);
  uintptr_t *frames = (uintptr_t *)calloc((size_t)numFrames * frameWords,
                                          sizeof(uintptr_t));
  assert(frames != NULL);
  for (uint32_t fi = 0U; fi < numFrames; ++fi) {
    uintptr_t *fp = frames + (size_t)fi * frameWords;
    for (uint32_t w = 0U; w < frameWords; ++w) {
      fp[w] = 0x100000U + ((uintptr_t)fi << 20) + (uintptr_t)w * 8U;
    }
  }

  /* Allocate one pre-published slice per PC pointing into the 256 rotated frames. */
  StackFrameSlice *slices = (StackFrameSlice *)malloc(hdr.numRecords * sizeof(StackFrameSlice));
  assert(slices != NULL);
  for (uint32_t i = 0U; i < hdr.numRecords; ++i) {
    uintptr_t fp = (uintptr_t)(frames + (size_t)(i & 255U) * frameWords);
    StackFrameSlice_Init(&slices[i], fp, frameBytes, 0U, NULL);
    StackFrameSlice_Publish(&slices[i], (uintptr_t)recs[i].pc,
                            false, NULL, NULL);
  }

  const uint32_t iters = 32U;
  const uint64_t totalSPs = (uint64_t)hdr.numRecords * iters;
  const uint64_t totalNonEmpty = (uint64_t)nonEmptyCount * iters;

  ScanCtx c1 = {0, 0};
  uint64_t t0 = now_ns();
  for (uint32_t it = 0U; it < iters; ++it) {
    for (uint32_t i = 0U; i < hdr.numRecords; ++i) {
      uintptr_t fp = (uintptr_t)(frames + (size_t)(i & 255U) * frameWords);
      uint32_t cnt = recs[i].flat32Count;
      const int32_t *p = flat32 + recs[i].flat32Off;
      for (uint32_t k = 0U; k < cnt; ++k) {
        c1.sum += SFS_LoadPtrSlot((const uint8_t *)fp + (intptr_t)p[k]);
        c1.count++;
      }
    }
  }
  uint64_t tFlat = now_ns() - t0;

  ScanCtx c2 = {0, 0};
  t0 = now_ns();
  for (uint32_t it = 0U; it < iters; ++it) {
    for (uint32_t i = 0U; i < hdr.numRecords; ++i) {
      uintptr_t fp = (uintptr_t)(frames + (size_t)(i & 255U) * frameWords);
      int rc = ReferenceMap_WalkBounded(
          rmRaw, hdr.rmRawBytes, recs[i].rmRawOff, fp, frameBytes,
          NULL, 0U, REFMAP_WALK_SCAN_ONLY, scan_slot, NULL, &c2);
      assert(rc == REFMAP_OK);
    }
  }
  uint64_t tRaw = now_ns() - t0;

  ScanCtx c3 = {0, 0};
  t0 = now_ns();
  for (uint32_t it = 0U; it < iters; ++it) {
    for (uint32_t i = 0U; i < hdr.numRecords; ++i) {
      uintptr_t fp = (uintptr_t)(frames + (size_t)(i & 255U) * frameWords);
      int rc = ReferenceMap_WalkBounded(
          rmDedup, hdr.rmDedupBytes, recs[i].rmDedupOff, fp, frameBytes,
          NULL, 0U, REFMAP_WALK_SCAN_ONLY, scan_slot, NULL, &c3);
      assert(rc == REFMAP_OK);
    }
  }
  uint64_t tDedup = now_ns() - t0;

  /* Pre-hoisted ScanChainSTW (measures pure walk + PC hash lookup). */
  ScanCtx c4 = {0, 0};
  t0 = now_ns();
  for (uint32_t it = 0U; it < iters; ++it) {
    for (uint32_t i = 0U; i < hdr.numRecords; ++i) {
      uint32_t walked = 0U;
      int rc = StackFrameSlice_ScanChainSTW(
          &slices[i], rmDedup, hdr.rmDedupBytes, ht_slice_lookup, &ht,
          NULL, NULL, scan_slot, NULL, &c4, &walked);
      assert(rc == REFMAP_OK);
    }
  }
  uint64_t tSliceScan = now_ns() - t0;

  /* Dedup RELOCATE mode benchmark. */
  ScanCtx c5 = {0, 0};
  t0 = now_ns();
  for (uint32_t it = 0U; it < iters; ++it) {
    for (uint32_t i = 0U; i < hdr.numRecords; ++i) {
      uintptr_t fp = (uintptr_t)(frames + (size_t)(i & 255U) * frameWords);
      int rc = ReferenceMap_WalkBounded(
          rmDedup, hdr.rmDedupBytes, recs[i].rmDedupOff, fp, frameBytes,
          NULL, 0U, REFMAP_WALK_RELOCATE, reloc_slot, NULL, &c5);
      assert(rc == REFMAP_OK);
    }
  }
  uint64_t tDedupReloc = now_ns() - t0;

  assert(c1.count == c2.count && c2.count == c3.count && c3.count == c4.count && c3.count == c5.count);
  assert(c1.sum == c2.sum && c2.sum == c3.sum && c3.sum == c4.sum);

  printf("\n=== Decode + Walk Throughput (%u iters x 256 rotated frames) ===\n", iters);
  printf("flat int32 scan:            %6.2f ns/all-sp (%6.2f ns/nonempty) slots=%llu sum=%llu\n",
         (double)tFlat / (double)totalSPs, (double)tFlat / (double)totalNonEmpty,
         (unsigned long long)c1.count, (unsigned long long)c1.sum);
  printf("ReferenceMap v2 raw scan:   %6.2f ns/all-sp (%6.2f ns/nonempty) slots=%llu sum=%llu\n",
         (double)tRaw / (double)totalSPs, (double)tRaw / (double)totalNonEmpty,
         (unsigned long long)c2.count, (unsigned long long)c2.sum);
  printf("ReferenceMap v2 dedup scan: %6.2f ns/all-sp (%6.2f ns/nonempty) slots=%llu sum=%llu\n",
         (double)tDedup / (double)totalSPs, (double)tDedup / (double)totalNonEmpty,
         (unsigned long long)c3.count, (unsigned long long)c3.sum);
  printf("ReferenceMap v2 dedup reloc:%6.2f ns/all-sp (%6.2f ns/nonempty) slots=%llu\n",
         (double)tDedupReloc / (double)totalSPs, (double)tDedupReloc / (double)totalNonEmpty,
         (unsigned long long)c5.count);
  printf("Slice ScanChainSTW+PcHash:  %6.2f ns/all-sp (%6.2f ns/nonempty) slots=%llu sum=%llu\n",
         (double)tSliceScan / (double)totalSPs, (double)tSliceScan / (double)totalNonEmpty,
         (unsigned long long)c4.count, (unsigned long long)c4.sum);
  bench_derived_3step();

  free(slices);
  free(frames);
  free(ht.entries);
  free(recs);
  free(flat32);
  free(rmRaw);
  free(rmDedup);
  return 0;
}
