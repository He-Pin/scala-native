#define _POSIX_C_SOURCE 199309L
/*
 * bench_reference_map.c - Honest microbenchmark comparing ReferenceMap
 * (raw & dedup) vs flat int32/int64 offset arrays on real `.llvm_stackmaps`
 * safepoint data, including PC->mapOffset index table size and derived-pair
 * 3-step in-place relocation throughput.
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
  uint32_t flat32Off;
  uint32_t flat32Count;
  uint32_t rmRawOff;
  uint32_t rmDedupOff;
} BenchRec;

static uint64_t now_ns(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

typedef struct {
  uintptr_t sum;
  uint64_t count;
} ScanCtx;

static void scan_slot(void *slotPtr, int32_t byteOff, bool isComp, void *ctx) {
  (void)byteOff;
  (void)isComp;
  ScanCtx *s = (ScanCtx *)ctx;
  uintptr_t val = 0U;
  memcpy(&val, slotPtr, sizeof(val));
  s->sum += val;
  s->count++;
}

static void reloc_slot(void *slotPtr, int32_t byteOff, bool isComp, void *ctx) {
  (void)byteOff;
  (void)isComp;
  ScanCtx *s = (ScanCtx *)ctx;
  uintptr_t val = 0U;
  memcpy(&val, slotPtr, sizeof(val));
  val += 16U;
  memcpy(slotPtr, &val, sizeof(val));
  s->count++;
}

static void derived_observer(void *derivedSlotPtr, void *baseSlotPtr,
                             int32_t derivedOff, int32_t baseOff, void *ctx) {
  (void)derivedSlotPtr;
  (void)baseSlotPtr;
  (void)derivedOff;
  (void)baseOff;
  ScanCtx *s = (ScanCtx *)ctx;
  s->count++;
}

static uint32_t direct_lookup(uintptr_t ip, void *ctx) {
  (void)ctx;
  /* ip carries encoded (mapOffset + 1) so ip==0 remains unpublished. */
  return (uint32_t)(ip - 1U);
}

static uint32_t remap_old_empty_off(uint32_t oldOff, uint32_t flat32Count) {
  /* Backward-compatible with snapshots encoded when offset 0 meant empty. */
  if (flat32Count == 0U || oldOff == REFMAP_EMPTY_OFFSET) {
    return REFMAP_EMPTY_OFFSET;
  }
  return oldOff;
}

static void bench_derived_pairs(void) {
  uintptr_t frame[16];
  memset(frame, 0, sizeof(frame));
  frame[1] = 0x1000U;
  frame[2] = 0x2000U;
  frame[5] = 0x1018U;
  frame[6] = 0x1040U;
  frame[7] = 0x2008U;

  ReferenceMapRun runs[] = {{1, 2}};
  ReferenceMapDerived derived[] = {
      {8, 32},  /* base 8  -> derived 40 */
      {8, 40},  /* base 8  -> derived 48 */
      {16, 40}, /* base 16 -> derived 56 */
  };
  ReferenceMapDesc desc = {0, 1, runs, 3, derived};
  uint8_t table[64];
  uint32_t written = 0U;
  int rc = ReferenceMap_Encode(&desc, table, sizeof(table), &written);
  assert(rc == REFMAP_OK);

  const uint32_t iters = 200000U;
  ScanCtx ctx = {0, 0};
  uint64_t t0 = now_ns();
  for (uint32_t i = 0; i < iters; ++i) {
    rc = ReferenceMap_WalkBounded(table, written, 0U, (uintptr_t)frame,
                                  sizeof(frame), reloc_slot, derived_observer,
                                  &ctx);
    assert(rc == REFMAP_OK);
  }
  uint64_t elapsed = now_ns() - t0;
  printf("derived 3-step reloc:       %6.2f ns/sp (visits=%llu, derivedA=%#llx, derivedB=%#llx)\n",
         (double)elapsed / iters, (unsigned long long)ctx.count,
         (unsigned long long)frame[5], (unsigned long long)frame[7]);
}

int main(int argc, char **argv) {
  if (argc != 2) {
    fprintf(stderr, "Usage: %s <snapshot.bin>\n", argv[0]);
    return 1;
  }
  FILE *f = fopen(argv[1], "rb");
  if (!f) {
    perror("fopen");
    return 1;
  }

  BenchHeader hdr;
  if (fread(&hdr, sizeof(hdr), 1, f) != 1) {
    fclose(f);
    return 1;
  }

  BenchRec *recs = (BenchRec *)malloc(hdr.numRecords * sizeof(BenchRec));
  int32_t *flat32 = (int32_t *)malloc(hdr.flat32Bytes ? hdr.flat32Bytes : 4);
  uint8_t *rmRaw = (uint8_t *)malloc(hdr.rmRawBytes ? hdr.rmRawBytes : 4);
  uint8_t *rmDedup = (uint8_t *)malloc(hdr.rmDedupBytes ? hdr.rmDedupBytes : 4);
  if (!recs || !flat32 || !rmRaw || !rmDedup) {
    fclose(f);
    return 1;
  }

  if (fread(recs, sizeof(BenchRec), hdr.numRecords, f) != hdr.numRecords ||
      fread(flat32, 1, hdr.flat32Bytes, f) != hdr.flat32Bytes ||
      fread(rmRaw, 1, hdr.rmRawBytes, f) != hdr.rmRawBytes ||
      fread(rmDedup, 1, hdr.rmDedupBytes, f) != hdr.rmDedupBytes) {
    fclose(f);
    return 1;
  }
  fclose(f);

  uint32_t nonEmptyCount = 0U;
  for (uint32_t i = 0; i < hdr.numRecords; ++i) {
    recs[i].rmRawOff = remap_old_empty_off(recs[i].rmRawOff, recs[i].flat32Count);
    recs[i].rmDedupOff = remap_old_empty_off(recs[i].rmDedupOff, recs[i].flat32Count);
    if (recs[i].flat32Count > 0U) {
      nonEmptyCount++;
    }
  }

  /* PC -> mapOffset index table sizes (not included in pool-only byte count). */
  uint32_t pcIndex12Bytes = hdr.numRecords * 12U; /* {uint64_t pc, uint32_t off} */
  uint32_t pcIndex8Bytes = hdr.numRecords * 8U;   /* {int32_t relPc, uint32_t off} */
  uint32_t dedupPlusIdx8 = hdr.rmDedupBytes + pcIndex8Bytes;
  uint32_t dedupPlusIdx12 = hdr.rmDedupBytes + pcIndex12Bytes;

  printf("=== Space Summary (n=%u safepoints, %u non-empty, %u empty) ===\n",
         hdr.numRecords, nonEmptyCount, hdr.numRecords - nonEmptyCount);
  printf("raw .llvm_stackmaps:      %10u B (%6.2f B/sp)\n", hdr.rawStackmapsBytes,
         (double)hdr.rawStackmapsBytes / hdr.numRecords);
  printf("flat int64 array:         %10u B (%6.2f B/sp)\n", hdr.flat64Bytes,
         (double)hdr.flat64Bytes / hdr.numRecords);
  printf("flat int32 array:         %10u B (%6.2f B/sp)\n", hdr.flat32Bytes,
         (double)hdr.flat32Bytes / hdr.numRecords);
  printf("ReferenceMap raw pool:    %10u B (%6.2f B/sp, %.2fx vs i32)\n",
         hdr.rmRawBytes, (double)hdr.rmRawBytes / hdr.numRecords,
         (double)hdr.flat32Bytes / hdr.rmRawBytes);
  printf("ReferenceMap dedup pool:  %10u B (%6.2f B/sp, %u unique, %.2fx vs i32, %.2fx vs i64)\n",
         hdr.rmDedupBytes, (double)hdr.rmDedupBytes / hdr.numRecords,
         hdr.rmDedupUnique, (double)hdr.flat32Bytes / hdr.rmDedupBytes,
         (double)hdr.flat64Bytes / hdr.rmDedupBytes);
  printf("PC->off index (8B/rec):   %10u B (dedup+idx8  = %10u B, %6.2f B/sp)\n",
         pcIndex8Bytes, dedupPlusIdx8, (double)dedupPlusIdx8 / hdr.numRecords);
  printf("PC->off index (12B/rec):  %10u B (dedup+idx12 = %10u B, %6.2f B/sp)\n",
         pcIndex12Bytes, dedupPlusIdx12, (double)dedupPlusIdx12 / hdr.numRecords);

  /* Simulated stack frame (64 KiB, comfortably holds any slot offset). */
  uint32_t frameBytes = 65536U;
  uintptr_t *frame = (uintptr_t *)calloc(frameBytes / sizeof(uintptr_t),
                                         sizeof(uintptr_t));
  for (uint32_t i = 0; i < frameBytes / sizeof(uintptr_t); ++i) {
    frame[i] = 0x100000U + i * 8U;
  }

  const uint32_t iters = 100U;
  const uint64_t totalSPs = (uint64_t)hdr.numRecords * iters;
  const uint64_t totalNonEmptySPs = (uint64_t)nonEmptyCount * iters;

  /* 1. Flat int32 scan (proper signed intptr_t sign extension). */
  ScanCtx c1 = {0, 0};
  uint64_t t0 = now_ns();
  for (uint32_t it = 0; it < iters; ++it) {
    for (uint32_t i = 0; i < hdr.numRecords; ++i) {
      uint32_t cnt = recs[i].flat32Count;
      const int32_t *p = flat32 + recs[i].flat32Off;
      for (uint32_t k = 0; k < cnt; ++k) {
        uintptr_t val = 0U;
        intptr_t off = (intptr_t)p[k];
        memcpy(&val, (const uint8_t *)frame + off, sizeof(val));
        c1.sum += val;
        c1.count++;
      }
    }
  }
  uint64_t tFlatScan = now_ns() - t0;

  /* 2. ReferenceMap raw scan */
  ScanCtx c2 = {0, 0};
  t0 = now_ns();
  for (uint32_t it = 0; it < iters; ++it) {
    for (uint32_t i = 0; i < hdr.numRecords; ++i) {
      int rc = ReferenceMap_WalkBounded(rmRaw, hdr.rmRawBytes, recs[i].rmRawOff,
                                        (uintptr_t)frame, frameBytes,
                                        scan_slot, NULL, &c2);
      assert(rc == REFMAP_OK);
    }
  }
  uint64_t tRmRawScan = now_ns() - t0;

  /* 3. ReferenceMap dedup scan */
  ScanCtx c3 = {0, 0};
  t0 = now_ns();
  for (uint32_t it = 0; it < iters; ++it) {
    for (uint32_t i = 0; i < hdr.numRecords; ++i) {
      int rc = ReferenceMap_WalkBounded(rmDedup, hdr.rmDedupBytes,
                                        recs[i].rmDedupOff, (uintptr_t)frame,
                                        frameBytes, scan_slot, NULL, &c3);
      assert(rc == REFMAP_OK);
    }
  }
  uint64_t tRmDedupScan = now_ns() - t0;

  /* 4. ReferenceMap dedup in-place relocate */
  ScanCtx c4 = {0, 0};
  t0 = now_ns();
  for (uint32_t it = 0; it < iters; ++it) {
    for (uint32_t i = 0; i < hdr.numRecords; ++i) {
      int rc = ReferenceMap_WalkBounded(rmDedup, hdr.rmDedupBytes,
                                        recs[i].rmDedupOff, (uintptr_t)frame,
                                        frameBytes, reloc_slot, NULL, &c4);
      assert(rc == REFMAP_OK);
    }
  }
  uint64_t tRmDedupReloc = now_ns() - t0;

  /* 5. StackFrameSlice_WalkRefs (all safepoints, including empty!). */
  StackFrameSlice slice;
  StackFrameSlice_Init(&slice, (uintptr_t)frame, frameBytes,
                       STACK_FRAME_SLICE_FLAG_NONE);
  ScanCtx c5 = {0, 0};
  t0 = now_ns();
  for (uint32_t it = 0; it < iters; ++it) {
    for (uint32_t i = 0; i < hdr.numRecords; ++i) {
      uintptr_t ip = (recs[i].rmDedupOff == REFMAP_EMPTY_OFFSET)
                         ? ((uintptr_t)REFMAP_EMPTY_OFFSET + 1U)
                         : ((uintptr_t)recs[i].rmDedupOff + 1U);
      StackFrameSlice_PublishIP(&slice, ip);
      int rc = StackFrameSlice_WalkRefs(&slice, rmDedup, hdr.rmDedupBytes,
                                        direct_lookup, NULL, scan_slot, NULL,
                                        &c5);
      assert(rc == REFMAP_OK);
    }
  }
  uint64_t tSliceScan = now_ns() - t0;

  assert(c1.count == c2.count && c2.count == c3.count && c3.count == c5.count);
  assert(c1.sum == c2.sum && c2.sum == c3.sum);

  printf("\n=== Decode + Walk Throughput (%u iters x %u all / %u non-empty SPs) ===\n",
         iters, hdr.numRecords, nonEmptyCount);
  printf("flat int32 scan:            %6.2f ns/all-sp (%6.2f ns/nonempty) slots=%llu sum=%llu\n",
         (double)tFlatScan / (double)totalSPs, (double)tFlatScan / (double)totalNonEmptySPs,
         (unsigned long long)c1.count, (unsigned long long)c1.sum);
  printf("ReferenceMap raw scan:      %6.2f ns/all-sp (%6.2f ns/nonempty) slots=%llu sum=%llu\n",
         (double)tRmRawScan / (double)totalSPs, (double)tRmRawScan / (double)totalNonEmptySPs,
         (unsigned long long)c2.count, (unsigned long long)c2.sum);
  printf("ReferenceMap dedup scan:    %6.2f ns/all-sp (%6.2f ns/nonempty) slots=%llu sum=%llu\n",
         (double)tRmDedupScan / (double)totalSPs, (double)tRmDedupScan / (double)totalNonEmptySPs,
         (unsigned long long)c3.count, (unsigned long long)c3.sum);
  printf("ReferenceMap dedup reloc:   %6.2f ns/all-sp (%6.2f ns/nonempty) slots=%llu\n",
         (double)tRmDedupReloc / (double)totalSPs, (double)tRmDedupReloc / (double)totalNonEmptySPs,
         (unsigned long long)c4.count);
  printf("StackFrameSlice_WalkRefs:   %6.2f ns/all-sp (%6.2f ns/nonempty) slots=%llu sum=%llu\n",
         (double)tSliceScan / (double)totalSPs, (double)tSliceScan / (double)totalNonEmptySPs,
         (unsigned long long)c5.count, (unsigned long long)c5.sum);
  bench_derived_pairs();

  free(frame);
  free(recs);
  free(flat32);
  free(rmRaw);
  free(rmDedup);
  return 0;
}
