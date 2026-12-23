#define _POSIX_C_SOURCE 199309L
/*
 * bench_reference_map.c - Microbenchmark comparing ReferenceMap (raw & dedup)
 * vs flat int32/int64 offset arrays on real `.llvm_stackmaps` safepoint data.
 *
 * License: Apache-2.0
 */

#include "ReferenceMap.h"
#include "StackFrameSlice.h"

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
  s->sum += *(uintptr_t *)slotPtr;
  s->count++;
}

static void reloc_slot(void *slotPtr, int32_t byteOff, bool isComp, void *ctx) {
  (void)byteOff;
  (void)isComp;
  ScanCtx *s = (ScanCtx *)ctx;
  uintptr_t *p = (uintptr_t *)slotPtr;
  *p += 16U;
  s->count++;
}

static uint32_t direct_lookup(uintptr_t ip, void *ctx) {
  (void)ctx;
  return (uint32_t)ip;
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

  printf("=== Space Summary (n=%u safepoints) ===\n", hdr.numRecords);
  printf("raw .llvm_stackmaps:  %10u B (%6.2f B/sp)\n", hdr.rawStackmapsBytes,
         (double)hdr.rawStackmapsBytes / hdr.numRecords);
  printf("flat int64 array:     %10u B (%6.2f B/sp)\n", hdr.flat64Bytes,
         (double)hdr.flat64Bytes / hdr.numRecords);
  printf("flat int32 array:     %10u B (%6.2f B/sp)\n", hdr.flat32Bytes,
         (double)hdr.flat32Bytes / hdr.numRecords);
  printf("ReferenceMap raw:     %10u B (%6.2f B/sp, %.2fx vs i32)\n",
         hdr.rmRawBytes, (double)hdr.rmRawBytes / hdr.numRecords,
         (double)hdr.flat32Bytes / hdr.rmRawBytes);
  printf("ReferenceMap dedup:   %10u B (%6.2f B/sp, %u unique, %.2fx vs i32, %.2fx vs i64)\n",
         hdr.rmDedupBytes, (double)hdr.rmDedupBytes / hdr.numRecords,
         hdr.rmDedupUnique, (double)hdr.flat32Bytes / hdr.rmDedupBytes,
         (double)hdr.flat64Bytes / hdr.rmDedupBytes);

  /* Simulated stack frame (64 KiB, comfortably holds any slot offset). */
  uint32_t frameBytes = 65536U;
  uintptr_t *frame = (uintptr_t *)calloc(frameBytes / sizeof(uintptr_t),
                                         sizeof(uintptr_t));
  for (uint32_t i = 0; i < frameBytes / sizeof(uintptr_t); ++i) {
    frame[i] = 0x100000U + i * 8U;
  }

  const uint32_t iters = 100U;
  const uint64_t totalSPs = (uint64_t)hdr.numRecords * iters;

  /* 1. Flat int32 scan */
  ScanCtx c1 = {0, 0};
  uint64_t t0 = now_ns();
  for (uint32_t it = 0; it < iters; ++it) {
    for (uint32_t i = 0; i < hdr.numRecords; ++i) {
      uint32_t cnt = recs[i].flat32Count;
      const int32_t *p = flat32 + recs[i].flat32Off;
      for (uint32_t k = 0; k < cnt; ++k) {
        c1.sum += *(uintptr_t *)((uintptr_t)frame + (uint32_t)p[k]);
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
      ReferenceMap_WalkBounded(rmRaw, hdr.rmRawBytes, recs[i].rmRawOff,
                               (uintptr_t)frame, frameBytes, scan_slot, NULL,
                               &c2);
    }
  }
  uint64_t tRmRawScan = now_ns() - t0;

  /* 3. ReferenceMap dedup scan */
  ScanCtx c3 = {0, 0};
  t0 = now_ns();
  for (uint32_t it = 0; it < iters; ++it) {
    for (uint32_t i = 0; i < hdr.numRecords; ++i) {
      ReferenceMap_WalkBounded(rmDedup, hdr.rmDedupBytes, recs[i].rmDedupOff,
                               (uintptr_t)frame, frameBytes, scan_slot, NULL,
                               &c3);
    }
  }
  uint64_t tRmDedupScan = now_ns() - t0;

  /* 4. ReferenceMap dedup in-place relocate */
  ScanCtx c4 = {0, 0};
  t0 = now_ns();
  for (uint32_t it = 0; it < iters; ++it) {
    for (uint32_t i = 0; i < hdr.numRecords; ++i) {
      ReferenceMap_WalkBounded(rmDedup, hdr.rmDedupBytes, recs[i].rmDedupOff,
                               (uintptr_t)frame, frameBytes, reloc_slot, NULL,
                               &c4);
    }
  }
  uint64_t tRmDedupReloc = now_ns() - t0;

  /* 5. StackFrameSlice_WalkRefs (dedup, read-only scan) */
  StackFrameSlice slice;
  StackFrameSlice_Init(&slice, (uintptr_t)frame, frameBytes,
                       STACK_FRAME_SLICE_FLAG_NONE);
  ScanCtx c5 = {0, 0};
  t0 = now_ns();
  for (uint32_t it = 0; it < iters; ++it) {
    for (uint32_t i = 0; i < hdr.numRecords; ++i) {
      if (recs[i].rmDedupOff != 0U) {
        StackFrameSlice_PublishIP(&slice, (uintptr_t)recs[i].rmDedupOff);
        StackFrameSlice_WalkRefs(&slice, rmDedup, hdr.rmDedupBytes,
                                 direct_lookup, NULL, scan_slot, NULL, &c5);
      }
    }
  }
  uint64_t tSliceScan = now_ns() - t0;

  printf("\n=== Decode + Walk Throughput (%u iters x %u safepoints) ===\n",
         iters, hdr.numRecords);
  printf("flat int32 scan:            %6.2f ns/sp (slots=%llu, sum=%llu)\n",
         (double)tFlatScan / totalSPs, (unsigned long long)c1.count,
         (unsigned long long)c1.sum);
  printf("ReferenceMap raw scan:      %6.2f ns/sp (slots=%llu, sum=%llu)\n",
         (double)tRmRawScan / totalSPs, (unsigned long long)c2.count,
         (unsigned long long)c2.sum);
  printf("ReferenceMap dedup scan:    %6.2f ns/sp (slots=%llu, sum=%llu)\n",
         (double)tRmDedupScan / totalSPs, (unsigned long long)c3.count,
         (unsigned long long)c3.sum);
  printf("ReferenceMap dedup reloc:   %6.2f ns/sp (slots=%llu)\n",
         (double)tRmDedupReloc / totalSPs, (unsigned long long)c4.count);
  printf("StackFrameSlice_WalkRefs:   %6.2f ns/sp (slots=%llu, sum=%llu)\n",
         (double)tSliceScan / totalSPs, (unsigned long long)c5.count,
         (unsigned long long)c5.sum);

  free(frame);
  free(recs);
  free(flat32);
  free(rmRaw);
  free(rmDedup);
  return 0;
}
