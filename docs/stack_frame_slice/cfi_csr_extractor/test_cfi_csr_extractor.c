/*
 * test_cfi_csr_extractor.c - Unit tests and real ELF .eh_frame coverage
 * verifier for CfiCsrExtractor.
 *
 * SPDX-License-Identifier: Apache-2.0
 */

#include "CfiCsrExtractor.h"

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---------- Minimal byte-buffer builder for synthetic .eh_frame ---------- */
typedef struct ByteBuf {
  uint8_t *data;
  size_t len;
  size_t cap;
} ByteBuf;

static void bb_init(ByteBuf *b) {
  b->cap = 256U;
  b->len = 0U;
  b->data = (uint8_t *)malloc(b->cap);
  assert(b->data != NULL);
}

static void bb_free(ByteBuf *b) {
  free(b->data);
  b->data = NULL;
  b->len = 0U;
  b->cap = 0U;
}

static void bb_reserve(ByteBuf *b, size_t extra) {
  if (b->len + extra <= b->cap) return;
  while (b->cap < b->len + extra) b->cap *= 2U;
  b->data = (uint8_t *)realloc(b->data, b->cap);
  assert(b->data != NULL);
}

static void bb_u8(ByteBuf *b, uint8_t v) {
  bb_reserve(b, 1U);
  b->data[b->len++] = v;
}

static void bb_u16(ByteBuf *b, uint16_t v) {
  bb_reserve(b, 2U);
  memcpy(b->data + b->len, &v, 2U);
  b->len += 2U;
}

static void bb_u32(ByteBuf *b, uint32_t v) {
  bb_reserve(b, 4U);
  memcpy(b->data + b->len, &v, 4U);
  b->len += 4U;
}

static void bb_u64(ByteBuf *b, uint64_t v) {
  bb_reserve(b, 8U);
  memcpy(b->data + b->len, &v, 8U);
  b->len += 8U;
}

static void bb_bytes(ByteBuf *b, const void *src, size_t n) {
  if (n == 0U) return;
  bb_reserve(b, n);
  memcpy(b->data + b->len, src, n);
  b->len += n;
}

static void bb_uleb(ByteBuf *b, uint64_t v) {
  do {
    uint8_t byte = (uint8_t)(v & 0x7FU);
    v >>= 7U;
    if (v != 0U) byte |= 0x80U;
    bb_u8(b, byte);
  } while (v != 0U);
}

static void bb_sleb(ByteBuf *b, int64_t v) {
  bool more = true;
  while (more) {
    uint8_t byte = (uint8_t)((uint64_t)v & 0x7FU);
    v >>= 7;
    if ((v == 0 && (byte & 0x40U) == 0U) ||
        (v == -1 && (byte & 0x40U) != 0U)) {
      more = false;
    } else {
      byte |= 0x80U;
    }
    bb_u8(b, byte);
  }
}

static size_t bb_begin_record(ByteBuf *b) {
  size_t off = b->len;
  bb_u32(b, 0U); /* placeholder length */
  return off;
}

static void bb_end_record(ByteBuf *b, size_t start) {
  while ((b->len - start) % 4U != 0U) {
    bb_u8(b, 0x00U); /* DW_CFA_nop padding */
  }
  uint32_t bodyLen = (uint32_t)(b->len - start - 4U);
  memcpy(b->data + start, &bodyLen, 4U);
}

/* ---------- Synthetic x86_64 CIE helper ---------- */
static size_t emit_x86_64_cie(ByteBuf *b) {
  size_t cieOff = bb_begin_record(b);
  bb_u32(b, 0U);         /* CIE ID = 0 */
  bb_u8(b, 1U);          /* version 1 */
  bb_bytes(b, "zR", 3U); /* augmentation */
  bb_uleb(b, 1U);        /* code_align = 1 */
  bb_sleb(b, -8);        /* data_align = -8 */
  bb_u8(b, 16U);         /* ra_reg = rip (16) */
  bb_uleb(b, 1U);        /* aug data len = 1 */
  bb_u8(b, 0x04U);       /* DW_EH_PE_udata8 (absolute 64-bit) */
  /* DW_CFA_def_cfa rsp(7), +8 */
  bb_u8(b, 0x0CU);
  bb_uleb(b, 7U);
  bb_uleb(b, 8U);
  /* DW_CFA_offset rip(16), 1 (* -8 = -8) */
  bb_u8(b, (uint8_t)(0x80U | 16U));
  bb_uleb(b, 1U);
  bb_end_record(b, cieOff);
  return cieOff;
}

static void emit_fde_header(ByteBuf *b,
                            size_t *outStart,
                            size_t cieOff,
                            uint64_t pcBegin,
                            uint64_t pcRange) {
  size_t fdeOff = bb_begin_record(b);
  uint32_t ciePtr = (uint32_t)((fdeOff + 4U) - cieOff);
  bb_u32(b, ciePtr);
  bb_u64(b, pcBegin);
  bb_u64(b, pcRange);
  bb_uleb(b, 0U); /* z aug data len = 0 */
  *outStart = fdeOff;
}

/* ---------- Test 1: x86_64 SP-based CSRs, FP-based, split epilogue, dynamic ---------- */
static void test_x86_64_synthetic(void) {
  ByteBuf b;
  bb_init(&b);
  size_t cieOff = emit_x86_64_cie(&b);

  /* FDE 1: SP-based frame pushing rbp, r12..r15, rbx, then sub rsp, 64. */
  size_t f1 = 0U;
  emit_fde_header(&b, &f1, cieOff, 0x1000U, 0x80U);
  bb_u8(&b, 0x41U); /* advance_loc 1 */
  bb_u8(&b, 0x0EU); bb_uleb(&b, 16U); /* def_cfa_offset 16 */
  bb_u8(&b, 0x86U); bb_uleb(&b, 2U);  /* rbp @ CFA-16 */
  bb_u8(&b, 0x42U); /* advance_loc 2 */
  bb_u8(&b, 0x0EU); bb_uleb(&b, 24U); /* def_cfa_offset 24 */
  bb_u8(&b, 0x8CU); bb_uleb(&b, 3U);  /* r12 @ CFA-24 */
  bb_u8(&b, 0x42U);
  bb_u8(&b, 0x0EU); bb_uleb(&b, 32U);
  bb_u8(&b, 0x8DU); bb_uleb(&b, 4U);  /* r13 @ CFA-32 */
  bb_u8(&b, 0x42U);
  bb_u8(&b, 0x0EU); bb_uleb(&b, 40U);
  bb_u8(&b, 0x8EU); bb_uleb(&b, 5U);  /* r14 @ CFA-40 */
  bb_u8(&b, 0x42U);
  bb_u8(&b, 0x0EU); bb_uleb(&b, 48U);
  bb_u8(&b, 0x8FU); bb_uleb(&b, 6U);  /* r15 @ CFA-48 */
  bb_u8(&b, 0x41U);
  bb_u8(&b, 0x0EU); bb_uleb(&b, 56U);
  bb_u8(&b, 0x83U); bb_uleb(&b, 7U);  /* rbx @ CFA-56 */
  bb_u8(&b, 0x44U); /* advance_loc 4 (sub rsp, 64) */
  bb_u8(&b, 0x0EU); bb_uleb(&b, 120U); /* CFA = RSP + 120 */
  /* Split epilogue using remember_state / restore_state */
  bb_u8(&b, 0x40U | 0x10U); /* +0x10 -> pc = 0x101E */
  bb_u8(&b, 0x0AU); /* DW_CFA_remember_state */
  bb_u8(&b, 0x0EU); bb_uleb(&b, 8U);   /* epilogue popped back to CFA=RSP+8 */
  bb_u8(&b, 0xC3U); /* restore rbx */
  bb_u8(&b, 0x48U); /* +0x08 -> pc = 0x1026 */
  bb_u8(&b, 0x0BU); /* DW_CFA_restore_state */
  /* After restore_state, rbx and CFA=RSP+120 must be active again. */
  bb_end_record(&b, f1);

  /* FDE 2: FP-based frame (CFA = RBP + 16). */
  size_t f2 = 0U;
  emit_fde_header(&b, &f2, cieOff, 0x2000U, 0x40U);
  bb_u8(&b, 0x41U);
  bb_u8(&b, 0x0EU); bb_uleb(&b, 16U);
  bb_u8(&b, 0x86U); bb_uleb(&b, 2U); /* rbp @ CFA-16 */
  bb_u8(&b, 0x43U);
  bb_u8(&b, 0x0DU); bb_uleb(&b, 6U); /* def_cfa_register rbp(6) */
  bb_u8(&b, 0x05U); bb_uleb(&b, 3U); bb_uleb(&b, 3U); /* offset_extended rbx @ CFA-24 */
  bb_u8(&b, 0x11U); bb_uleb(&b, 14U); bb_sleb(&b, 4); /* offset_extended_sf r14 @ CFA-32 */
  bb_u8(&b, 0x2EU); bb_uleb(&b, 16U); /* GNU_args_size 16 */
  bb_end_record(&b, f2);

  /* FDE 3: Dynamic CFA expression (alloca / variable stack). */
  size_t f3 = 0U;
  emit_fde_header(&b, &f3, cieOff, 0x3000U, 0x20U);
  bb_u8(&b, 0x44U);
  bb_u8(&b, 0x0FU); /* DW_CFA_def_cfa_expression */
  bb_uleb(&b, 2U);
  bb_u8(&b, 0x77U); /* DW_OP_breg7 */
  bb_u8(&b, 0x08U);
  bb_end_record(&b, f3);

  /* FDE 4: Advance_loc1/2/4 + def_cfa_sf / def_cfa_offset_sf / same_value / undefined */
  size_t f4 = 0U;
  emit_fde_header(&b, &f4, cieOff, 0x4000U, 0x20000U);
  bb_u8(&b, 0x02U); bb_u8(&b, 10U);           /* advance_loc1 +10 -> 0x400A */
  bb_u8(&b, 0x12U); bb_uleb(&b, 7U); bb_sleb(&b, -4); /* def_cfa_sf rsp, (-4*-8)=+32 */
  bb_u8(&b, 0x03U); bb_u16(&b, 300U);         /* advance_loc2 +300 -> 0x4136 */
  bb_u8(&b, 0x13U); bb_sleb(&b, -6);          /* def_cfa_offset_sf (-6*-8)=+48 */
  bb_u8(&b, 0x08U); bb_uleb(&b, 3U);          /* same_value rbx */
  bb_u8(&b, 0x07U); bb_uleb(&b, 15U);         /* undefined r15 */
  bb_u8(&b, 0x04U); bb_u32(&b, 0x10000U);     /* advance_loc4 +65536 */
  bb_u8(&b, 0x8CU); bb_uleb(&b, 2U);          /* r12 @ CFA-16 */
  bb_end_record(&b, f4);

  bb_u32(&b, 0U); /* .eh_frame terminator */

  CfiCsrOptions opts;
  memset(&opts, 0, sizeof(opts));
  opts.arch = CFI_ARCH_X86_64;
  opts.allowFpFrameSizeFallback = false;

  CfiCsrIndex idx;
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
  assert(idx.cieCount == 1U);
  assert(idx.fdeCount == 4U);

  /* Query FDE 1 body (0x1010) */
  CfiResolvedFrame rf;
  assert(CfiCsrIndex_Query(&idx, 0x1010U, UINT32_MAX, &rf) == CFI_STATUS_OK_SP_BASED);
  assert(rf.callerSpDeltaBytes == 120U);
  assert(rf.hasReturnAddrOffset && rf.returnAddrOffset == 112);
  /* All 6 x86_64 CSRs present: bits 0..5 = 0x3F */
  assert(rf.csrPresentMask == 0x3FU);
  assert(rf.csrSaveOffsets[0] == 64U);  /* rbx: 120 - 56 */
  assert(rf.csrSaveOffsets[1] == 104U); /* rbp: 120 - 16 */
  assert(rf.csrSaveOffsets[2] == 96U);  /* r12: 120 - 24 */
  assert(rf.csrSaveOffsets[3] == 88U);  /* r13: 120 - 32 */
  assert(rf.csrSaveOffsets[4] == 80U);  /* r14: 120 - 40 */
  assert(rf.csrSaveOffsets[5] == 72U);  /* r15: 120 - 48 */

  /* Query FDE 1 epilogue (0x1020) — rbx restored, CFA=RSP+8 */
  assert(CfiCsrIndex_Query(&idx, 0x1020U, UINT32_MAX, &rf) == CFI_STATUS_INVALID_OFFSET);
  assert((rf.csrCfaPresentMask & (1U << 0)) == 0U); /* rbx restored */

  /* Query FDE 1 post-restore_state (0x1030) — full state restored */
  assert(CfiCsrIndex_Query(&idx, 0x1030U, UINT32_MAX, &rf) == CFI_STATUS_OK_SP_BASED);
  assert(rf.callerSpDeltaBytes == 120U);
  assert(rf.csrPresentMask == 0x3FU);
  assert(rf.csrSaveOffsets[0] == 64U);

  /* Query FDE 2 FP-based without fallback -> FP_BASED_UNRESOLVED */
  assert(CfiCsrIndex_Query(&idx, 0x2010U, UINT32_MAX, &rf) ==
         CFI_STATUS_FP_BASED_UNRESOLVED);
  assert(rf.cfaReg == 6U && rf.cfaOffset == 16);
  assert((rf.csrCfaPresentMask & ((1U << 0) | (1U << 1) | (1U << 4))) ==
         ((1U << 0) | (1U << 1) | (1U << 4)));
  assert(rf.csrOffsetsFromCfa[0] == -24);
  assert(rf.csrOffsetsFromCfa[1] == -16);
  assert(rf.csrOffsetsFromCfa[4] == -32);

  /* Query FDE 3 dynamic expression -> DYNAMIC_CFA */
  assert(CfiCsrIndex_Query(&idx, 0x3010U, UINT32_MAX, &rf) ==
         CFI_STATUS_DYNAMIC_CFA);

  /* Query FDE 4 advance_loc1/2/4 + _sf */
  assert(CfiCsrIndex_Query(&idx, 0x14200U, UINT32_MAX, &rf) ==
         CFI_STATUS_OK_SP_BASED);
  assert(rf.callerSpDeltaBytes == 48U);
  assert(rf.csrPresentMask == (1U << 2)); /* only r12 saved */
  assert(rf.csrSaveOffsets[2] == 32U);    /* 48 - 16 */

  /* Verify StackMapCsrSaveHook compatibility directly */
  StackMapCsrSaveHook hook = CfiCsrExtractor_Hook;
  SafepointFrameInfo sfi;
  memset(&sfi, 0, sizeof(sfi));
  assert(hook(0x1000U, 0x1010U, 112U, &sfi, &idx) == true);
  assert(sfi.csrPresentMask == 0x3FU);
  assert(sfi.csrSaveOffsets[0] == 64U && sfi.csrSaveOffsets[1] == 104U && sfi.csrSaveOffsets[5] == 72U);
  assert(sfi.callerSpDeltaBytes == 120U);
  assert(sfi.returnAddrOffset == 112);
  assert(hook(0x3000U, 0x3010U, 0U, &sfi, &idx) == false);
  assert(sfi.csrPresentMask == 0U);

  /* Re-parse with FP fallback enabled */
  CfiCsrIndex_Destroy(&idx);
  opts.allowFpFrameSizeFallback = true;
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
  assert(CfiCsrIndex_Query(&idx, 0x2010U, 56U, &rf) == CFI_STATUS_OK_FP_BASED);
  /* SP->CFA = frameSize(56) + ra(8) = 64 */
  assert(rf.callerSpDeltaBytes == 64U);
  assert(rf.csrSaveOffsets[0] == 40U); /* rbx: 64 - 24 */
  assert(rf.csrSaveOffsets[1] == 48U); /* rbp: 64 - 16 */
  assert(rf.csrSaveOffsets[4] == 32U); /* r14: 64 - 32 */

  CfiCsrIndex_Destroy(&idx);
  bb_free(&b);
  printf("[PASS] x86_64 synthetic CFI tests\n");
}

/* ---------- Test 2: AArch64 AAPCS64 CIE/FDE ---------- */
static void test_aarch64_synthetic(void) {
  ByteBuf b;
  bb_init(&b);

  size_t cieOff = bb_begin_record(&b);
  bb_u32(&b, 0U);
  bb_u8(&b, 1U);
  bb_bytes(&b, "zR", 3U);
  bb_uleb(&b, 4U);  /* code_align = 4 */
  bb_sleb(&b, -8);  /* data_align = -8 */
  bb_u8(&b, 30U);   /* ra_reg = x30 (LR) */
  bb_uleb(&b, 1U);
  bb_u8(&b, 0x04U); /* DW_EH_PE_udata8 */
  /* DW_CFA_def_cfa sp(31), 0 */
  bb_u8(&b, 0x0CU); bb_uleb(&b, 31U); bb_uleb(&b, 0U);
  bb_end_record(&b, cieOff);

  size_t f1 = 0U;
  emit_fde_header(&b, &f1, cieOff, 0x10000U, 0x100U);
  bb_u8(&b, 0x41U); /* +4 bytes */
  bb_u8(&b, 0x0EU); bb_uleb(&b, 96U); /* CFA = SP + 96 */
  bb_u8(&b, 0x80U | 30U); bb_uleb(&b, 11U); /* x30 @ CFA-88 -> SP+8 */
  bb_u8(&b, 0x80U | 29U); bb_uleb(&b, 12U); /* x29 @ CFA-96 -> SP+0 */
  bb_u8(&b, 0x80U | 19U); bb_uleb(&b, 1U);  /* x19 @ CFA-8  -> SP+88 */
  bb_u8(&b, 0x80U | 20U); bb_uleb(&b, 2U);  /* x20 @ CFA-16 -> SP+80 */
  bb_u8(&b, 0x80U | 28U); bb_uleb(&b, 10U); /* x28 @ CFA-80 -> SP+16 */
  bb_end_record(&b, f1);

  bb_u32(&b, 0U);

  CfiCsrOptions opts;
  memset(&opts, 0, sizeof(opts));
  opts.arch = CFI_ARCH_AARCH64;

  CfiCsrIndex idx;
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);

  CfiResolvedFrame rf;
  assert(CfiCsrIndex_Query(&idx, 0x10010U, UINT32_MAX, &rf) ==
         CFI_STATUS_OK_SP_BASED);
  assert(rf.callerSpDeltaBytes == 96U);
  assert(rf.hasReturnAddrOffset && rf.returnAddrOffset == 8);
  assert(rf.csrSaveOffsets[0] == 88U);  /* x19 */
  assert(rf.csrSaveOffsets[1] == 80U);  /* x20 */
  assert(rf.csrSaveOffsets[9] == 16U);  /* x28 */
  assert(rf.csrSaveOffsets[10] == 0U);  /* x29 */
  assert(rf.csrPresentMask == ((1U << 0) | (1U << 1) | (1U << 9) | (1U << 10)));

  CfiCsrIndex_Destroy(&idx);
  bb_free(&b);
  printf("[PASS] AArch64 synthetic CFI tests\n");
}

/* ---------- Test 3: Truncated / malformed / DoS rejection ---------- */
static void test_malformed_and_dos(void) {
  CfiCsrIndex idx;
  CfiCsrOptions opts;
  memset(&opts, 0, sizeof(opts));
  opts.arch = CFI_ARCH_X86_64;

  /* 1. NULL buffer with non-zero length */
  assert(CfiCsrIndex_Parse(&idx, NULL, 16U, &opts) == CFI_ERR_ARG);

  /* 2. Truncated tail (< 4 bytes) */
  uint8_t tail2[2] = { 0x01U, 0x02U };
  assert(CfiCsrIndex_Parse(&idx, tail2, sizeof(tail2), &opts) == CFI_ERR_TRUNCATED);

  /* 3. Length larger than remaining buffer */
  uint8_t huge[8] = { 0xFFU, 0x00U, 0x00U, 0x00U, 0x00U, 0x00U, 0x00U, 0x00U };
  assert(CfiCsrIndex_Parse(&idx, huge, sizeof(huge), &opts) == CFI_ERR_TRUNCATED);

  /* 4. Unterminated augmentation string */
  ByteBuf b;
  bb_init(&b);
  size_t c = bb_begin_record(&b);
  bb_u32(&b, 0U);
  bb_u8(&b, 1U);
  for (int i = 0; i < 80; i++) bb_u8(&b, 'z');
  bb_end_record(&b, c);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_ERR_FORMAT);
  bb_free(&b);

  /* 5. Invalid backward CIE pointer in FDE */
  bb_init(&b);
  size_t badFde = bb_begin_record(&b);
  bb_u32(&b, 0x1000U); /* points before buffer start */
  bb_u64(&b, 0x100U);
  bb_u64(&b, 0x20U);
  bb_end_record(&b, badFde);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_ERR_FORMAT);
  bb_free(&b);

  /* 6. Unmatched DW_CFA_restore_state */
  bb_init(&b);
  size_t cie = emit_x86_64_cie(&b);
  size_t f = 0U;
  emit_fde_header(&b, &f, cie, 0x5000U, 0x10U);
  bb_u8(&b, 0x0BU); /* restore_state with empty stack */
  bb_end_record(&b, f);
  bb_u32(&b, 0U);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
  CfiResolvedFrame rf;
  assert(CfiCsrIndex_Query(&idx, 0x5004U, UINT32_MAX, &rf) == CFI_STATUS_ERROR);
  CfiCsrIndex_Destroy(&idx);
  bb_free(&b);

  /* 7. Oversized remember_state stack DoS (> CFI_MAX_STATE_STACK) */
  bb_init(&b);
  cie = emit_x86_64_cie(&b);
  emit_fde_header(&b, &f, cie, 0x6000U, 0x10U);
  for (uint32_t i = 0U; i <= CFI_MAX_STATE_STACK; i++) {
    bb_u8(&b, 0x0AU);
  }
  bb_end_record(&b, f);
  bb_u32(&b, 0U);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
  assert(CfiCsrIndex_Query(&idx, 0x6004U, UINT32_MAX, &rf) == CFI_STATUS_ERROR);
  CfiCsrIndex_Destroy(&idx);
  bb_free(&b);

  /* 8. ULEB128 overflow (> 64 bits) */
  bb_init(&b);
  cie = bb_begin_record(&b);
  bb_u32(&b, 0U);
  bb_u8(&b, 1U);
  bb_bytes(&b, "zR", 3U);
  for (int i = 0; i < 12; i++) bb_u8(&b, 0x81U);
  bb_u8(&b, 0x01U);
  bb_end_record(&b, cie);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_ERR_TRUNCATED);
  bb_free(&b);

  printf("[PASS] Malformed / truncated / DoS CFI rejection tests\n");
}

/* ---------- Test 4: Adversarial review regression tests ---------- */
static void test_review_regressions(void) {
  CfiCsrIndex idx;
  CfiCsrOptions opts;
  CfiResolvedFrame rf;
  ByteBuf b;

  memset(&opts, 0, sizeof(opts));
  opts.arch = CFI_ARCH_X86_64;

  /* 1. [P1-1] Hook returns false on OK_FP_BASED unless attestNoDynamicStack=true */
  bb_init(&b);
  size_t cie = emit_x86_64_cie(&b);
  size_t f = 0U;
  emit_fde_header(&b, &f, cie, 0x2000U, 0x40U);
  bb_u8(&b, 0x41U);
  bb_u8(&b, 0x0EU); bb_uleb(&b, 16U);
  bb_u8(&b, 0x86U); bb_uleb(&b, 2U); /* rbp @ CFA-16 */
  bb_u8(&b, 0x43U);
  bb_u8(&b, 0x0DU); bb_uleb(&b, 6U); /* def_cfa_register rbp */
  bb_end_record(&b, f);
  bb_u32(&b, 0U);

  opts.allowFpFrameSizeFallback = true;
  opts.attestNoDynamicStack = false;
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
  assert(CfiCsrIndex_Query(&idx, 0x2010U, 56U, &rf) == CFI_STATUS_OK_FP_BASED);
  SafepointFrameInfo sfi;
  memset(&sfi, 0, sizeof(sfi));
  sfi.csrPresentMask = 0xDEADBEEFU;
  assert(CfiCsrExtractor_Hook(0x2000U, 0x2010U, 56U, &sfi, &idx) == false);
  assert(sfi.csrPresentMask == 0U);
  CfiCsrIndex_Destroy(&idx);

  opts.attestNoDynamicStack = true;
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
  memset(&sfi, 0, sizeof(sfi));
  assert(CfiCsrExtractor_Hook(0x2000U, 0x2010U, 56U, &sfi, &idx) == true);
  assert(sfi.csrPresentMask == (1U << 1));
  assert(sfi.csrSaveOffsets[1] == 48U);
  assert(sfi.callerSpDeltaBytes == 64U);
  assert(sfi.returnAddrOffset == 56);
  /* FP-based frame with UINT64_MAX rawStackSize must return false. */
  assert(CfiCsrExtractor_Hook(0x2000U, 0x2010U, UINT64_MAX, &sfi, &idx) == false);
  assert(sfi.csrPresentMask == 0U);
  CfiCsrIndex_Destroy(&idx);
  bb_free(&b);

  /* 2. [P1-2] DW_CFA_SET_LOC with DW_EH_PE_PCREL | DW_EH_PE_SDATA4 */
  memset(&opts, 0, sizeof(opts));
  opts.arch = CFI_ARCH_X86_64;
  opts.sectionVAddr = 0x100000U;
  bb_init(&b);
  size_t pcrelCie = bb_begin_record(&b);
  bb_u32(&b, 0U);
  bb_u8(&b, 1U);
  bb_bytes(&b, "zR", 3U);
  bb_uleb(&b, 1U);
  bb_sleb(&b, -8);
  bb_u8(&b, 16U);
  bb_uleb(&b, 1U);
  bb_u8(&b, 0x1BU); /* DW_EH_PE_pcrel | DW_EH_PE_sdata4 */
  bb_u8(&b, 0x0CU); bb_uleb(&b, 7U); bb_uleb(&b, 8U);
  bb_u8(&b, 0x90U); bb_uleb(&b, 1U);
  bb_end_record(&b, pcrelCie);

  size_t pf = bb_begin_record(&b);
  uint32_t ciePtr = (uint32_t)((pf + 4U) - pcrelCie);
  bb_u32(&b, ciePtr);
  /* pcBegin field at b.len -> vaddr = 0x100000 + b.len; target pcBegin = 0x200000 */
  int32_t relBegin = (int32_t)(0x200000LL - (int64_t)(opts.sectionVAddr + b.len));
  uint32_t relBeginBits = 0U;
  memcpy(&relBeginBits, &relBegin, 4U);
  bb_u32(&b, relBeginBits);
  bb_u32(&b, 0x100U); /* pcRange = 0x100 */
  bb_uleb(&b, 0U);    /* z aug data len */
  /* DW_CFA_SET_LOC to 0x200040 */
  bb_u8(&b, 0x01U);
  int32_t relLoc = (int32_t)(0x200040LL - (int64_t)(opts.sectionVAddr + b.len));
  uint32_t relLocBits = 0U;
  memcpy(&relLocBits, &relLoc, 4U);
  bb_u32(&b, relLocBits);
  bb_u8(&b, 0x0EU); bb_uleb(&b, 32U);
  bb_u8(&b, 0x83U); bb_uleb(&b, 2U); /* rbx @ CFA-16 -> SP+16 */
  bb_end_record(&b, pf);
  bb_u32(&b, 0U);

  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
  /* Before 0x200040: initial state (CFA=RSP+8, no rbx). */
  assert(CfiCsrIndex_Query(&idx, 0x200020U, UINT32_MAX, &rf) == CFI_STATUS_OK_SP_BASED);
  assert(rf.callerSpDeltaBytes == 8U && rf.csrPresentMask == 0U);
  /* At 0x200050: after set_loc (CFA=RSP+32, rbx @ SP+16). */
  assert(CfiCsrIndex_Query(&idx, 0x200050U, UINT32_MAX, &rf) == CFI_STATUS_OK_SP_BASED);
  assert(rf.callerSpDeltaBytes == 32U && rf.csrPresentMask == 1U && rf.csrSaveOffsets[0] == 16U);
  CfiCsrIndex_Destroy(&idx);
  bb_free(&b);

  /* 3. [P2-1] DW_EH_PE_INDIRECT rejection */
  memset(&opts, 0, sizeof(opts));
  opts.arch = CFI_ARCH_X86_64;
  bb_init(&b);
  cie = bb_begin_record(&b);
  bb_u32(&b, 0U);
  bb_u8(&b, 1U);
  bb_bytes(&b, "zR", 3U);
  bb_uleb(&b, 1U); bb_sleb(&b, -8); bb_u8(&b, 16U);
  bb_uleb(&b, 1U); bb_u8(&b, 0x83U); /* DW_EH_PE_indirect | DW_EH_PE_udata4 */
  bb_end_record(&b, cie);
  f = bb_begin_record(&b);
  bb_u32(&b, (uint32_t)((f + 4U) - cie));
  bb_u32(&b, 0x1000U); bb_u32(&b, 0x10U); bb_uleb(&b, 0U);
  bb_end_record(&b, f);
  bb_u32(&b, 0U);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_ERR_TRUNCATED);
  bb_free(&b);

  /* 4. [P2-2] Signed negative pcRange rejection */
  bb_init(&b);
  cie = bb_begin_record(&b);
  bb_u32(&b, 0U);
  bb_u8(&b, 1U);
  bb_bytes(&b, "zR", 3U);
  bb_uleb(&b, 1U); bb_sleb(&b, -8); bb_u8(&b, 16U);
  bb_uleb(&b, 1U); bb_u8(&b, 0x0BU); /* DW_EH_PE_sdata4 */
  bb_end_record(&b, cie);
  f = bb_begin_record(&b);
  bb_u32(&b, (uint32_t)((f + 4U) - cie));
  bb_u32(&b, 0x0U);        /* pcBegin = 0 */
  bb_u32(&b, 0xFFFFFFFFU); /* pcRange = -1 */
  bb_uleb(&b, 0U);
  bb_end_record(&b, f);
  bb_u32(&b, 0U);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_ERR_FORMAT);
  bb_free(&b);

  /* 5. [P2-3] raSpOff >= spToCfa and misaligned CSR offset rejection */
  bb_init(&b);
  cie = emit_x86_64_cie(&b);
  emit_fde_header(&b, &f, cie, 0x7000U, 0x20U);
  bb_u8(&b, 0x0EU); bb_uleb(&b, 24U);
  /* DW_CFA_offset_extended_sf rbx, -1 (* -8 = +8 -> spOff = 32 >= 24) */
  bb_u8(&b, 0x11U); bb_uleb(&b, 3U); bb_sleb(&b, -1);
  bb_end_record(&b, f);
  /* Second FDE with misaligned CSR offset: dataAlign = -4 */
  bb_u32(&b, 0U);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
  assert(CfiCsrIndex_Query(&idx, 0x7004U, UINT32_MAX, &rf) == CFI_STATUS_INVALID_OFFSET);
  CfiCsrIndex_Destroy(&idx);
  bb_free(&b);

  /* Misaligned CSR offset (4-byte aligned, not 8-byte aligned) */
  bb_init(&b);
  cie = bb_begin_record(&b);
  bb_u32(&b, 0U); bb_u8(&b, 1U); bb_bytes(&b, "zR", 3U);
  bb_uleb(&b, 1U); bb_sleb(&b, -4); bb_u8(&b, 16U);
  bb_uleb(&b, 1U); bb_u8(&b, 0x04U);
  bb_u8(&b, 0x0CU); bb_uleb(&b, 7U); bb_uleb(&b, 16U);
  bb_end_record(&b, cie);
  emit_fde_header(&b, &f, cie, 0x8000U, 0x20U);
  bb_u8(&b, 0x83U); bb_uleb(&b, 1U); /* rbx @ CFA-4 -> SP+12 (misaligned) */
  bb_end_record(&b, f);
  bb_u32(&b, 0U);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
  assert(CfiCsrIndex_Query(&idx, 0x8004U, UINT32_MAX, &rf) == CFI_STATUS_INVALID_OFFSET);
  CfiCsrIndex_Destroy(&idx);
  bb_free(&b);

  /* 6. [P2-4] cie.addressSize = 3 rejection in CIE v4 */
  bb_init(&b);
  cie = bb_begin_record(&b);
  bb_u32(&b, 0U); bb_u8(&b, 4U); bb_bytes(&b, "", 1U);
  bb_u8(&b, 3U); /* invalid address_size */
  bb_u8(&b, 0U); /* segment_selector_size */
  bb_uleb(&b, 1U); bb_sleb(&b, -8); bb_uleb(&b, 16U);
  bb_end_record(&b, cie);
  bb_u32(&b, 0U);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_ERR_UNSUPPORTED);
  bb_free(&b);

  /* 7. [P3-2] codeAlign == 0 rejection */
  bb_init(&b);
  cie = bb_begin_record(&b);
  bb_u32(&b, 0U); bb_u8(&b, 1U); bb_bytes(&b, "zR", 3U);
  bb_uleb(&b, 0U); /* invalid code_align = 0 */
  bb_sleb(&b, -8); bb_u8(&b, 16U);
  bb_uleb(&b, 1U); bb_u8(&b, 0x04U);
  bb_end_record(&b, cie);
  bb_u32(&b, 0U);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_ERR_FORMAT);
  bb_free(&b);

  /* 8. [P3-1] Negative cfaOffset on FP-based frame rejection */
  bb_init(&b);
  cie = emit_x86_64_cie(&b);
  emit_fde_header(&b, &f, cie, 0x9000U, 0x20U);
  bb_u8(&b, 0x12U); bb_uleb(&b, 6U); bb_sleb(&b, 2); /* def_cfa_sf rbp, -16 */
  bb_end_record(&b, f);
  bb_u32(&b, 0U);
  assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
  assert(CfiCsrIndex_Query(&idx, 0x9004U, 64U, &rf) == CFI_STATUS_INVALID_OFFSET);
  CfiCsrIndex_Destroy(&idx);
  bb_free(&b);

  printf("[PASS] Adversarial review regression tests\n");
}

/* ---------- Minimal ELF64 .eh_frame section reader (zero external deps) ---------- */
typedef struct Elf64Ehdr {
  uint8_t e_ident[16];
  uint16_t e_type;
  uint16_t e_machine;
  uint32_t e_version;
  uint64_t e_entry;
  uint64_t e_phoff;
  uint64_t e_shoff;
  uint32_t e_flags;
  uint16_t e_ehsize;
  uint16_t e_phentsize;
  uint16_t e_phnum;
  uint16_t e_shentsize;
  uint16_t e_shnum;
  uint16_t e_shstrndx;
} Elf64Ehdr;

typedef struct Elf64Shdr {
  uint32_t sh_name;
  uint32_t sh_type;
  uint64_t sh_flags;
  uint64_t sh_addr;
  uint64_t sh_offset;
  uint64_t sh_size;
  uint32_t sh_link;
  uint32_t sh_info;
  uint64_t sh_addralign;
  uint64_t sh_entsize;
} Elf64Shdr;

static int verify_elf_eh_frame(const char *path) {
  FILE *fp = fopen(path, "rb");
  if (fp == NULL) {
    fprintf(stderr, "Failed to open %s\n", path);
    return 1;
  }
  fseek(fp, 0, SEEK_END);
  long fsize = ftell(fp);
  fseek(fp, 0, SEEK_SET);
  if (fsize <= 0) {
    fclose(fp);
    return 1;
  }
  uint8_t *buf = (uint8_t *)malloc((size_t)fsize);
  if (buf == NULL || fread(buf, 1U, (size_t)fsize, fp) != (size_t)fsize) {
    free(buf);
    fclose(fp);
    return 1;
  }
  fclose(fp);

  if ((size_t)fsize < sizeof(Elf64Ehdr) ||
      memcmp(buf, "\x7f""ELF", 4U) != 0 ||
      buf[4] != 2U /* ELFCLASS64 */) {
    free(buf);
    return 1;
  }

  Elf64Ehdr eh;
  memcpy(&eh, buf, sizeof(eh));
  if (eh.e_shoff + (uint64_t)eh.e_shnum * sizeof(Elf64Shdr) > (uint64_t)fsize) {
    free(buf);
    return 1;
  }

  Elf64Shdr shstr;
  memcpy(&shstr, buf + eh.e_shoff + (uint64_t)eh.e_shstrndx * sizeof(Elf64Shdr),
         sizeof(shstr));
  if (shstr.sh_offset + shstr.sh_size > (uint64_t)fsize) {
    free(buf);
    return 1;
  }

  uint64_t ehOff = 0U, ehSize = 0U, ehAddr = 0U;
  bool found = false;
  for (uint16_t i = 0U; i < eh.e_shnum; i++) {
    Elf64Shdr sh;
    memcpy(&sh, buf + eh.e_shoff + (uint64_t)i * sizeof(Elf64Shdr), sizeof(sh));
    if (sh.sh_name < shstr.sh_size) {
      const char *name = (const char *)(buf + shstr.sh_offset + sh.sh_name);
      if (strcmp(name, ".eh_frame") == 0) {
        ehOff = sh.sh_offset;
        ehSize = sh.sh_size;
        ehAddr = sh.sh_addr;
        found = true;
        break;
      }
    }
  }
  if (!found || ehOff + ehSize > (uint64_t)fsize) {
    fprintf(stderr, "No .eh_frame found in %s\n", path);
    free(buf);
    return 1;
  }

  CfiCsrOptions opts;
  memset(&opts, 0, sizeof(opts));
  opts.arch = (eh.e_machine == 183U) ? CFI_ARCH_AARCH64 : CFI_ARCH_X86_64;
  opts.sectionVAddr = ehAddr;
  opts.allowFpFrameSizeFallback = false;

  CfiCsrIndex idx;
  int rc = CfiCsrIndex_Parse(&idx, buf + ehOff, (size_t)ehSize, &opts);
  if (rc != CFI_OK) {
    fprintf(stderr, "CfiCsrIndex_Parse(%s) failed with rc=%d\n", path, rc);
    free(buf);
    return 1;
  }

  uint32_t okSp = 0U, fpUnres = 0U, fpWithCsrs = 0U, dynCfa = 0U, invOff = 0U, errs = 0U;
  uint32_t withCsrs = 0U;
  uint32_t samplesPrinted = 0U;
  bool isReloc = (eh.e_type == 1U /* ET_REL */);
  for (uint32_t i = 0U; i < idx.fdeCount; i++) {
    const CfiFde *fde = &idx.fdes[i];
    uint64_t midPc = fde->pcBegin + (fde->pcEnd - fde->pcBegin) / 2U;
    CfiResolvedFrame rf;
    CfiFrameStatus st = isReloc
        ? CfiCsrIndex_QueryFde(&idx, i, midPc, UINT32_MAX, &rf)
        : CfiCsrIndex_Query(&idx, midPc, UINT32_MAX, &rf);
    switch (st) {
      case CFI_STATUS_OK_SP_BASED:
        okSp += 1U;
        if (rf.csrPresentMask != 0U) withCsrs += 1U;
        if (samplesPrinted < 5U && rf.csrPresentMask != 0U &&
            rf.callerSpDeltaBytes >= 16U) {
          printf("  sample SP-based pc=0x%llx..0x%llx (mid=0x%llx): "
                 "cfaSpDelta=%u raOff=%d csrMask=0x%x "
                 "[rbx=%u rbp=%u r12=%u r13=%u r14=%u r15=%u]\n",
                 (unsigned long long)fde->pcBegin,
                 (unsigned long long)fde->pcEnd,
                 (unsigned long long)midPc,
                 rf.callerSpDeltaBytes,
                 rf.hasReturnAddrOffset ? rf.returnAddrOffset : -1,
                 rf.csrPresentMask,
                 rf.csrSaveOffsets[0], rf.csrSaveOffsets[1],
                 rf.csrSaveOffsets[2], rf.csrSaveOffsets[3],
                 rf.csrSaveOffsets[4], rf.csrSaveOffsets[5]);
          samplesPrinted += 1U;
        }
        break;
      case CFI_STATUS_FP_BASED_UNRESOLVED:
        fpUnres += 1U;
        if (rf.csrCfaPresentMask != 0U) fpWithCsrs += 1U;
        break;
      case CFI_STATUS_DYNAMIC_CFA:         dynCfa += 1U; break;
      case CFI_STATUS_INVALID_OFFSET:      invOff += 1U; break;
      default:                             errs += 1U; break;
    }
  }

  printf("[ELF] %s (.eh_frame=%llu bytes, vaddr=0x%llx)\n",
         path, (unsigned long long)ehSize, (unsigned long long)ehAddr);
  printf("  CIEs=%u  FDEs=%u (skipped=%u)\n",
         idx.stats.totalCies, idx.fdeCount, idx.stats.skippedFdes);
  printf("  mid-PC resolution (%s): OK_SP_BASED=%u (withCSRs=%u, %.2f%%) "
         "FP_BASED_UNRESOLVED=%u (cfaCsrsDecoded=%u, %.2f%%) "
         "DYNAMIC_CFA=%u (%.2f%%) INVALID_OFFSET=%u ERROR=%u\n",
         isReloc ? "ET_REL direct-FDE" : "PC binary-search",
         okSp, withCsrs,
         idx.fdeCount ? (100.0 * (double)okSp / (double)idx.fdeCount) : 0.0,
         fpUnres, fpWithCsrs,
         idx.fdeCount ? (100.0 * (double)fpUnres / (double)idx.fdeCount) : 0.0,
         dynCfa,
         idx.fdeCount ? (100.0 * (double)dynCfa / (double)idx.fdeCount) : 0.0,
         invOff, errs);

  CfiCsrIndex_Destroy(&idx);
  free(buf);
  return (errs == 0U) ? 0 : 1;
}

static void test_p0_p2_review_fixes(void) {
  /* 1. [P0-4a / P0-4b] AArch64 stp x29, x30, [sp, #-96]!:
   *    - writeback callerSpDeltaBytes=96, returnAddrOffset=8, x19 @ SP+88
   *    - RA == fde->pcEnd (RA - 1 lookup) succeeds
   *    - fde->pcBegin > funcAddr guard rejects adjacent FDE
   *    - UINT64_MAX dynamic frame sentinel still succeeds on SP-based CFI */
  {
    ByteBuf b;
    bb_init(&b);
    size_t cie = bb_begin_record(&b);
    bb_u32(&b, 0U);
    bb_u8(&b, 1U);
    bb_bytes(&b, "zR", 3U);
    bb_uleb(&b, 4U);    /* code_align = 4 */
    bb_sleb(&b, -8);    /* data_align = -8 */
    bb_u8(&b, 30U);     /* ra_reg = x30 (30) */
    bb_uleb(&b, 1U);    /* aug len */
    bb_u8(&b, 0x04U);   /* DW_EH_PE_udata8 */
    bb_u8(&b, 0x0CU); bb_uleb(&b, 31U); bb_uleb(&b, 0U); /* CFA = SP + 0 */
    bb_end_record(&b, cie);

    size_t f = 0U;
    emit_fde_header(&b, &f, cie, 0x4000U, 0x40U);
    bb_u8(&b, 0x41U); /* advance_loc 1 * 4 = 4 -> 0x4004 */
    bb_u8(&b, 0x0EU); bb_uleb(&b, 96U); /* CFA = SP + 96 */
    bb_u8(&b, 0x9DU); bb_uleb(&b, 12U); /* x29 @ CFA-96 -> SP+0 */
    bb_u8(&b, 0x9EU); bb_uleb(&b, 11U); /* x30 @ CFA-88 -> SP+8 */
    bb_u8(&b, 0x93U); bb_uleb(&b, 1U);  /* x19 @ CFA-8  -> SP+88 */
    bb_end_record(&b, f);
    bb_u32(&b, 0U);

    CfiCsrOptions opts;
    memset(&opts, 0, sizeof(opts));
    opts.arch = CFI_ARCH_AARCH64;
    CfiCsrIndex idx;
    assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);

    SafepointFrameInfo sfi;
    memset(&sfi, 0, sizeof(sfi));
    sfi.callerSpDeltaBytes = 96U;
    sfi.returnAddrOffset = 88; /* intentionally wrong heuristic */
    /* Query at RA == fde->pcEnd (0x4040) -> queries 0x403F */
    assert(CfiCsrExtractor_Hook(0x4000U, 0x4040U, UINT64_MAX, &sfi, &idx) == true);
    assert(sfi.callerSpDeltaBytes == 96U);
    assert(sfi.returnAddrOffset == 8);
    assert((sfi.csrPresentMask & 1U) != 0U);
    assert(sfi.csrSaveOffsets[0] == 88U); /* x19 */

    /* Adjacent FDE guard: funcAddr < fde->pcBegin must be rejected. */
    memset(&sfi, 0, sizeof(sfi));
    assert(CfiCsrExtractor_Hook(0x3F00U, 0x4020U, 96U, &sfi, &idx) == false);
    assert(sfi.csrPresentMask == 0U);

    CfiCsrIndex_Destroy(&idx);
    bb_free(&b);
  }

  /* 2. [P1-2] CfiCsrExtractor_FpDeltaHook returns exact (spToCfa - cfaOffset)
   *    only when allowFpFrameSizeFallback && attestNoDynamicStack are enabled. */
  {
    ByteBuf b;
    bb_init(&b);
    size_t cie = emit_x86_64_cie(&b);
    size_t f = 0U;
    emit_fde_header(&b, &f, cie, 0x2000U, 0x40U);
    bb_u8(&b, 0x41U);
    bb_u8(&b, 0x0EU); bb_uleb(&b, 16U);
    bb_u8(&b, 0x86U); bb_uleb(&b, 2U);
    bb_u8(&b, 0x43U);
    bb_u8(&b, 0x0DU); bb_uleb(&b, 6U); /* CFA = RBP + 16 */
    bb_end_record(&b, f);
    bb_u32(&b, 0U);

    CfiCsrOptions opts;
    memset(&opts, 0, sizeof(opts));
    opts.arch = CFI_ARCH_X86_64;
    opts.allowFpFrameSizeFallback = true;
    opts.attestNoDynamicStack = true;
    CfiCsrIndex idx;
    assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
    int64_t fpToSp = -1;
    /* knownFrameSize=56 => spToCfa=64, cfaOffset=16 => fpToSp=48 */
    assert(CfiCsrExtractor_FpDeltaHook(0x2000U, 0x2010U, 56U, &fpToSp, &idx) == true);
    assert(fpToSp == 48);
    assert(CfiCsrExtractor_FpDeltaHook(0x2000U, 0x2010U, UINT64_MAX, &fpToSp, &idx) == false);
    CfiCsrIndex_Destroy(&idx);
    bb_free(&b);
  }

  /* 3. [P2-2] Unknown CIE augmentation character returns CFI_ERR_UNSUPPORTED. */
  {
    ByteBuf b;
    bb_init(&b);
    size_t cie = bb_begin_record(&b);
    bb_u32(&b, 0U);
    bb_u8(&b, 1U);
    bb_bytes(&b, "zQR", 4U); /* 'Q' is unknown */
    bb_uleb(&b, 1U);
    bb_sleb(&b, -8);
    bb_u8(&b, 16U);
    bb_uleb(&b, 1U);
    bb_u8(&b, 0x04U);
    bb_end_record(&b, cie);
    bb_u32(&b, 0U);

    CfiCsrOptions opts;
    memset(&opts, 0, sizeof(opts));
    opts.arch = CFI_ARCH_X86_64;
    CfiCsrIndex idx;
    assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_ERR_UNSUPPORTED);
    bb_free(&b);
  }

  /* 4. Valid 'B' and 'G' augmentation flags are accepted; non-'z' rejected. */
  {
    ByteBuf b;
    bb_init(&b);
    size_t cie = bb_begin_record(&b);
    bb_u32(&b, 0U);
    bb_u8(&b, 1U);
    bb_bytes(&b, "zBGR", 5U);
    bb_uleb(&b, 1U);
    bb_sleb(&b, -8);
    bb_u8(&b, 16U);
    bb_uleb(&b, 1U);
    bb_u8(&b, 0x04U);
    bb_end_record(&b, cie);
    bb_u32(&b, 0U);

    CfiCsrOptions opts;
    memset(&opts, 0, sizeof(opts));
    opts.arch = CFI_ARCH_X86_64;
    CfiCsrIndex idx;
    assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_OK);
    CfiCsrIndex_Destroy(&idx);
    bb_free(&b);

    bb_init(&b);
    cie = bb_begin_record(&b);
    bb_u32(&b, 0U);
    bb_u8(&b, 1U);
    bb_bytes(&b, "eh", 3U); /* non-empty, does not start with 'z' */
    bb_uleb(&b, 1U);
    bb_sleb(&b, -8);
    bb_u8(&b, 16U);
    bb_end_record(&b, cie);
    bb_u32(&b, 0U);
    assert(CfiCsrIndex_Parse(&idx, b.data, b.len, &opts) == CFI_ERR_UNSUPPORTED);
    bb_free(&b);
  }

  printf("[PASS] test_p0_p2_review_fixes\n");
}


typedef struct {
  uintptr_t sp[8];
  uint32_t bytes[8];
  uint32_t count;
} CfiFallbackLog;

static int cfi_log_fallback(uintptr_t curSp, uint32_t remainingBytes,
                            uintptr_t curIP, void *ctx) {
  (void)curIP;
  CfiFallbackLog *log = (CfiFallbackLog *)ctx;
  if (log->count < 8U) {
    log->sp[log->count] = curSp;
    log->bytes[log->count] = remainingBytes;
  }
  log->count++;
  return REFMAP_OK;
}

typedef struct {
  uintptr_t fromRef;
  uintptr_t toRef;
  uint32_t relocated;
} CfiRelocCtx;

static void cfi_reloc_visitor(void *slotPtr, int32_t loc, bool isNarrow,
                              bool isReg, void *ctx) {
  (void)loc;
  (void)isReg;
  assert(!isNarrow);
  CfiRelocCtx *rc = (CfiRelocCtx *)ctx;
  if (SFS_LoadPtrSlot(slotPtr) == rc->fromRef) {
    SFS_StorePtrSlot(slotPtr, rc->toRef);
    rc->relocated++;
  }
}

static void cfi_scan_visitor(void *slotPtr, int32_t loc, bool isNarrow,
                             bool isReg, void *ctx) {
  (void)loc;
  (void)isReg;
  assert(!isNarrow);
  CfiRelocCtx *rc = (CfiRelocCtx *)ctx;
  if (SFS_LoadPtrSlot(slotPtr) == rc->fromRef) {
    rc->relocated++;
  }
}

static void sm_u8(ByteBuf *b, uint8_t v) { bb_u8(b, v); }
static void sm_u16(ByteBuf *b, uint16_t v) { bb_u16(b, v); }
static void sm_u32(ByteBuf *b, uint32_t v) { bb_u32(b, v); }
static void sm_u64(ByteBuf *b, uint64_t v) { bb_u64(b, v); }
static void sm_loc(ByteBuf *b, uint8_t type, uint16_t size, uint16_t reg,
                   int32_t off) {
  sm_u8(b, type);
  sm_u8(b, 0U);
  sm_u16(b, size);
  sm_u16(b, reg);
  sm_u16(b, 0U);
  sm_u32(b, (uint32_t)off);
}

static void test_transition_hook_e2e(void) {
  /* Build synthetic x86_64 .eh_frame for:
   * - switchTo:        [0x10000, 0x10040) CFA=SP+64, RA@CFA-8 (SP+56), RBX@CFA-48 (SP+16)
   * - oneshot_suspend: [0x11000, 0x11030) CFA=SP+48, RA@CFA-8 (SP+40)
   * - dynamic_cfa:     [0x12000, 0x12020) DW_CFA_def_cfa_expression
   * - fp_based:        [0x13000, 0x13020) CFA=RBP+16
   */
  ByteBuf eh;
  bb_init(&eh);
  size_t cie = emit_x86_64_cie(&eh);

  size_t f = 0U;
  emit_fde_header(&eh, &f, cie, 0x10000U, 0x40U);
  bb_u8(&eh, 0x41U);
  bb_u8(&eh, 0x0EU); bb_uleb(&eh, 64U); /* CFA = RSP + 64 */
  bb_u8(&eh, 0x83U); bb_uleb(&eh, 6U);  /* RBX (reg 3, CSR 0) = CFA - 48 => SP + 16 */
  bb_end_record(&eh, f);

  emit_fde_header(&eh, &f, cie, 0x11000U, 0x30U);
  bb_u8(&eh, 0x41U);
  bb_u8(&eh, 0x0EU); bb_uleb(&eh, 48U); /* CFA = RSP + 48 */
  bb_end_record(&eh, f);

  emit_fde_header(&eh, &f, cie, 0x12000U, 0x20U);
  bb_u8(&eh, 0x0FU); bb_uleb(&eh, 1U); bb_u8(&eh, 0x30U); /* def_cfa_expression */
  bb_end_record(&eh, f);

  emit_fde_header(&eh, &f, cie, 0x13000U, 0x20U);
  bb_u8(&eh, 0x41U);
  bb_u8(&eh, 0x0DU); bb_uleb(&eh, 6U); /* def_cfa_register RBP */
  bb_end_record(&eh, f);

  emit_fde_header(&eh, &f, cie, 0x0U, 0x20U);
  bb_u8(&eh, 0x41U);
  bb_u8(&eh, 0x0EU); bb_uleb(&eh, 32U); /* CFA = RSP + 32 */
  bb_end_record(&eh, f);

  bb_u32(&eh, 0U);

  CfiCsrOptions cfiOpts;
  memset(&cfiOpts, 0, sizeof(cfiOpts));
  cfiOpts.arch = CFI_ARCH_X86_64;
  CfiCsrIndex cfiIdx;
  assert(CfiCsrIndex_Parse(&cfiIdx, eh.data, eh.len, &cfiOpts) == CFI_OK);

  /* Direct CfiCsrExtractor_TransitionHook checks */
  SafepointFrameInfo sfi;
  memset(&sfi, 0, sizeof(sfi));
  /* RA - 1: passing pcEnd (0x10040) hits FDE [0x10000, 0x10040) */
  assert(CfiCsrExtractor_TransitionHook(0x10040U, &sfi, &cfiIdx) == true);
  assert(sfi.callerSpDeltaBytes == 64U);
  assert(sfi.returnAddrOffset == 56);
  assert(sfi.csrPresentMask == 1U);
  assert(sfi.csrSaveOffsets[0] == 16U);

  assert(CfiCsrExtractor_TransitionHook(0x11020U, &sfi, &cfiIdx) == true);
  assert(sfi.callerSpDeltaBytes == 48U);
  assert(sfi.returnAddrOffset == 40);
  assert(sfi.csrPresentMask == 0U);

  /* strippedPC == 0, dynamic CFA, unresolved FP-based, and missing PC return false */
  assert(CfiCsrExtractor_TransitionHook(0U, &sfi, &cfiIdx) == false);
  assert(CfiCsrExtractor_TransitionHook(0x12010U, &sfi, &cfiIdx) == false);
  assert(CfiCsrExtractor_TransitionHook(0x13010U, &sfi, &cfiIdx) == false);
  assert(CfiCsrExtractor_TransitionHook(0x99999U, &sfi, &cfiIdx) == false);

  /* Build synthetic .llvm_stackmaps v3 for Managed1 (0x20010) and Managed2 (0x21010) */
  ByteBuf sm;
  bb_init(&sm);
  sm_u8(&sm, 3U); sm_u8(&sm, 0U); sm_u16(&sm, 0U);
  sm_u32(&sm, 2U); sm_u32(&sm, 0U); sm_u32(&sm, 2U);
  /* Func 0: Managed1 at 0x20000, stackSize 56 (delta 64, RA at +56) */
  sm_u64(&sm, 0x20000U); sm_u64(&sm, 56U); sm_u64(&sm, 1U);
  /* Func 1: Managed2 at 0x21000, stackSize 56 (delta 64, RA at +56) */
  sm_u64(&sm, 0x21000U); sm_u64(&sm, 56U); sm_u64(&sm, 1U);
  /* Record 0: Managed1 @ 0x20010, live ref in RBX (DWARF 3, CSR 0) + SP+8 */
  sm_u64(&sm, 1U); sm_u32(&sm, 0x10U); sm_u16(&sm, 0U); sm_u16(&sm, 7U);
  sm_loc(&sm, SM_LOC_CONSTANT, 8U, 0U, 0);
  sm_loc(&sm, SM_LOC_CONSTANT, 8U, 0U, 0);
  sm_loc(&sm, SM_LOC_CONSTANT, 8U, 0U, 0);
  sm_loc(&sm, SM_LOC_REGISTER, 8U, 3U, 0);
  sm_loc(&sm, SM_LOC_REGISTER, 8U, 3U, 0);
  sm_loc(&sm, SM_LOC_INDIRECT, 8U, 7U, 8);
  sm_loc(&sm, SM_LOC_INDIRECT, 8U, 7U, 8);
  while ((sm.len & 7U) != 0U) { bb_u8(&sm, 0U); }
  sm_u16(&sm, 0U); sm_u16(&sm, 0U);
  while ((sm.len & 7U) != 0U) { bb_u8(&sm, 0U); }
  /* Record 1: Managed2 @ 0x21010, live ref in SP+16 */
  sm_u64(&sm, 2U); sm_u32(&sm, 0x10U); sm_u16(&sm, 0U); sm_u16(&sm, 5U);
  sm_loc(&sm, SM_LOC_CONSTANT, 8U, 0U, 0);
  sm_loc(&sm, SM_LOC_CONSTANT, 8U, 0U, 0);
  sm_loc(&sm, SM_LOC_CONSTANT, 8U, 0U, 0);
  sm_loc(&sm, SM_LOC_INDIRECT, 8U, 7U, 16);
  sm_loc(&sm, SM_LOC_INDIRECT, 8U, 7U, 16);
  while ((sm.len & 7U) != 0U) { bb_u8(&sm, 0U); }
  sm_u16(&sm, 0U); sm_u16(&sm, 0U);
  while ((sm.len & 7U) != 0U) { bb_u8(&sm, 0U); }

  StackMapOptions smOpts;
  memset(&smOpts, 0, sizeof(smOpts));
  smOpts.allowNonPointerLocations = true;
  smOpts.transitionHook = CfiCsrExtractor_TransitionHook;
  smOpts.transitionHookCtx = &cfiIdx;
  StackMapIndex smIdx;
  assert(StackMap_Parse(&smIdx, sm.data, sm.len, &smOpts) == SM_OK);

  const uintptr_t oldObj = (uintptr_t)0x30000000ULL;
  const uintptr_t newObj = (uintptr_t)0x40000000ULL;
  uint8_t payload[240];
  memset(payload, 0, sizeof(payload));
  SFS_StorePtrSlot(payload + 16, oldObj);       /* switchTo saved RBX slot */
  SFS_StorePtrSlot(payload + 56, 0x11020U);     /* -> oneshot_suspend */
  SFS_StorePtrSlot(payload + 104, 0x20010U);    /* -> Managed1 */
  SFS_StorePtrSlot(payload + 120, oldObj);      /* Managed1 SP+8 */
  SFS_StorePtrSlot(payload + 168, 0x21010U);    /* -> Managed2 */
  SFS_StorePtrSlot(payload + 192, oldObj);      /* Managed2 SP+16 */

  StackFrameSlice slice;
  StackFrameSlice_Init(&slice, (uintptr_t)payload, (uint32_t)sizeof(payload),
                       0U, NULL);
  StackFrameSlice_Publish(&slice, 0x10020U, false, NULL, NULL);

  CfiFallbackLog flog;
  memset(&flog, 0, sizeof(flog));
  CfiRelocCtx rctx = {oldObj, newObj, 0U};
  uint32_t walked = 0U;
  assert(StackFrameSlice_ScanChainSTW(
             &slice, smIdx.pool, smIdx.poolSize, StackMap_Lookup, &smIdx,
             cfi_log_fallback, &flog, cfi_scan_visitor, NULL, &rctx,
             &walked) == REFMAP_OK);
  assert(walked == 4U);
  assert(flog.count == 2U);
  assert(flog.sp[0] == (uintptr_t)payload && flog.bytes[0] == 64U);
  assert(flog.sp[1] == (uintptr_t)(payload + 64) && flog.bytes[1] == 48U);
  assert(rctx.relocated == 3U);
  assert(SFS_LoadPtrSlot(payload + 16) == oldObj);
  assert(SFS_LoadPtrSlot(payload + 120) == oldObj);
  assert(SFS_LoadPtrSlot(payload + 192) == oldObj);

  memset(&flog, 0, sizeof(flog));
  rctx.relocated = 0U;
  walked = 0U;
  assert(StackFrameSlice_RelocateChainSTW(
             &slice, smIdx.pool, smIdx.poolSize, StackMap_Lookup, &smIdx,
             cfi_log_fallback, &flog, cfi_reloc_visitor, NULL, &rctx,
             &walked) == SFS_ERR_PINNED);
  assert(StackFrameSlice_IsPinned(&slice) == true);
  assert(rctx.relocated == 0U);
  assert(SFS_LoadPtrSlot(payload + 16) == oldObj);
  assert(SFS_LoadPtrSlot(payload + 120) == oldObj);
  assert(SFS_LoadPtrSlot(payload + 192) == oldObj);

  StackMap_Destroy(&smIdx);
  CfiCsrIndex_Destroy(&cfiIdx);
  bb_free(&sm);
  bb_free(&eh);
  printf("[PASS] test_transition_hook_e2e\n");
}

int main(int argc, char **argv) {
  test_x86_64_synthetic();
  test_aarch64_synthetic();
  test_malformed_and_dos();
  test_review_regressions();
  test_p0_p2_review_fixes();
  test_transition_hook_e2e();

  for (int i = 1; i < argc; i++) {
    if (strcmp(argv[i], "--elf") == 0 && i + 1 < argc) {
      if (verify_elf_eh_frame(argv[i + 1]) != 0) {
        return 1;
      }
      i += 1;
    }
  }
  return 0;
}
