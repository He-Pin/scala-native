/*
 * CfiCsrExtractor.c - Clean-room .eh_frame / DWARF CFI callee-saved register
 * (CSR) save-offset extractor for StackMapCsrSaveHook.
 *
 * SPDX-License-Identifier: Apache-2.0
 */


#if defined(SCALANATIVE_HELIX_STACKFRAME) || defined(SCALANATIVE_PRECISE_STACK)

#include "CfiCsrExtractor.h"

#include <limits.h>
#include <stdlib.h>
#include <string.h>

/* ---------- DWARF pointer encoding constants (DW_EH_PE_*) ---------- */
#define DW_EH_PE_OMIT      ((uint8_t)0xFFU)
#define DW_EH_PE_ABSPTR    ((uint8_t)0x00U)
#define DW_EH_PE_ULEB128   ((uint8_t)0x01U)
#define DW_EH_PE_UDATA2    ((uint8_t)0x02U)
#define DW_EH_PE_UDATA4    ((uint8_t)0x03U)
#define DW_EH_PE_UDATA8    ((uint8_t)0x04U)
#define DW_EH_PE_SLEB128   ((uint8_t)0x09U)
#define DW_EH_PE_SDATA2    ((uint8_t)0x0AU)
#define DW_EH_PE_SDATA4    ((uint8_t)0x0BU)
#define DW_EH_PE_SDATA8    ((uint8_t)0x0CU)

#define DW_EH_PE_FMT_MASK  ((uint8_t)0x0FU)
#define DW_EH_PE_APP_MASK  ((uint8_t)0x70U)
#define DW_EH_PE_INDIRECT  ((uint8_t)0x80U)

#define DW_EH_PE_PCREL     ((uint8_t)0x10U)
#define DW_EH_PE_TEXTREL   ((uint8_t)0x20U)
#define DW_EH_PE_DATAREL   ((uint8_t)0x30U)
#define DW_EH_PE_FUNCREL   ((uint8_t)0x40U)
#define DW_EH_PE_ALIGNED   ((uint8_t)0x50U)

/* ---------- DWARF CFI opcode constants (DW_CFA_*) ---------- */
#define DW_CFA_NOP                        ((uint8_t)0x00U)
#define DW_CFA_SET_LOC                    ((uint8_t)0x01U)
#define DW_CFA_ADVANCE_LOC1               ((uint8_t)0x02U)
#define DW_CFA_ADVANCE_LOC2               ((uint8_t)0x03U)
#define DW_CFA_ADVANCE_LOC4               ((uint8_t)0x04U)
#define DW_CFA_OFFSET_EXTENDED            ((uint8_t)0x05U)
#define DW_CFA_RESTORE_EXTENDED           ((uint8_t)0x06U)
#define DW_CFA_UNDEFINED                  ((uint8_t)0x07U)
#define DW_CFA_SAME_VALUE                 ((uint8_t)0x08U)
#define DW_CFA_REGISTER                   ((uint8_t)0x09U)
#define DW_CFA_REMEMBER_STATE             ((uint8_t)0x0AU)
#define DW_CFA_RESTORE_STATE              ((uint8_t)0x0BU)
#define DW_CFA_DEF_CFA                    ((uint8_t)0x0CU)
#define DW_CFA_DEF_CFA_REGISTER           ((uint8_t)0x0DU)
#define DW_CFA_DEF_CFA_OFFSET             ((uint8_t)0x0EU)
#define DW_CFA_DEF_CFA_EXPRESSION         ((uint8_t)0x0FU)
#define DW_CFA_EXPRESSION                 ((uint8_t)0x10U)
#define DW_CFA_OFFSET_EXTENDED_SF         ((uint8_t)0x11U)
#define DW_CFA_DEF_CFA_SF                 ((uint8_t)0x12U)
#define DW_CFA_DEF_CFA_OFFSET_SF          ((uint8_t)0x13U)
#define DW_CFA_VAL_OFFSET                 ((uint8_t)0x14U)
#define DW_CFA_VAL_OFFSET_SF              ((uint8_t)0x15U)
#define DW_CFA_VAL_EXPRESSION             ((uint8_t)0x16U)
#define DW_CFA_AARCH64_NEGATE_RA_STATE    ((uint8_t)0x2DU)
#define DW_CFA_GNU_ARGS_SIZE              ((uint8_t)0x2EU)
#define DW_CFA_GNU_NEG_OFFSET_EXTENDED    ((uint8_t)0x2FU)

#define DW_CFA_PRIMARY_MASK               ((uint8_t)0xC0U)
#define DW_CFA_OPERAND_MASK               ((uint8_t)0x3FU)
#define DW_CFA_ADVANCE_LOC                ((uint8_t)0x40U)
#define DW_CFA_OFFSET                     ((uint8_t)0x80U)
#define DW_CFA_RESTORE                    ((uint8_t)0xC0U)

/* ---------- Architecture register constants ---------- */
#define X86_64_DWARF_SP   ((uint16_t)7U)
#define X86_64_DWARF_FP   ((uint16_t)6U)
#define X86_64_DWARF_RA   ((uint16_t)16U)

#define AARCH64_DWARF_SP  ((uint16_t)31U)
#define AARCH64_DWARF_FP  ((uint16_t)29U)
#define AARCH64_DWARF_RA  ((uint16_t)30U)

/* ---------- Unaligned safe readers ---------- */
static bool read_u8(const uint8_t *buf, size_t size, size_t *pos, uint8_t *out) {
  if (*pos >= size) {
    return false;
  }
  *out = buf[*pos];
  *pos += 1U;
  return true;
}

static bool read_u16(const uint8_t *buf, size_t size, size_t *pos, uint16_t *out) {
  if (size - *pos < 2U) {
    return false;
  }
  memcpy(out, buf + *pos, 2U);
  *pos += 2U;
  return true;
}

static bool read_i16(const uint8_t *buf, size_t size, size_t *pos, int16_t *out) {
  if (size - *pos < 2U) {
    return false;
  }
  memcpy(out, buf + *pos, 2U);
  *pos += 2U;
  return true;
}

static bool read_u32(const uint8_t *buf, size_t size, size_t *pos, uint32_t *out) {
  if (size - *pos < 4U) {
    return false;
  }
  memcpy(out, buf + *pos, 4U);
  *pos += 4U;
  return true;
}

static bool read_i32(const uint8_t *buf, size_t size, size_t *pos, int32_t *out) {
  if (size - *pos < 4U) {
    return false;
  }
  memcpy(out, buf + *pos, 4U);
  *pos += 4U;
  return true;
}

static bool read_u64(const uint8_t *buf, size_t size, size_t *pos, uint64_t *out) {
  if (size - *pos < 8U) {
    return false;
  }
  memcpy(out, buf + *pos, 8U);
  *pos += 8U;
  return true;
}

static bool read_i64(const uint8_t *buf, size_t size, size_t *pos, int64_t *out) {
  if (size - *pos < 8U) {
    return false;
  }
  memcpy(out, buf + *pos, 8U);
  *pos += 8U;
  return true;
}

static bool read_uleb128(const uint8_t *buf, size_t size, size_t *pos, uint64_t *out) {
  uint64_t result = 0U;
  unsigned shift = 0U;
  while (*pos < size) {
    uint8_t byte = buf[*pos];
    *pos += 1U;
    uint64_t payload = (uint64_t)(byte & 0x7FU);
    if (shift >= 64U) {
      return false;
    }
    if (shift == 63U && payload > 1U) {
      return false;
    }
    result |= (payload << shift);
    if ((byte & 0x80U) == 0U) {
      *out = result;
      return true;
    }
    shift += 7U;
  }
  return false;
}

static bool read_sleb128(const uint8_t *buf, size_t size, size_t *pos, int64_t *out) {
  uint64_t result = 0U;
  unsigned shift = 0U;
  uint8_t byte = 0U;
  while (*pos < size) {
    byte = buf[*pos];
    *pos += 1U;
    uint64_t payload = (uint64_t)(byte & 0x7FU);
    if (shift >= 64U) {
      return false;
    }
    if (shift == 63U && byte != 0x00U && byte != 0x7FU) {
      return false;
    }
    result |= (payload << shift);
    shift += 7U;
    if ((byte & 0x80U) == 0U) {
      if (shift < 64U && (byte & 0x40U) != 0U) {
        result |= (~(uint64_t)0U) << shift;
      }
      int64_t sres = 0;
      memcpy(&sres, &result, sizeof(sres));
      *out = sres;
      return true;
    }
  }
  return false;
}

static bool checked_add_i64(int64_t a, int64_t b, int64_t *out) {
  if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
    return false;
  }
  *out = a + b;
  return true;
}

static bool checked_mul_i64(int64_t a, int64_t b, int64_t *out) {
  if (a == 0 || b == 0) {
    *out = 0;
    return true;
  }
  if (a == -1 && b == INT64_MIN) {
    return false;
  }
  if (b == -1 && a == INT64_MIN) {
    return false;
  }
  if (a > 0) {
    if (b > 0) {
      if (a > INT64_MAX / b) return false;
    } else {
      if (b < INT64_MIN / a) return false;
    }
  } else {
    if (b > 0) {
      if (a < INT64_MIN / b) return false;
    } else {
      if (a < INT64_MAX / b) return false;
    }
  }
  *out = a * b;
  return true;
}

static bool checked_mul_u64_to_i64(uint64_t uval, int64_t sval, int64_t *out) {
  if (uval > (uint64_t)INT64_MAX) {
    return false;
  }
  return checked_mul_i64((int64_t)uval, sval, out);
}

static bool checked_add_u64(uint64_t a, uint64_t b, uint64_t *out) {
  if (b > UINT64_MAX - a) {
    return false;
  }
  *out = a + b;
  return true;
}

/* ---------- Architecture helpers ---------- */
static CfiArch resolve_arch(CfiArch arch) {
  if (arch != CFI_ARCH_HOST) {
    return arch;
  }
#if defined(__x86_64__) || defined(_M_X64)
  return CFI_ARCH_X86_64;
#elif defined(__aarch64__) || defined(_M_ARM64)
  return CFI_ARCH_AARCH64;
#else
  return CFI_ARCH_X86_64;
#endif
}

static uint16_t arch_sp_reg(CfiArch arch) {
  return (arch == CFI_ARCH_AARCH64) ? AARCH64_DWARF_SP : X86_64_DWARF_SP;
}

static uint16_t arch_fp_reg(CfiArch arch) {
  return (arch == CFI_ARCH_AARCH64) ? AARCH64_DWARF_FP : X86_64_DWARF_FP;
}

static uint16_t arch_ra_reg(CfiArch arch) {
  return (arch == CFI_ARCH_AARCH64) ? AARCH64_DWARF_RA : X86_64_DWARF_RA;
}

uint32_t CfiCsr_DwarfRegToCsrIdx(CfiArch arch, uint64_t dwarfReg) {
  CfiArch resolved = resolve_arch(arch);
  if (resolved == CFI_ARCH_X86_64) {
    switch (dwarfReg) {
      case 3U:  return 0U; /* rbx */
      case 6U:  return 1U; /* rbp */
      case 12U: return 2U; /* r12 */
      case 13U: return 3U; /* r13 */
      case 14U: return 4U; /* r14 */
      case 15U: return 5U; /* r15 */
      default:  return UINT32_MAX;
    }
  }
  if (resolved == CFI_ARCH_AARCH64) {
    if (dwarfReg >= 19U && dwarfReg <= 29U) {
      return (uint32_t)(dwarfReg - 19U); /* x19..x28, x29(fp) */
    }
    return UINT32_MAX;
  }
  return UINT32_MAX;
}

const char *CfiCsr_StatusName(CfiFrameStatus status) {
  switch (status) {
    case CFI_STATUS_OK_SP_BASED:        return "OK_SP_BASED";
    case CFI_STATUS_OK_FP_BASED:        return "OK_FP_BASED";
    case CFI_STATUS_FP_BASED_UNRESOLVED: return "FP_BASED_UNRESOLVED";
    case CFI_STATUS_DYNAMIC_CFA:        return "DYNAMIC_CFA";
    case CFI_STATUS_INVALID_OFFSET:     return "INVALID_OFFSET";
    case CFI_STATUS_NOT_FOUND:          return "NOT_FOUND";
    case CFI_STATUS_ERROR:              return "ERROR";
    default:                            return "UNKNOWN";
  }
}

/* ---------- Encoded pointer reader ---------- */
static bool read_encoded_pointer(const uint8_t *buf,
                                 size_t size,
                                 size_t *pos,
                                 uint8_t encoding,
                                 uint8_t addrSize,
                                 uint64_t sectionVAddr,
                                 uint64_t textBase,
                                 uint64_t dataBase,
                                 uint64_t funcBase,
                                 bool applyBase,
                                 uint64_t *outVal) {
  if (encoding == DW_EH_PE_OMIT) {
    *outVal = 0U;
    return true;
  }
  if (applyBase && (encoding & DW_EH_PE_INDIRECT) != 0U) {
    return false;
  }

  uint8_t fmt = (uint8_t)(encoding & DW_EH_PE_FMT_MASK);
  uint8_t app = (uint8_t)(encoding & DW_EH_PE_APP_MASK);

  if (app == DW_EH_PE_ALIGNED) {
    size_t align = (addrSize == 4U) ? 4U : 8U;
    size_t rem = (*pos) % align;
    if (rem != 0U) {
      size_t pad = align - rem;
      if (size - *pos < pad) {
        return false;
      }
      *pos += pad;
    }
  }

  size_t fieldOffset = *pos;
  uint64_t uval = 0U;
  int64_t sval = 0;
  bool isSigned = false;

  switch (fmt) {
    case DW_EH_PE_ABSPTR:
      if (addrSize == 4U) {
        uint32_t v32 = 0U;
        if (!read_u32(buf, size, pos, &v32)) return false;
        uval = (uint64_t)v32;
      } else {
        if (!read_u64(buf, size, pos, &uval)) return false;
      }
      break;
    case DW_EH_PE_ULEB128:
      if (!read_uleb128(buf, size, pos, &uval)) return false;
      break;
    case DW_EH_PE_UDATA2: {
      uint16_t v16 = 0U;
      if (!read_u16(buf, size, pos, &v16)) return false;
      uval = (uint64_t)v16;
      break;
    }
    case DW_EH_PE_UDATA4: {
      uint32_t v32 = 0U;
      if (!read_u32(buf, size, pos, &v32)) return false;
      uval = (uint64_t)v32;
      break;
    }
    case DW_EH_PE_UDATA8:
      if (!read_u64(buf, size, pos, &uval)) return false;
      break;
    case DW_EH_PE_SLEB128:
      if (!read_sleb128(buf, size, pos, &sval)) return false;
      isSigned = true;
      break;
    case DW_EH_PE_SDATA2: {
      int16_t v16 = 0;
      if (!read_i16(buf, size, pos, &v16)) return false;
      sval = (int64_t)v16;
      isSigned = true;
      break;
    }
    case DW_EH_PE_SDATA4: {
      int32_t v32 = 0;
      if (!read_i32(buf, size, pos, &v32)) return false;
      sval = (int64_t)v32;
      isSigned = true;
      break;
    }
    case DW_EH_PE_SDATA8:
      if (!read_i64(buf, size, pos, &sval)) return false;
      isSigned = true;
      break;
    default:
      return false;
  }

  if (!applyBase) {
    if (isSigned) {
      uint64_t tmp = 0U;
      memcpy(&tmp, &sval, sizeof(tmp));
      *outVal = tmp;
    } else {
      *outVal = uval;
    }
    return true;
  }

  uint64_t base = 0U;
  switch (app) {
    case 0U:
    case DW_EH_PE_ALIGNED:
      base = 0U;
      break;
    case DW_EH_PE_PCREL:
      base = sectionVAddr + (uint64_t)fieldOffset;
      break;
    case DW_EH_PE_TEXTREL:
      base = textBase;
      break;
    case DW_EH_PE_DATAREL:
      base = (dataBase != 0U) ? dataBase : sectionVAddr;
      break;
    case DW_EH_PE_FUNCREL:
      base = funcBase;
      break;
    default:
      return false;
  }

  if (isSigned) {
    uint64_t raw = 0U;
    memcpy(&raw, &sval, sizeof(raw));
    *outVal = base + raw;
  } else {
    *outVal = base + uval;
  }
  return true;
}

/* ---------- CFI state & bytecode interpreter ---------- */
typedef enum CfiCfaKind {
  CFI_CFA_UNDEF = 0,
  CFI_CFA_REG_OFFSET = 1,
  CFI_CFA_EXPRESSION = 2
} CfiCfaKind;

typedef enum CfiRegRule {
  CFI_RULE_UNDEFINED = 0,
  CFI_RULE_SAME_VALUE = 1,
  CFI_RULE_OFFSET = 2,
  CFI_RULE_OTHER = 3
} CfiRegRule;

typedef struct CfiState {
  CfiCfaKind cfaKind;
  uint16_t cfaReg;
  int64_t cfaOffset;
  CfiRegRule raRule;
  int64_t raOffset;
  CfiRegRule csrRule[REFMAP_MAX_CSR_REGS];
  int64_t csrOffset[REFMAP_MAX_CSR_REGS];
} CfiState;

static void cfi_set_reg_rule(CfiState *state,
                             CfiArch arch,
                             uint64_t dwarfReg,
                             uint64_t raReg,
                             CfiRegRule rule,
                             int64_t offset) {
  if (dwarfReg == raReg) {
    state->raRule = rule;
    state->raOffset = (rule == CFI_RULE_OFFSET) ? offset : 0;
  }
  uint32_t idx = CfiCsr_DwarfRegToCsrIdx(arch, dwarfReg);
  if (idx != UINT32_MAX && idx < REFMAP_MAX_CSR_REGS) {
    state->csrRule[idx] = rule;
    state->csrOffset[idx] = (rule == CFI_RULE_OFFSET) ? offset : 0;
  }
}

static void cfi_restore_reg(CfiState *state,
                            const CfiState *initState,
                            CfiArch arch,
                            uint64_t dwarfReg,
                            uint64_t raReg) {
  if (dwarfReg == raReg) {
    state->raRule = initState->raRule;
    state->raOffset = initState->raOffset;
  }
  uint32_t idx = CfiCsr_DwarfRegToCsrIdx(arch, dwarfReg);
  if (idx != UINT32_MAX && idx < REFMAP_MAX_CSR_REGS) {
    state->csrRule[idx] = initState->csrRule[idx];
    state->csrOffset[idx] = initState->csrOffset[idx];
  }
}

static bool skip_expr_block(const uint8_t *buf, size_t size, size_t *pos) {
  uint64_t len = 0U;
  if (!read_uleb128(buf, size, pos, &len)) {
    return false;
  }
  if (len > (uint64_t)CFI_MAX_EXPR_LEN || len > (uint64_t)(size - *pos)) {
    return false;
  }
  *pos += (size_t)len;
  return true;
}

static int cfi_exec_instructions(const CfiCsrIndex *idx,
                                 const CfiCie *cie,
                                 const uint8_t *insns,
                                 size_t insnsLen,
                                 size_t insnsOffset,
                                 uint64_t funcBase,
                                 bool stopAtTargetPc,
                                 uint64_t *curPc,
                                 uint64_t targetPc,
                                 const CfiState *initState,
                                 CfiState *state) {
  size_t pos = 0U;
  uint32_t steps = 0U;
  CfiState stack[CFI_MAX_STATE_STACK];
  uint32_t sp = 0U;

  while (pos < insnsLen) {
    if (steps >= CFI_MAX_INSN_STEPS) {
      return CFI_ERR_LIMIT;
    }
    steps += 1U;

    uint8_t op = insns[pos++];
    uint8_t primary = (uint8_t)(op & DW_CFA_PRIMARY_MASK);

    if (primary == DW_CFA_ADVANCE_LOC) {
      uint64_t delta = (uint64_t)(op & DW_CFA_OPERAND_MASK);
      if (cie->codeAlign != 0U && delta > UINT64_MAX / cie->codeAlign) {
        return CFI_ERR_OVERFLOW;
      }
      uint64_t nextPc = 0U;
      if (!checked_add_u64(*curPc, delta * cie->codeAlign, &nextPc)) {
        return CFI_ERR_OVERFLOW;
      }
      if (stopAtTargetPc && nextPc > targetPc) {
        return CFI_OK;
      }
      *curPc = nextPc;
      continue;
    }

    if (primary == DW_CFA_OFFSET) {
      uint64_t reg = (uint64_t)(op & DW_CFA_OPERAND_MASK);
      uint64_t factored = 0U;
      int64_t offset = 0;
      if (!read_uleb128(insns, insnsLen, &pos, &factored)) {
        return CFI_ERR_TRUNCATED;
      }
      if (!checked_mul_u64_to_i64(factored, cie->dataAlign, &offset)) {
        return CFI_ERR_OVERFLOW;
      }
      cfi_set_reg_rule(state, idx->arch, reg, cie->raReg, CFI_RULE_OFFSET, offset);
      continue;
    }

    if (primary == DW_CFA_RESTORE) {
      uint64_t reg = (uint64_t)(op & DW_CFA_OPERAND_MASK);
      if (initState != NULL) {
        cfi_restore_reg(state, initState, idx->arch, reg, cie->raReg);
      }
      continue;
    }

    switch (op) {
      case DW_CFA_NOP:
      case DW_CFA_AARCH64_NEGATE_RA_STATE:
        break;

      case DW_CFA_SET_LOC: {
        uint64_t nextPc = 0U;
        uint64_t locBase = 0U;
        if (cie->fdeEncoding == DW_EH_PE_OMIT) {
          return CFI_ERR_FORMAT;
        }
        if (!checked_add_u64(idx->sectionVAddr, (uint64_t)insnsOffset,
                             &locBase)) {
          return CFI_ERR_OVERFLOW;
        }
        if (!read_encoded_pointer(insns, insnsLen, &pos, cie->fdeEncoding,
                                  cie->addressSize, locBase,
                                  idx->textBase, idx->dataBase, funcBase,
                                  true, &nextPc)) {
          return CFI_ERR_TRUNCATED;
        }
        if (nextPc < *curPc) {
          return CFI_ERR_FORMAT;
        }
        if (stopAtTargetPc && nextPc > targetPc) {
          return CFI_OK;
        }
        *curPc = nextPc;
        break;
      }

      case DW_CFA_ADVANCE_LOC1: {
        uint8_t d1 = 0U;
        if (!read_u8(insns, insnsLen, &pos, &d1)) {
          return CFI_ERR_TRUNCATED;
        }
        uint64_t delta = (uint64_t)d1;
        if (cie->codeAlign != 0U && delta > UINT64_MAX / cie->codeAlign) {
          return CFI_ERR_OVERFLOW;
        }
        uint64_t nextPc = 0U;
        if (!checked_add_u64(*curPc, delta * cie->codeAlign, &nextPc)) {
          return CFI_ERR_OVERFLOW;
        }
        if (stopAtTargetPc && nextPc > targetPc) {
          return CFI_OK;
        }
        *curPc = nextPc;
        break;
      }

      case DW_CFA_ADVANCE_LOC2: {
        uint16_t d2 = 0U;
        if (!read_u16(insns, insnsLen, &pos, &d2)) {
          return CFI_ERR_TRUNCATED;
        }
        uint64_t delta = (uint64_t)d2;
        if (cie->codeAlign != 0U && delta > UINT64_MAX / cie->codeAlign) {
          return CFI_ERR_OVERFLOW;
        }
        uint64_t nextPc = 0U;
        if (!checked_add_u64(*curPc, delta * cie->codeAlign, &nextPc)) {
          return CFI_ERR_OVERFLOW;
        }
        if (stopAtTargetPc && nextPc > targetPc) {
          return CFI_OK;
        }
        *curPc = nextPc;
        break;
      }

      case DW_CFA_ADVANCE_LOC4: {
        uint32_t d4 = 0U;
        if (!read_u32(insns, insnsLen, &pos, &d4)) {
          return CFI_ERR_TRUNCATED;
        }
        uint64_t delta = (uint64_t)d4;
        if (cie->codeAlign != 0U && delta > UINT64_MAX / cie->codeAlign) {
          return CFI_ERR_OVERFLOW;
        }
        uint64_t nextPc = 0U;
        if (!checked_add_u64(*curPc, delta * cie->codeAlign, &nextPc)) {
          return CFI_ERR_OVERFLOW;
        }
        if (stopAtTargetPc && nextPc > targetPc) {
          return CFI_OK;
        }
        *curPc = nextPc;
        break;
      }

      case DW_CFA_OFFSET_EXTENDED: {
        uint64_t reg = 0U, factored = 0U;
        int64_t offset = 0;
        if (!read_uleb128(insns, insnsLen, &pos, &reg) ||
            !read_uleb128(insns, insnsLen, &pos, &factored)) {
          return CFI_ERR_TRUNCATED;
        }
        if (!checked_mul_u64_to_i64(factored, cie->dataAlign, &offset)) {
          return CFI_ERR_OVERFLOW;
        }
        cfi_set_reg_rule(state, idx->arch, reg, cie->raReg, CFI_RULE_OFFSET, offset);
        break;
      }

      case DW_CFA_OFFSET_EXTENDED_SF: {
        uint64_t reg = 0U;
        int64_t sfact = 0, offset = 0;
        if (!read_uleb128(insns, insnsLen, &pos, &reg) ||
            !read_sleb128(insns, insnsLen, &pos, &sfact)) {
          return CFI_ERR_TRUNCATED;
        }
        if (!checked_mul_i64(sfact, cie->dataAlign, &offset)) {
          return CFI_ERR_OVERFLOW;
        }
        cfi_set_reg_rule(state, idx->arch, reg, cie->raReg, CFI_RULE_OFFSET, offset);
        break;
      }

      case DW_CFA_GNU_NEG_OFFSET_EXTENDED: {
        uint64_t reg = 0U, factored = 0U;
        int64_t offset = 0;
        if (!read_uleb128(insns, insnsLen, &pos, &reg) ||
            !read_uleb128(insns, insnsLen, &pos, &factored)) {
          return CFI_ERR_TRUNCATED;
        }
        if (!checked_mul_u64_to_i64(factored, cie->dataAlign, &offset)) {
          return CFI_ERR_OVERFLOW;
        }
        if (offset == INT64_MIN) {
          return CFI_ERR_OVERFLOW;
        }
        cfi_set_reg_rule(state, idx->arch, reg, cie->raReg, CFI_RULE_OFFSET, -offset);
        break;
      }

      case DW_CFA_RESTORE_EXTENDED: {
        uint64_t reg = 0U;
        if (!read_uleb128(insns, insnsLen, &pos, &reg)) {
          return CFI_ERR_TRUNCATED;
        }
        if (initState != NULL) {
          cfi_restore_reg(state, initState, idx->arch, reg, cie->raReg);
        }
        break;
      }

      case DW_CFA_UNDEFINED: {
        uint64_t reg = 0U;
        if (!read_uleb128(insns, insnsLen, &pos, &reg)) {
          return CFI_ERR_TRUNCATED;
        }
        cfi_set_reg_rule(state, idx->arch, reg, cie->raReg, CFI_RULE_UNDEFINED, 0);
        break;
      }

      case DW_CFA_SAME_VALUE: {
        uint64_t reg = 0U;
        if (!read_uleb128(insns, insnsLen, &pos, &reg)) {
          return CFI_ERR_TRUNCATED;
        }
        cfi_set_reg_rule(state, idx->arch, reg, cie->raReg, CFI_RULE_SAME_VALUE, 0);
        break;
      }

      case DW_CFA_REGISTER: {
        uint64_t reg1 = 0U, reg2 = 0U;
        if (!read_uleb128(insns, insnsLen, &pos, &reg1) ||
            !read_uleb128(insns, insnsLen, &pos, &reg2)) {
          return CFI_ERR_TRUNCATED;
        }
        cfi_set_reg_rule(state, idx->arch, reg1, cie->raReg, CFI_RULE_OTHER, 0);
        break;
      }

      case DW_CFA_REMEMBER_STATE:
        if (sp >= CFI_MAX_STATE_STACK) {
          return CFI_ERR_LIMIT;
        }
        stack[sp++] = *state;
        break;

      case DW_CFA_RESTORE_STATE:
        if (sp == 0U) {
          return CFI_ERR_FORMAT;
        }
        *state = stack[--sp];
        break;

      case DW_CFA_DEF_CFA: {
        uint64_t reg = 0U, off = 0U;
        if (!read_uleb128(insns, insnsLen, &pos, &reg) ||
            !read_uleb128(insns, insnsLen, &pos, &off)) {
          return CFI_ERR_TRUNCATED;
        }
        if (reg > (uint64_t)UINT16_MAX || off > (uint64_t)INT64_MAX) {
          return CFI_ERR_OVERFLOW;
        }
        state->cfaKind = CFI_CFA_REG_OFFSET;
        state->cfaReg = (uint16_t)reg;
        state->cfaOffset = (int64_t)off;
        break;
      }

      case DW_CFA_DEF_CFA_SF: {
        uint64_t reg = 0U;
        int64_t sfact = 0, off = 0;
        if (!read_uleb128(insns, insnsLen, &pos, &reg) ||
            !read_sleb128(insns, insnsLen, &pos, &sfact)) {
          return CFI_ERR_TRUNCATED;
        }
        if (reg > (uint64_t)UINT16_MAX ||
            !checked_mul_i64(sfact, cie->dataAlign, &off)) {
          return CFI_ERR_OVERFLOW;
        }
        state->cfaKind = CFI_CFA_REG_OFFSET;
        state->cfaReg = (uint16_t)reg;
        state->cfaOffset = off;
        break;
      }

      case DW_CFA_DEF_CFA_REGISTER: {
        uint64_t reg = 0U;
        if (!read_uleb128(insns, insnsLen, &pos, &reg)) {
          return CFI_ERR_TRUNCATED;
        }
        if (reg > (uint64_t)UINT16_MAX) {
          return CFI_ERR_OVERFLOW;
        }
        state->cfaKind = CFI_CFA_REG_OFFSET;
        state->cfaReg = (uint16_t)reg;
        break;
      }

      case DW_CFA_DEF_CFA_OFFSET: {
        uint64_t off = 0U;
        if (!read_uleb128(insns, insnsLen, &pos, &off)) {
          return CFI_ERR_TRUNCATED;
        }
        if (off > (uint64_t)INT64_MAX) {
          return CFI_ERR_OVERFLOW;
        }
        state->cfaOffset = (int64_t)off;
        break;
      }

      case DW_CFA_DEF_CFA_OFFSET_SF: {
        int64_t sfact = 0, off = 0;
        if (!read_sleb128(insns, insnsLen, &pos, &sfact)) {
          return CFI_ERR_TRUNCATED;
        }
        if (!checked_mul_i64(sfact, cie->dataAlign, &off)) {
          return CFI_ERR_OVERFLOW;
        }
        state->cfaOffset = off;
        break;
      }

      case DW_CFA_DEF_CFA_EXPRESSION:
        if (!skip_expr_block(insns, insnsLen, &pos)) {
          return CFI_ERR_TRUNCATED;
        }
        state->cfaKind = CFI_CFA_EXPRESSION;
        break;

      case DW_CFA_EXPRESSION: {
        uint64_t reg = 0U;
        if (!read_uleb128(insns, insnsLen, &pos, &reg) ||
            !skip_expr_block(insns, insnsLen, &pos)) {
          return CFI_ERR_TRUNCATED;
        }
        cfi_set_reg_rule(state, idx->arch, reg, cie->raReg, CFI_RULE_OTHER, 0);
        break;
      }

      case DW_CFA_VAL_OFFSET: {
        uint64_t reg = 0U, off = 0U;
        if (!read_uleb128(insns, insnsLen, &pos, &reg) ||
            !read_uleb128(insns, insnsLen, &pos, &off)) {
          return CFI_ERR_TRUNCATED;
        }
        cfi_set_reg_rule(state, idx->arch, reg, cie->raReg, CFI_RULE_OTHER, 0);
        break;
      }

      case DW_CFA_VAL_OFFSET_SF: {
        uint64_t reg = 0U;
        int64_t sfact = 0;
        if (!read_uleb128(insns, insnsLen, &pos, &reg) ||
            !read_sleb128(insns, insnsLen, &pos, &sfact)) {
          return CFI_ERR_TRUNCATED;
        }
        cfi_set_reg_rule(state, idx->arch, reg, cie->raReg, CFI_RULE_OTHER, 0);
        break;
      }

      case DW_CFA_VAL_EXPRESSION: {
        uint64_t reg = 0U;
        if (!read_uleb128(insns, insnsLen, &pos, &reg) ||
            !skip_expr_block(insns, insnsLen, &pos)) {
          return CFI_ERR_TRUNCATED;
        }
        cfi_set_reg_rule(state, idx->arch, reg, cie->raReg, CFI_RULE_OTHER, 0);
        break;
      }

      case DW_CFA_GNU_ARGS_SIZE: {
        uint64_t argsSize = 0U;
        if (!read_uleb128(insns, insnsLen, &pos, &argsSize)) {
          return CFI_ERR_TRUNCATED;
        }
        break;
      }

      default:
        return CFI_ERR_FORMAT;
    }
  }

  return CFI_OK;
}

/* ---------- FDE sorting ---------- */
static int cmp_fde(const void *a, const void *b) {
  const CfiFde *fa = (const CfiFde *)a;
  const CfiFde *fb = (const CfiFde *)b;
  if (fa->pcBegin < fb->pcBegin) return -1;
  if (fa->pcBegin > fb->pcBegin) return 1;
  if (fa->pcEnd < fb->pcEnd) return -1;
  if (fa->pcEnd > fb->pcEnd) return 1;
  return 0;
}

static int find_cie_by_offset(const CfiCie *cies, uint32_t count, size_t offset) {
  for (uint32_t i = 0U; i < count; i++) {
    if (cies[i].offset == offset) {
      return (int)i;
    }
  }
  return -1;
}

/* ---------- Public API ---------- */
int CfiCsrIndex_Parse(CfiCsrIndex *idx,
                      const uint8_t *ehFrame,
                      size_t ehFrameSize,
                      const CfiCsrOptions *opts) {
  if (idx == NULL) {
    return CFI_ERR_ARG;
  }
  memset(idx, 0, sizeof(*idx));
  if (ehFrame == NULL && ehFrameSize > 0U) {
    return CFI_ERR_ARG;
  }

  idx->arch = resolve_arch((opts != NULL) ? opts->arch : CFI_ARCH_HOST);
  idx->sectionVAddr = (opts != NULL) ? opts->sectionVAddr : 0U;
  idx->textBase = (opts != NULL) ? opts->textBase : 0U;
  idx->dataBase = (opts != NULL) ? opts->dataBase : 0U;
  idx->allowFpFrameSizeFallback =
      (opts != NULL) ? opts->allowFpFrameSizeFallback : false;
  idx->attestNoDynamicStack =
      (opts != NULL) ? opts->attestNoDynamicStack : false;

  if (ehFrameSize == 0U) {
    return CFI_OK;
  }

  uint32_t cieCap = 16U;
  uint32_t fdeCap = 64U;
  CfiCie *cies = (CfiCie *)calloc(cieCap, sizeof(CfiCie));
  CfiFde *fdes = (CfiFde *)calloc(fdeCap, sizeof(CfiFde));
  if (cies == NULL || fdes == NULL) {
    free(cies);
    free(fdes);
    return CFI_ERR_OOM;
  }

  uint32_t cieCount = 0U;
  uint32_t fdeCount = 0U;
  size_t pos = 0U;
  int rc = CFI_OK;

  while (pos < ehFrameSize) {
    size_t entryStart = pos;
    if (ehFrameSize - pos < 4U) {
      idx->stats.truncatedTailBytes = (uint32_t)(ehFrameSize - pos);
      rc = CFI_ERR_TRUNCATED;
      break;
    }

    uint32_t len32 = 0U;
    if (!read_u32(ehFrame, ehFrameSize, &pos, &len32)) {
      rc = CFI_ERR_TRUNCATED;
      break;
    }
    if (len32 == 0U) {
      /* ZERO terminator marking end of .eh_frame. */
      break;
    }

    bool isDwarf64 = false;
    uint64_t bodyLen = (uint64_t)len32;
    size_t idFieldPos = pos;
    if (len32 == 0xFFFFFFFFU) {
      isDwarf64 = true;
      if (!read_u64(ehFrame, ehFrameSize, &pos, &bodyLen)) {
        rc = CFI_ERR_TRUNCATED;
        break;
      }
      idFieldPos = pos;
    }

    if (bodyLen > (uint64_t)(ehFrameSize - pos)) {
      rc = CFI_ERR_TRUNCATED;
      break;
    }
    size_t entryEnd = pos + (size_t)bodyLen;
    size_t idSize = isDwarf64 ? 8U : 4U;
    if (bodyLen < idSize) {
      rc = CFI_ERR_FORMAT;
      break;
    }

    uint64_t cieId = 0U;
    if (isDwarf64) {
      if (!read_u64(ehFrame, entryEnd, &pos, &cieId)) {
        rc = CFI_ERR_TRUNCATED;
        break;
      }
    } else {
      uint32_t id32 = 0U;
      if (!read_u32(ehFrame, entryEnd, &pos, &id32)) {
        rc = CFI_ERR_TRUNCATED;
        break;
      }
      cieId = (uint64_t)id32;
    }

    if (cieId == 0U) {
      /* CIE entry */
      if (cieCount >= CFI_MAX_CIES) {
        rc = CFI_ERR_LIMIT;
        break;
      }
      if (cieCount == cieCap) {
        if (cieCap > UINT32_MAX / 2U) {
          rc = CFI_ERR_OVERFLOW;
          break;
        }
        uint32_t newCap = cieCap * 2U;
        if (newCap > CFI_MAX_CIES) newCap = CFI_MAX_CIES;
        CfiCie *nc = (CfiCie *)realloc(cies, (size_t)newCap * sizeof(CfiCie));
        if (nc == NULL) {
          rc = CFI_ERR_OOM;
          break;
        }
        cies = nc;
        cieCap = newCap;
      }

      CfiCie cie;
      memset(&cie, 0, sizeof(cie));
      cie.offset = entryStart;
      cie.fdeEncoding = DW_EH_PE_ABSPTR;
      cie.lsdaEncoding = DW_EH_PE_OMIT;
      cie.personalityEncoding = DW_EH_PE_OMIT;
      cie.addressSize = 8U;

      if (!read_u8(ehFrame, entryEnd, &pos, &cie.version)) {
        rc = CFI_ERR_TRUNCATED;
        break;
      }
      if (cie.version != 1U && cie.version != 3U && cie.version != 4U) {
        rc = CFI_ERR_UNSUPPORTED;
        break;
      }

      /* Read NUL-terminated augmentation string with DoS bound. */
      char aug[CFI_MAX_AUG_LEN];
      size_t augLen = 0U;
      bool augTerminated = false;
      while (pos < entryEnd && augLen < sizeof(aug) - 1U) {
        uint8_t ch = ehFrame[pos++];
        if (ch == 0U) {
          augTerminated = true;
          break;
        }
        aug[augLen++] = (char)ch;
      }
      if (!augTerminated) {
        rc = CFI_ERR_FORMAT;
        break;
      }
      aug[augLen] = '\0';
      if (augLen > 0U && aug[0] != 'z') {
        rc = CFI_ERR_UNSUPPORTED;
        break;
      }
      cie.hasAugmentationZ = (augLen > 0U && aug[0] == 'z');

      if (cie.version == 4U) {
        uint8_t segSelSize = 0U;
        if (!read_u8(ehFrame, entryEnd, &pos, &cie.addressSize) ||
            !read_u8(ehFrame, entryEnd, &pos, &segSelSize)) {
          rc = CFI_ERR_TRUNCATED;
          break;
        }
        if (cie.addressSize != 4U && cie.addressSize != 8U) {
          rc = CFI_ERR_UNSUPPORTED;
          break;
        }
        (void)segSelSize;
      }

      if (!read_uleb128(ehFrame, entryEnd, &pos, &cie.codeAlign) ||
          !read_sleb128(ehFrame, entryEnd, &pos, &cie.dataAlign)) {
        rc = CFI_ERR_TRUNCATED;
        break;
      }
      if (cie.codeAlign == 0U) {
        rc = CFI_ERR_FORMAT;
        break;
      }

      if (cie.version == 1U) {
        uint8_t ra8 = 0U;
        if (!read_u8(ehFrame, entryEnd, &pos, &ra8)) {
          rc = CFI_ERR_TRUNCATED;
          break;
        }
        cie.raReg = (uint64_t)ra8;
      } else {
        if (!read_uleb128(ehFrame, entryEnd, &pos, &cie.raReg)) {
          rc = CFI_ERR_TRUNCATED;
          break;
        }
      }

      if (cie.hasAugmentationZ) {
        uint64_t augDataLen = 0U;
        if (!read_uleb128(ehFrame, entryEnd, &pos, &augDataLen)) {
          rc = CFI_ERR_TRUNCATED;
          break;
        }
        if (augDataLen > (uint64_t)(entryEnd - pos)) {
          rc = CFI_ERR_TRUNCATED;
          break;
        }
        size_t augEnd = pos + (size_t)augDataLen;
        for (size_t i = 1U; i < augLen; i++) {
          char c = aug[i];
          if (c == 'L') {
            if (!read_u8(ehFrame, augEnd, &pos, &cie.lsdaEncoding)) {
              rc = CFI_ERR_TRUNCATED;
              break;
            }
          } else if (c == 'P') {
            uint64_t dummy = 0U;
            if (!read_u8(ehFrame, augEnd, &pos, &cie.personalityEncoding) ||
                !read_encoded_pointer(ehFrame, augEnd, &pos,
                                      cie.personalityEncoding, cie.addressSize,
                                      idx->sectionVAddr, idx->textBase,
                                      idx->dataBase, 0U, false, &dummy)) {
              rc = CFI_ERR_TRUNCATED;
              break;
            }
          } else if (c == 'R') {
            if (!read_u8(ehFrame, augEnd, &pos, &cie.fdeEncoding)) {
              rc = CFI_ERR_TRUNCATED;
              break;
            }
          } else if (c == 'S') {
            cie.isSignalFrame = true;
          } else if (c == 'B' || c == 'G') {
            /* Consume 0 bytes in augmentation data. */
          } else {
            rc = CFI_ERR_UNSUPPORTED;
            break;
          }
        }
        if (rc != CFI_OK) {
          break;
        }
        pos = augEnd;
      }

      cie.initInsns = ehFrame + pos;
      cie.initInsnsLen = entryEnd - pos;
      cie.initInsnsOffset = pos;
      cies[cieCount++] = cie;
      idx->stats.totalCies += 1U;
    } else {
      /* FDE entry: cieId is a backward byte offset from idFieldPos. */
      if (cieId > (uint64_t)idFieldPos) {
        rc = CFI_ERR_FORMAT;
        break;
      }
      size_t cieOffset = idFieldPos - (size_t)cieId;
      int cieIdx = find_cie_by_offset(cies, cieCount, cieOffset);
      if (cieIdx < 0) {
        rc = CFI_ERR_FORMAT;
        break;
      }
      const CfiCie *cie = &cies[cieIdx];

      uint64_t pcBegin = 0U;
      uint64_t pcRange = 0U;
      uint8_t rangeFmt = (uint8_t)(cie->fdeEncoding & DW_EH_PE_FMT_MASK);
      if (!read_encoded_pointer(ehFrame, entryEnd, &pos, cie->fdeEncoding,
                                cie->addressSize, idx->sectionVAddr,
                                idx->textBase, idx->dataBase, 0U,
                                true, &pcBegin) ||
          !read_encoded_pointer(ehFrame, entryEnd, &pos, rangeFmt,
                                cie->addressSize, idx->sectionVAddr,
                                idx->textBase, idx->dataBase, 0U,
                                false, &pcRange)) {
        rc = CFI_ERR_TRUNCATED;
        break;
      }
      if (rangeFmt == DW_EH_PE_SLEB128 || rangeFmt == DW_EH_PE_SDATA2 ||
          rangeFmt == DW_EH_PE_SDATA4 || rangeFmt == DW_EH_PE_SDATA8) {
        int64_t srange = 0;
        memcpy(&srange, &pcRange, sizeof(srange));
        if (srange < 0) {
          rc = CFI_ERR_FORMAT;
          break;
        }
      }

      if (cie->hasAugmentationZ) {
        uint64_t augDataLen = 0U;
        if (!read_uleb128(ehFrame, entryEnd, &pos, &augDataLen)) {
          rc = CFI_ERR_TRUNCATED;
          break;
        }
        if (augDataLen > (uint64_t)(entryEnd - pos)) {
          rc = CFI_ERR_TRUNCATED;
          break;
        }
        pos += (size_t)augDataLen;
      }

      idx->stats.totalFdes += 1U;
      uint64_t pcEnd = 0U;
      if (pcRange == 0U || !checked_add_u64(pcBegin, pcRange, &pcEnd)) {
        idx->stats.skippedFdes += 1U;
        pos = entryEnd;
        continue;
      }

      if (fdeCount >= CFI_MAX_FDES) {
        rc = CFI_ERR_LIMIT;
        break;
      }
      if (fdeCount == fdeCap) {
        if (fdeCap > UINT32_MAX / 2U) {
          rc = CFI_ERR_OVERFLOW;
          break;
        }
        uint32_t newCap = fdeCap * 2U;
        if (newCap > CFI_MAX_FDES) newCap = CFI_MAX_FDES;
        CfiFde *nf = (CfiFde *)realloc(fdes, (size_t)newCap * sizeof(CfiFde));
        if (nf == NULL) {
          rc = CFI_ERR_OOM;
          break;
        }
        fdes = nf;
        fdeCap = newCap;
      }

      CfiFde fde;
      fde.pcBegin = pcBegin;
      fde.pcEnd = pcEnd;
      fde.cieIndex = (uint32_t)cieIdx;
      fde.insns = ehFrame + pos;
      fde.insnsLen = entryEnd - pos;
      fde.insnsOffset = pos;
      fdes[fdeCount++] = fde;
    }

    pos = entryEnd;
  }

  if (rc != CFI_OK) {
    free(cies);
    free(fdes);
    memset(idx, 0, sizeof(*idx));
    return rc;
  }

  if (fdeCount > 1U) {
    qsort(fdes, (size_t)fdeCount, sizeof(CfiFde), cmp_fde);
  }

  idx->cies = cies;
  idx->cieCount = cieCount;
  idx->fdes = fdes;
  idx->fdeCount = fdeCount;
  return CFI_OK;
}

void CfiCsrIndex_Destroy(CfiCsrIndex *idx) {
  if (idx == NULL) {
    return;
  }
  free(idx->cies);
  free(idx->fdes);
  memset(idx, 0, sizeof(*idx));
}

static const CfiFde *find_fde(const CfiCsrIndex *idx, uint64_t pc) {
  uint32_t lo = 0U;
  uint32_t hi = idx->fdeCount;
  while (lo < hi) {
    uint32_t mid = lo + (hi - lo) / 2U;
    const CfiFde *fde = &idx->fdes[mid];
    if (pc < fde->pcBegin) {
      hi = mid;
    } else if (pc >= fde->pcEnd) {
      lo = mid + 1U;
    } else {
      return fde;
    }
  }
  return NULL;
}

static CfiFrameStatus query_fde_ptr(const CfiCsrIndex *idx,
                                    const CfiFde *fde,
                                    uint64_t pc,
                                    uint32_t knownFrameSizeBytes,
                                    CfiResolvedFrame *outFrame) {

  outFrame->fdePcBegin = fde->pcBegin;
  outFrame->fdePcEnd = fde->pcEnd;

  const CfiCie *cie = &idx->cies[fde->cieIndex];
  outFrame->isSignalFrame = cie->isSignalFrame;
  CfiState initState;
  memset(&initState, 0, sizeof(initState));

  uint64_t dummyPc = fde->pcBegin;
  int rc = cfi_exec_instructions(idx, cie, cie->initInsns, cie->initInsnsLen,
                                 cie->initInsnsOffset, fde->pcBegin,
                                 false, &dummyPc, fde->pcEnd, NULL, &initState);
  if (rc != CFI_OK) {
    outFrame->status = CFI_STATUS_ERROR;
    return CFI_STATUS_ERROR;
  }

  CfiState curState = initState;
  uint64_t curPc = fde->pcBegin;
  rc = cfi_exec_instructions(idx, cie, fde->insns, fde->insnsLen,
                             fde->insnsOffset, fde->pcBegin,
                             true, &curPc, pc, &initState, &curState);
  if (rc != CFI_OK) {
    outFrame->status = CFI_STATUS_ERROR;
    return CFI_STATUS_ERROR;
  }

  /* Record raw CFA-relative offsets for inspection / diagnostics. */
  if (curState.raRule == CFI_RULE_OFFSET) {
    outFrame->raSaved = true;
    outFrame->raOffsetFromCfa = curState.raOffset;
  }
  for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; r++) {
    if (curState.csrRule[r] == CFI_RULE_OFFSET) {
      outFrame->csrOffsetsFromCfa[r] = curState.csrOffset[r];
      outFrame->csrCfaPresentMask |= (1U << r);
    }
  }

  if (curState.cfaKind != CFI_CFA_REG_OFFSET) {
    outFrame->status = CFI_STATUS_DYNAMIC_CFA;
    return CFI_STATUS_DYNAMIC_CFA;
  }

  outFrame->cfaReg = curState.cfaReg;
  outFrame->cfaOffset = curState.cfaOffset;

  uint16_t spReg = arch_sp_reg(idx->arch);
  uint16_t fpReg = arch_fp_reg(idx->arch);
  int64_t spToCfa = 0;
  CfiFrameStatus okStatus = CFI_STATUS_OK_SP_BASED;

  if (curState.cfaReg == spReg) {
    if (curState.cfaOffset < 0 || curState.cfaOffset > (int64_t)UINT32_MAX) {
      outFrame->status = CFI_STATUS_INVALID_OFFSET;
      return CFI_STATUS_INVALID_OFFSET;
    }
    spToCfa = curState.cfaOffset;
    okStatus = CFI_STATUS_OK_SP_BASED;
  } else if (curState.cfaReg == fpReg) {
    if (curState.cfaOffset < 0 || curState.cfaOffset > (int64_t)UINT32_MAX) {
      outFrame->status = CFI_STATUS_INVALID_OFFSET;
      return CFI_STATUS_INVALID_OFFSET;
    }
    if (!idx->allowFpFrameSizeFallback || knownFrameSizeBytes == UINT32_MAX) {
      outFrame->status = CFI_STATUS_FP_BASED_UNRESOLVED;
      return CFI_STATUS_FP_BASED_UNRESOLVED;
    }
    uint64_t raWord = (idx->arch == CFI_ARCH_X86_64) ? 8U : 0U;
    uint64_t delta = (uint64_t)knownFrameSizeBytes + raWord;
    if (delta > (uint64_t)UINT32_MAX) {
      outFrame->status = CFI_STATUS_INVALID_OFFSET;
      return CFI_STATUS_INVALID_OFFSET;
    }
    spToCfa = (int64_t)delta;
    okStatus = CFI_STATUS_OK_FP_BASED;
  } else {
    outFrame->status = CFI_STATUS_DYNAMIC_CFA;
    return CFI_STATUS_DYNAMIC_CFA;
  }

  outFrame->callerSpDeltaBytes = (uint32_t)spToCfa;

  if (outFrame->raSaved) {
    int64_t raSpOff = 0;
    if (!checked_add_i64(spToCfa, outFrame->raOffsetFromCfa, &raSpOff) ||
        raSpOff < 0 || raSpOff >= spToCfa || (spToCfa - raSpOff) < 8 ||
        (raSpOff & 7) != 0 || raSpOff > (int64_t)INT32_MAX) {
      outFrame->status = CFI_STATUS_INVALID_OFFSET;
      return CFI_STATUS_INVALID_OFFSET;
    }
    outFrame->hasReturnAddrOffset = true;
    outFrame->returnAddrOffset = (int32_t)raSpOff;
  } else if (arch_ra_reg(idx->arch) == cie->raReg &&
             curState.raRule == CFI_RULE_SAME_VALUE) {
    outFrame->hasReturnAddrOffset = false;
  }

  uint32_t presentMask = 0U;
  for (uint32_t r = 0U; r < REFMAP_MAX_CSR_REGS; r++) {
    if (curState.csrRule[r] != CFI_RULE_OFFSET) {
      continue;
    }
    int64_t spOff = 0;
    if (!checked_add_i64(spToCfa, curState.csrOffset[r], &spOff) ||
        spOff < 0 || spOff >= spToCfa || (spToCfa - spOff) < 8 ||
        (spOff & 7) != 0 || spOff > (int64_t)UINT32_MAX) {
      outFrame->status = CFI_STATUS_INVALID_OFFSET;
      return CFI_STATUS_INVALID_OFFSET;
    }
    outFrame->csrSaveOffsets[r] = (uint32_t)spOff;
    presentMask |= (1U << r);
  }
  outFrame->csrPresentMask = presentMask;
  outFrame->status = okStatus;
  return okStatus;
}

CfiFrameStatus CfiCsrIndex_QueryFde(const CfiCsrIndex *idx,
                                    uint32_t fdeIndex,
                                    uint64_t pc,
                                    uint32_t knownFrameSizeBytes,
                                    CfiResolvedFrame *outFrame) {
  if (idx == NULL || outFrame == NULL) {
    return CFI_STATUS_ERROR;
  }
  memset(outFrame, 0, sizeof(*outFrame));
  if (fdeIndex >= idx->fdeCount) {
    outFrame->status = CFI_STATUS_NOT_FOUND;
    return CFI_STATUS_NOT_FOUND;
  }
  return query_fde_ptr(idx, &idx->fdes[fdeIndex], pc, knownFrameSizeBytes,
                       outFrame);
}

CfiFrameStatus CfiCsrIndex_Query(const CfiCsrIndex *idx,
                                 uint64_t pc,
                                 uint32_t knownFrameSizeBytes,
                                 CfiResolvedFrame *outFrame) {
  if (idx == NULL || outFrame == NULL) {
    return CFI_STATUS_ERROR;
  }
  memset(outFrame, 0, sizeof(*outFrame));
  const CfiFde *fde = find_fde(idx, pc);
  if (fde == NULL) {
    outFrame->status = CFI_STATUS_NOT_FOUND;
    return CFI_STATUS_NOT_FOUND;
  }
  return query_fde_ptr(idx, fde, pc, knownFrameSizeBytes, outFrame);
}

static CfiFrameStatus query_for_safepoint_hook(const CfiCsrIndex *idx,
                                               uintptr_t funcAddr,
                                               uintptr_t strippedPC,
                                               uint64_t rawStackSize,
                                               CfiResolvedFrame *outFrame) {
  uint64_t queryPC = (strippedPC > funcAddr && (uint64_t)strippedPC > 0U)
                         ? ((uint64_t)strippedPC - 1U)
                         : (uint64_t)strippedPC;
  uint32_t knownFrameSize = (rawStackSize <= (uint64_t)UINT32_MAX)
                                ? (uint32_t)rawStackSize
                                : UINT32_MAX;
  CfiFrameStatus st = CfiCsrIndex_Query(idx, queryPC, knownFrameSize, outFrame);
  if (funcAddr != 0U &&
      (st == CFI_STATUS_OK_SP_BASED || st == CFI_STATUS_OK_FP_BASED) &&
      (outFrame->fdePcBegin > (uint64_t)funcAddr ||
       outFrame->fdePcEnd <= (uint64_t)funcAddr)) {
    outFrame->status = CFI_STATUS_NOT_FOUND;
    return CFI_STATUS_NOT_FOUND;
  }
  return st;
}

bool CfiCsrExtractor_Hook(uintptr_t funcAddr,
                          uintptr_t strippedPC,
                          uint64_t rawStackSize,
                          SafepointFrameInfo *inoutFrame,
                          void *ctx) {
  if (ctx == NULL || inoutFrame == NULL) {
    return false;
  }
  const CfiCsrIndex *idx = (const CfiCsrIndex *)ctx;
  CfiResolvedFrame frame;
  CfiFrameStatus st = query_for_safepoint_hook(idx, funcAddr, strippedPC,
                                               rawStackSize, &frame);
  if (st == CFI_STATUS_OK_FP_BASED &&
      !(idx->allowFpFrameSizeFallback && idx->attestNoDynamicStack)) {
    inoutFrame->csrPresentMask = 0U;
    return false;
  }
  if (st != CFI_STATUS_OK_SP_BASED && st != CFI_STATUS_OK_FP_BASED) {
    inoutFrame->csrPresentMask = 0U;
    return false;
  }
  inoutFrame->callerSpDeltaBytes = frame.callerSpDeltaBytes;
  if (frame.hasReturnAddrOffset) {
    inoutFrame->returnAddrOffset = frame.returnAddrOffset;
  }
  memcpy(inoutFrame->csrSaveOffsets, frame.csrSaveOffsets,
         sizeof(uint32_t) * REFMAP_MAX_CSR_REGS);
  inoutFrame->csrPresentMask = frame.csrPresentMask;
  return true;
}

bool CfiCsrExtractor_FpDeltaHook(uintptr_t funcAddr,
                                 uintptr_t strippedPC,
                                 uint64_t rawStackSize,
                                 int64_t *outFpToSpDelta,
                                 void *ctx) {
  if (ctx == NULL || outFpToSpDelta == NULL) {
    return false;
  }
  const CfiCsrIndex *idx = (const CfiCsrIndex *)ctx;
  if (!(idx->allowFpFrameSizeFallback && idx->attestNoDynamicStack)) {
    return false;
  }
  CfiResolvedFrame frame;
  CfiFrameStatus st = query_for_safepoint_hook(idx, funcAddr, strippedPC,
                                               rawStackSize, &frame);
  if (st != CFI_STATUS_OK_FP_BASED) {
    return false;
  }
  int64_t fpToSpDelta = (int64_t)frame.callerSpDeltaBytes - frame.cfaOffset;
  if (fpToSpDelta < 0) {
    return false;
  }
  *outFpToSpDelta = fpToSpDelta;
  return true;
}

bool CfiCsrExtractor_TransitionHook(uintptr_t strippedPC,
                                    SafepointFrameInfo *outInfo,
                                    void *ctx) {
  if (ctx == NULL || outInfo == NULL || strippedPC == (uintptr_t)0U) {
    return false;
  }
  const CfiCsrIndex *idx = (const CfiCsrIndex *)ctx;
  uint64_t queryPC = (uint64_t)strippedPC - 1U;
  CfiResolvedFrame frame;
  CfiFrameStatus st = CfiCsrIndex_Query(idx, queryPC, UINT32_MAX, &frame);
  if (st != CFI_STATUS_OK_SP_BASED) {
    return false;
  }
  if (frame.isSignalFrame) {
    return false;
  }
  if (frame.callerSpDeltaBytes == 0U || !frame.hasReturnAddrOffset) {
    return false;
  }
  if (frame.returnAddrOffset < 0 ||
      (uint32_t)frame.returnAddrOffset > frame.callerSpDeltaBytes ||
      (frame.callerSpDeltaBytes - (uint32_t)frame.returnAddrOffset) <
          sizeof(uintptr_t) ||
      (((uint32_t)frame.returnAddrOffset &
        (uint32_t)(sizeof(uintptr_t) - 1U)) != 0U)) {
    return false;
  }
  memset(outInfo, 0, sizeof(*outInfo));
  outInfo->mapOffset = REFMAP_UNKNOWN_OFFSET;
  outInfo->frameSizeBytes = frame.callerSpDeltaBytes;
  outInfo->callerSpDeltaBytes = frame.callerSpDeltaBytes;
  outInfo->returnAddrOffset = frame.returnAddrOffset;
  outInfo->csrPresentMask = frame.csrPresentMask;
  memcpy(outInfo->csrSaveOffsets, frame.csrSaveOffsets,
         sizeof(uint32_t) * REFMAP_MAX_CSR_REGS);
  return true;
}

#else
typedef int stackslice_unused_tu_t;
#endif
