#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE 1
#endif

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include "HelixMemoryControl.h"
#include <string.h>

// =============================================================================
// Pure Cross-Platform Parsers & Closed-Loop Math (CBMC & Unit-Test Shared)
// =============================================================================
static bool mcIsSpace(char c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

static bool mcParseU64Span(const char *buf, size_t len, size_t *ioPos,
                           uint64_t *outVal) {
    size_t pos = *ioPos;
    while (pos < len && mcIsSpace(buf[pos])) {
        pos++;
    }
    if (pos >= len || buf[pos] < '0' || buf[pos] > '9') {
        return false;
    }
    uint64_t val = 0ULL;
    while (pos < len && buf[pos] >= '0' && buf[pos] <= '9') {
        uint64_t d = (uint64_t)(buf[pos] - '0');
        if (val > (UINT64_MAX / 10ULL) ||
            (val == (UINT64_MAX / 10ULL) && d > (UINT64_MAX % 10ULL))) {
            return false;
        }
        val = val * 10ULL + d;
        pos++;
    }
    if (pos < len && !mcIsSpace(buf[pos])) {
        return false;
    }
    *ioPos = pos;
    *outVal = val;
    return true;
}

static bool mcParseI64Span(const char *buf, size_t len, size_t *ioPos,
                           int64_t *outVal) {
    size_t pos = *ioPos;
    while (pos < len && mcIsSpace(buf[pos])) {
        pos++;
    }
    if (pos >= len) {
        return false;
    }
    bool neg = false;
    if (buf[pos] == '-') {
        neg = true;
        pos++;
        if (pos >= len || buf[pos] < '0' || buf[pos] > '9') {
            return false;
        }
    } else if (buf[pos] == '+') {
        pos++;
        if (pos >= len || buf[pos] < '0' || buf[pos] > '9') {
            return false;
        }
    }
    uint64_t mag = 0ULL;
    if (!mcParseU64Span(buf, len, &pos, &mag)) {
        return false;
    }
    if (neg) {
        if (mag > (uint64_t)INT64_MAX + 1ULL) {
            return false;
        }
        *outVal =
            (mag == (uint64_t)INT64_MAX + 1ULL) ? INT64_MIN : -(int64_t)mag;
    } else {
        if (mag > (uint64_t)INT64_MAX) {
            return false;
        }
        *outVal = (int64_t)mag;
    }
    *ioPos = pos;
    return true;
}

bool HelixMemoryControl_ParseCgroupMemoryValue(const char *buf, size_t len,
                                               uint64_t *outBytes) {
    if (buf == NULL || len == 0U || outBytes == NULL) {
        return false;
    }
    size_t pos = 0U;
    while (pos < len && mcIsSpace(buf[pos])) {
        pos++;
    }
    if (pos + 3U <= len && buf[pos] == 'm' && buf[pos + 1U] == 'a' &&
        buf[pos + 2U] == 'x' && (pos + 3U == len || mcIsSpace(buf[pos + 3U]))) {
        return false; // "max" = unlimited
    }
    uint64_t val = 0ULL;
    if (!mcParseU64Span(buf, len, &pos, &val)) {
        return false;
    }
    while (pos < len && mcIsSpace(buf[pos])) {
        pos++;
    }
    if (pos != len) {
        return false;
    }
    // Cgroup v1 reports PAGE_COUNTER_MAX (~2^63 - 4096) or LONG_MAX for
    // unlimited memory.
    if (val == 0ULL || val >= (1ULL << 60)) {
        return false;
    }
    *outBytes = val;
    return true;
}

static inline const char *mcFindNewline(const char *p, const char *end) {
    while (p < end) {
        if (*p == '\n') {
            return p;
        }
        p++;
    }
    return NULL;
}

static inline bool mcBytesEq(const char *a, const char *b, size_t n) {
    for (size_t i = 0U; i < n; i++) {
        if (a[i] != b[i]) {
            return false;
        }
    }
    return true;
}

bool HelixMemoryControl_ParseCgroupV2InactiveFile(const char *buf, size_t len,
                                                  uint64_t *outBytes) {
    if (buf == NULL || len == 0U || outBytes == NULL) {
        return false;
    }
    const char *p = buf;
    const char *end = buf + len;
    while (p < end) {
        const char *nl = mcFindNewline(p, end);
        size_t lLen = (nl != NULL) ? (size_t)(nl - p) : (size_t)(end - p);
        if (lLen > 14U && mcBytesEq(p, "inactive_file ", 14U)) {
            size_t pos = 14U;
            uint64_t val = 0ULL;
            if (mcParseU64Span(p, lLen, &pos, &val)) {
                while (pos < lLen && mcIsSpace(p[pos])) {
                    pos++;
                }
                if (pos == lLen) {
                    *outBytes = val;
                    return true;
                }
            }
        }
        if (nl == NULL) {
            break;
        }
        p = nl + 1;
    }
    return false;
}

static uint32_t mcQuotaPeriodToMilli(uint64_t quota, uint64_t period) {
    if (quota == 0ULL || period == 0ULL) {
        return HELIX_CPU_MILLI_MIN;
    }
    uint64_t whole = quota / period;
    if (whole >= (uint64_t)HELIX_MAX_GC_THREADS) {
        return HELIX_CPU_MILLI_MAX;
    }
    uint64_t rem = quota % period;
    uint64_t fracMilli;
    if (rem <= (UINT64_MAX / (uint64_t)HELIX_CPU_MILLI_PER_CORE)) {
        fracMilli = (rem * (uint64_t)HELIX_CPU_MILLI_PER_CORE) / period;
    } else {
        uint64_t den = period / (uint64_t)HELIX_CPU_MILLI_PER_CORE;
        fracMilli = den > 0ULL ? (rem / den) : 0ULL;
        if (fracMilli >= (uint64_t)HELIX_CPU_MILLI_PER_CORE) {
            fracMilli = (uint64_t)HELIX_CPU_MILLI_PER_CORE - 1ULL;
        }
    }
    uint64_t milli = whole * (uint64_t)HELIX_CPU_MILLI_PER_CORE + fracMilli;
    if (milli < (uint64_t)HELIX_CPU_MILLI_MIN) {
        return HELIX_CPU_MILLI_MIN;
    }
    if (milli > (uint64_t)HELIX_CPU_MILLI_MAX) {
        return HELIX_CPU_MILLI_MAX;
    }
    return (uint32_t)milli;
}

bool HelixMemoryControl_ParseCgroupV2CpuMaxMilli(const char *buf, size_t len,
                                                 uint64_t *outQuotaUs,
                                                 uint64_t *outPeriodUs,
                                                 uint32_t *outCpuMilli) {
    if (buf == NULL || len == 0U || outCpuMilli == NULL) {
        return false;
    }
    size_t pos = 0U;
    while (pos < len && mcIsSpace(buf[pos])) {
        pos++;
    }
    if (pos + 3U <= len && buf[pos] == 'm' && buf[pos + 1U] == 'a' &&
        buf[pos + 2U] == 'x' && (pos + 3U == len || mcIsSpace(buf[pos + 3U]))) {
        return false; // "max <period>" = unlimited
    }
    uint64_t quota = 0ULL;
    uint64_t period = 0ULL;
    if (!mcParseU64Span(buf, len, &pos, &quota) ||
        !mcParseU64Span(buf, len, &pos, &period)) {
        return false;
    }
    while (pos < len && mcIsSpace(buf[pos])) {
        pos++;
    }
    if (pos != len || quota == 0ULL || period == 0ULL) {
        return false;
    }
    if (outQuotaUs != NULL) {
        *outQuotaUs = quota;
    }
    if (outPeriodUs != NULL) {
        *outPeriodUs = period;
    }
    *outCpuMilli = mcQuotaPeriodToMilli(quota, period);
    return true;
}

bool HelixMemoryControl_ParseCgroupV2CpuMax(const char *buf, size_t len,
                                            double *outCores) {
    if (outCores == NULL) {
        return false;
    }
    uint64_t quota = 0ULL;
    uint64_t period = 0ULL;
    uint32_t milli = 0U;
    if (!HelixMemoryControl_ParseCgroupV2CpuMaxMilli(buf, len, &quota, &period,
                                                     &milli)) {
        return false;
    }
    *outCores = (double)quota / (double)period;
    return true;
}

bool HelixMemoryControl_ParseCgroupV1CpuQuotaMilli(
    const char *quotaBuf, size_t quotaLen, const char *periodBuf,
    size_t periodLen, uint64_t *outQuotaUs, uint64_t *outPeriodUs,
    uint32_t *outCpuMilli) {
    if (quotaBuf == NULL || quotaLen == 0U || periodBuf == NULL ||
        periodLen == 0U || outCpuMilli == NULL) {
        return false;
    }
    size_t qPos = 0U;
    int64_t quota = 0;
    if (!mcParseI64Span(quotaBuf, quotaLen, &qPos, &quota)) {
        return false;
    }
    while (qPos < quotaLen && mcIsSpace(quotaBuf[qPos])) {
        qPos++;
    }
    if (qPos != quotaLen || quota <= 0) {
        return false; // -1 or <= 0 means unlimited/invalid
    }
    size_t pPos = 0U;
    uint64_t period = 0ULL;
    if (!mcParseU64Span(periodBuf, periodLen, &pPos, &period)) {
        return false;
    }
    while (pPos < periodLen && mcIsSpace(periodBuf[pPos])) {
        pPos++;
    }
    if (pPos != periodLen || period == 0ULL) {
        return false;
    }
    if (outQuotaUs != NULL) {
        *outQuotaUs = (uint64_t)quota;
    }
    if (outPeriodUs != NULL) {
        *outPeriodUs = period;
    }
    *outCpuMilli = mcQuotaPeriodToMilli((uint64_t)quota, period);
    return true;
}

bool HelixMemoryControl_ParseCgroupV1CpuQuota(const char *quotaBuf,
                                              size_t quotaLen,
                                              const char *periodBuf,
                                              size_t periodLen,
                                              double *outCores) {
    if (outCores == NULL) {
        return false;
    }
    uint64_t quota = 0ULL;
    uint64_t period = 0ULL;
    uint32_t milli = 0U;
    if (!HelixMemoryControl_ParseCgroupV1CpuQuotaMilli(
            quotaBuf, quotaLen, periodBuf, periodLen, &quota, &period,
            &milli)) {
        return false;
    }
    *outCores = (double)quota / (double)period;
    return true;
}

bool HelixMemoryControl_ParseCgroupCpuStatThrottledNs(
    const char *buf, size_t len, bool isV2, uint64_t *outThrottledNs) {
    if (buf == NULL || len == 0U || outThrottledNs == NULL) {
        return false;
    }
    const char *key = isV2 ? "throttled_usec " : "throttled_time ";
    const size_t keyLen = 15U; // both literals are 15 chars
    const char *p = buf;
    const char *end = buf + len;
    while (p < end) {
        const char *nl = mcFindNewline(p, end);
        size_t lLen = (nl != NULL) ? (size_t)(nl - p) : (size_t)(end - p);
        if (lLen > keyLen && mcBytesEq(p, key, keyLen)) {
            size_t pos = keyLen;
            uint64_t val = 0ULL;
            if (mcParseU64Span(p, lLen, &pos, &val)) {
                while (pos < lLen && mcIsSpace(p[pos])) {
                    pos++;
                }
                if (pos == lLen) {
                    if (isV2) {
                        *outThrottledNs = (val > (UINT64_MAX / 1000ULL))
                                              ? UINT64_MAX
                                              : (val * 1000ULL);
                    } else {
                        *outThrottledNs = val;
                    }
                    return true;
                }
            }
        }
        if (nl == NULL) {
            break;
        }
        p = nl + 1;
    }
    return false;
}

bool HelixMemoryControl_ParseLinuxProcStatSteal(const char *buf, size_t len,
                                                uint64_t *outStealTicks,
                                                uint64_t *outTotalTicks) {
    // Parse `/proc/stat` aggregate first line:
    //   cpu  user nice system idle iowait irq softirq steal [guest guest_nice]
    // Field index 7 is hypervisor CPU steal time in USER_HZ ticks.
    if (buf == NULL || len < 5U || outStealTicks == NULL ||
        outTotalTicks == NULL) {
        return false;
    }
    const char *nl = mcFindNewline(buf, buf + len);
    size_t lineLen = (nl != NULL) ? (size_t)(nl - buf) : len;
    if (lineLen < 5U || !mcBytesEq(buf, "cpu ", 4U)) {
        return false;
    }
    size_t pos = 4U;
    uint64_t total = 0ULL;
    uint64_t steal = 0ULL;
    for (int col = 0; col < 8; col++) {
        uint64_t v = 0ULL;
        if (!mcParseU64Span(buf, lineLen, &pos, &v)) {
            return false;
        }
        if (total > UINT64_MAX - v) {
            total = UINT64_MAX;
        } else {
            total += v;
        }
        if (col == 7) {
            steal = v;
        }
    }
    *outStealTicks = steal;
    *outTotalTicks = total;
    return true;
}

uint32_t HelixMemoryControl_ComputeQuotaCpuMilli(int affinityProcs,
                                                 uint32_t quotaCpuMilli,
                                                 bool hasQuota) {
    int n = affinityProcs;
    if (n < 1) {
        n = 1;
    }
    if (n > HELIX_MAX_GC_THREADS) {
        n = HELIX_MAX_GC_THREADS;
    }
    uint32_t affMilli = (uint32_t)n * HELIX_CPU_MILLI_PER_CORE;
    if (!hasQuota || quotaCpuMilli == 0U) {
        return affMilli;
    }
    uint32_t q = quotaCpuMilli;
    if (q < HELIX_CPU_MILLI_MIN) {
        q = HELIX_CPU_MILLI_MIN;
    } else if (q > HELIX_CPU_MILLI_MAX) {
        q = HELIX_CPU_MILLI_MAX;
    }
    return q < affMilli ? q : affMilli;
}

uint32_t HelixMemoryControl_ComputeWindowsJobCpuMilli(uint32_t cpuRate,
                                                      uint64_t totalSystemProcs,
                                                      int affinityProcs) {
    if (cpuRate == 0U || cpuRate > 10000U || totalSystemProcs == 0ULL) {
        return HelixMemoryControl_ComputeQuotaCpuMilli(affinityProcs, 0U,
                                                       false);
    }
    const uint64_t maxSafeProcs = UINT64_MAX / 10000ULL;
    uint64_t safeProcs =
        totalSystemProcs > maxSafeProcs ? maxSafeProcs : totalSystemProcs;
    uint64_t qMilli64 = ((uint64_t)cpuRate * safeProcs) / 10ULL;
    if (qMilli64 < (uint64_t)HELIX_CPU_MILLI_MIN) {
        qMilli64 = HELIX_CPU_MILLI_MIN;
    } else if (qMilli64 > (uint64_t)HELIX_CPU_MILLI_MAX) {
        qMilli64 = HELIX_CPU_MILLI_MAX;
    }
    return HelixMemoryControl_ComputeQuotaCpuMilli(affinityProcs,
                                                   (uint32_t)qMilli64, true);
}

uint64_t HelixMemoryControl_SelectTightestMemLimit(uint64_t maxLimitBytes,
                                                   bool hasMax,
                                                   uint64_t highLimitBytes,
                                                   bool hasHigh) {
    bool validMax = hasMax && maxLimitBytes > 0ULL;
    bool validHigh = hasHigh && highLimitBytes > 0ULL;
    if (validMax && validHigh) {
        return highLimitBytes < maxLimitBytes ? highLimitBytes : maxLimitBytes;
    }
    if (validMax) {
        return maxLimitBytes;
    }
    if (validHigh) {
        return highLimitBytes;
    }
    return 0ULL;
}

uint32_t HelixMemoryControl_ComputeDeltaPermille(uint64_t deltaNum,
                                                 uint64_t deltaDen,
                                                 uint32_t capPermille) {
    if (deltaNum == 0ULL || deltaDen == 0ULL || capPermille == 0U) {
        return 0U;
    }
    uint32_t cap = capPermille > 1000U ? 1000U : capPermille;
    if (deltaNum >= deltaDen) {
        return cap;
    }
    uint64_t pm;
    if (deltaNum <= (UINT64_MAX / 1000ULL)) {
        pm = (deltaNum * 1000ULL) / deltaDen;
    } else {
        uint64_t dDiv = deltaDen / 1000ULL;
        pm = dDiv > 0ULL ? (deltaNum / dDiv) : 1000ULL;
    }
    return pm > (uint64_t)cap ? cap : (uint32_t)pm;
}

// Parse a non-negative Linux PSI percentage token (`XX`, `XX.Y`, `XX.YY`, up to
// `100.00`) into integer permille [0..1000] without floating-point or heap
// allocation.
static bool mcParsePsiPercentToPermille(const char *buf, size_t len,
                                        size_t *ioPos, uint32_t *outPermille) {
    size_t pos = *ioPos;
    if (pos >= len || buf[pos] < '0' || buf[pos] > '9') {
        return false;
    }
    uint32_t whole = 0U;
    while (pos < len && buf[pos] >= '0' && buf[pos] <= '9') {
        uint32_t d = (uint32_t)(buf[pos] - '0');
        if (whole <= 1000U) {
            whole = whole * 10U + d;
        }
        pos++;
    }
    uint32_t frac1 = 0U;
    if (pos < len && buf[pos] == '.') {
        pos++;
        if (pos >= len || buf[pos] < '0' || buf[pos] > '9') {
            return false;
        }
        frac1 = (uint32_t)(buf[pos] - '0');
        pos++;
        while (pos < len && buf[pos] >= '0' && buf[pos] <= '9') {
            pos++;
        }
    }
    if (pos < len && !mcIsSpace(buf[pos])) {
        return false;
    }
    uint32_t pm = (whole >= 100U) ? 1000U : (whole * 10U + frac1);
    if (pm > 1000U) {
        pm = 1000U;
    }
    *ioPos = pos;
    *outPermille = pm;
    return true;
}

static bool mcParseLinuxPsiLine(const char *line, size_t lineLen,
                                uint32_t *outAvg10Pm, uint64_t *outTotalUs) {
    size_t pos = 0U;
    bool hasAvg10 = false;
    bool hasTotal = false;
    uint32_t avg10Pm = 0U;
    uint64_t totalUs = 0ULL;
    while (pos < lineLen) {
        while (pos < lineLen && mcIsSpace(line[pos])) {
            pos++;
        }
        if (pos >= lineLen) {
            break;
        }
        if (!hasAvg10 && pos + 6U < lineLen &&
            mcBytesEq(line + pos, "avg10=", 6U)) {
            pos += 6U;
            if (!mcParsePsiPercentToPermille(line, lineLen, &pos, &avg10Pm)) {
                return false;
            }
            hasAvg10 = true;
        } else if (!hasTotal && pos + 6U < lineLen &&
                   mcBytesEq(line + pos, "total=", 6U)) {
            pos += 6U;
            if (!mcParseU64Span(line, lineLen, &pos, &totalUs)) {
                return false;
            }
            hasTotal = true;
        } else {
            while (pos < lineLen && !mcIsSpace(line[pos])) {
                pos++;
            }
        }
    }
    if (!hasAvg10 || !hasTotal) {
        return false;
    }
    *outAvg10Pm = avg10Pm;
    *outTotalUs = totalUs;
    return true;
}

bool HelixMemoryControl_ParseLinuxPsi(const char *buf, size_t len,
                                      HelixLinuxPsiSample *outSample) {
    if (outSample == NULL) {
        return false;
    }
    memset(outSample, 0, sizeof(*outSample));
    if (buf == NULL || len == 0U) {
        return false;
    }
    const char *p = buf;
    const char *end = buf + len;
    while (p < end && !(outSample->hasSome && outSample->hasFull)) {
        const char *nl = mcFindNewline(p, end);
        size_t lLen = (nl != NULL) ? (size_t)(nl - p) : (size_t)(end - p);
        if (!outSample->hasSome && lLen > 5U && mcBytesEq(p, "some ", 5U)) {
            uint32_t avg10 = 0U;
            uint64_t totalUs = 0ULL;
            if (mcParseLinuxPsiLine(p + 5U, lLen - 5U, &avg10, &totalUs)) {
                outSample->someAvg10Permille = avg10;
                outSample->someTotalUs = totalUs;
                outSample->hasSome = true;
            }
        } else if (!outSample->hasFull && lLen > 5U &&
                   mcBytesEq(p, "full ", 5U)) {
            uint32_t avg10 = 0U;
            uint64_t totalUs = 0ULL;
            if (mcParseLinuxPsiLine(p + 5U, lLen - 5U, &avg10, &totalUs)) {
                outSample->fullAvg10Permille = avg10;
                outSample->fullTotalUs = totalUs;
                outSample->hasFull = true;
            }
        }
        if (nl == NULL) {
            break;
        }
        p = nl + 1;
    }
    return outSample->hasSome;
}

uint32_t
HelixMemoryControl_ComputeCpuPsiPenaltyPermille(uint32_t cpuPsiSomePermille) {
    if (cpuPsiSomePermille <= HELIX_CPU_PSI_DEADBAND_PERMILLE) {
        return 0U;
    }
    uint32_t pen = cpuPsiSomePermille - HELIX_CPU_PSI_DEADBAND_PERMILLE;
    if (pen > HELIX_OVERSUB_MAX_PENALTY_PERMILLE) {
        pen = HELIX_OVERSUB_MAX_PENALTY_PERMILLE;
    }
    return pen;
}

uint32_t
HelixMemoryControl_ApplyMemoryPsiToFreePermille(uint32_t rawFreeMemPermille,
                                                uint32_t memPsiSomePermille,
                                                uint32_t memPsiFullPermille) {
    uint32_t eff = rawFreeMemPermille > 1000U ? 1000U : rawFreeMemPermille;
    if (memPsiFullPermille >= HELIX_MEM_PSI_CRIT_FULL_PERMILLE) {
        return 0U;
    }
    if (memPsiFullPermille >= HELIX_MEM_PSI_HIGH_FULL_PERMILLE ||
        memPsiSomePermille >= HELIX_MEM_PSI_HIGH_SOME_PERMILLE) {
        if (eff > HELIX_MEM_PSI_HIGH_FREE_CAP_PERMILLE) {
            eff = HELIX_MEM_PSI_HIGH_FREE_CAP_PERMILLE;
        }
        return eff;
    }
    if (memPsiSomePermille >= HELIX_MEM_PSI_WARN_SOME_PERMILLE) {
        if (eff > HELIX_MEM_PSI_WARN_FREE_CAP_PERMILLE) {
            eff = HELIX_MEM_PSI_WARN_FREE_CAP_PERMILLE;
        }
        return eff;
    }
    return eff;
}

bool HelixMemoryControl_ShouldSuppressThpCollapseForPsi(
    uint32_t memPsiSomePermille, uint32_t memPsiFullPermille) {
    return (memPsiSomePermille >= HELIX_MEM_PSI_THP_SUPPRESS_SOME_PERMILLE) ||
           (memPsiFullPermille >= HELIX_MEM_PSI_THP_SUPPRESS_FULL_PERMILLE);
}

void HelixMemoryControl_UpdateCpuPsiSampleLocked(
    HelixMemoryController *mc, const HelixLinuxPsiSample *sample,
    uint64_t nowNs) {
    if (mc == NULL || sample == NULL || !sample->hasSome) {
        return;
    }
    uint32_t avg10 =
        sample->someAvg10Permille > 1000U ? 1000U : sample->someAvg10Permille;
    if (mc->hasPrevCpuPsiSample && nowNs > mc->prevCpuPsiWallNs) {
        uint64_t dWallUs = (nowNs - mc->prevCpuPsiWallNs) / 1000ULL;
        uint64_t dSomeUs = sample->someTotalUs >= mc->prevCpuPsiSomeUs
                               ? (sample->someTotalUs - mc->prevCpuPsiSomeUs)
                               : 0ULL;
        if (dWallUs > 0ULL) {
            uint32_t instPm = HelixMemoryControl_ComputeDeltaPermille(
                dSomeUs, dWallUs, 1000U);
            uint32_t prevPm = atomic_load_explicit(&mc->cpuPsiSomePermille,
                                                   memory_order_relaxed);
            uint32_t nextPm = instPm > prevPm ? ((prevPm + instPm + 1U) >> 1)
                                              : ((prevPm * 3U + instPm) >> 2);
            atomic_store_explicit(&mc->cpuPsiSomePermille, nextPm,
                                  memory_order_relaxed);
        }
    } else if (!mc->hasPrevCpuPsiSample) {
        atomic_store_explicit(&mc->cpuPsiSomePermille, avg10,
                              memory_order_relaxed);
    }
    mc->prevCpuPsiSomeUs = sample->someTotalUs;
    mc->prevCpuPsiWallNs = nowNs;
    mc->hasPrevCpuPsiSample = true;
}

void HelixMemoryControl_UpdateMemPsiSampleLocked(
    HelixMemoryController *mc, const HelixLinuxPsiSample *sample,
    uint64_t nowNs) {
    if (mc == NULL || sample == NULL || !sample->hasSome) {
        return;
    }
    uint32_t someAvg10 =
        sample->someAvg10Permille > 1000U ? 1000U : sample->someAvg10Permille;
    uint32_t fullAvg10 = sample->hasFull ? (sample->fullAvg10Permille > 1000U
                                                ? 1000U
                                                : sample->fullAvg10Permille)
                                         : 0U;
    uint32_t nextSome = someAvg10;
    uint32_t nextFull = fullAvg10;
    if (mc->hasPrevMemPsiSample && nowNs > mc->prevMemPsiWallNs) {
        uint64_t dWallUs = (nowNs - mc->prevMemPsiWallNs) / 1000ULL;
        if (dWallUs > 0ULL) {
            uint64_t dSomeUs =
                sample->someTotalUs >= mc->prevMemPsiSomeUs
                    ? (sample->someTotalUs - mc->prevMemPsiSomeUs)
                    : 0ULL;
            uint32_t instSome = HelixMemoryControl_ComputeDeltaPermille(
                dSomeUs, dWallUs, 1000U);
            uint32_t prevSome = atomic_load_explicit(&mc->memPsiSomePermille,
                                                     memory_order_relaxed);
            uint32_t ewmaSome = instSome > prevSome
                                    ? ((prevSome + instSome + 1U) >> 1)
                                    : ((prevSome * 3U + instSome) >> 2);
            nextSome = ewmaSome > someAvg10 ? ewmaSome : someAvg10;

            if (sample->hasFull) {
                uint64_t dFullUs =
                    sample->fullTotalUs >= mc->prevMemPsiFullUs
                        ? (sample->fullTotalUs - mc->prevMemPsiFullUs)
                        : 0ULL;
                uint32_t instFull = HelixMemoryControl_ComputeDeltaPermille(
                    dFullUs, dWallUs, 1000U);
                uint32_t prevFull = atomic_load_explicit(
                    &mc->memPsiFullPermille, memory_order_relaxed);
                uint32_t ewmaFull = instFull > prevFull
                                        ? ((prevFull + instFull + 1U) >> 1)
                                        : ((prevFull * 3U + instFull) >> 2);
                nextFull = ewmaFull > fullAvg10 ? ewmaFull : fullAvg10;
            }
        }
    }
    atomic_store_explicit(&mc->memPsiSomePermille, nextSome,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->memPsiFullPermille, nextFull,
                          memory_order_relaxed);
    mc->prevMemPsiSomeUs = sample->someTotalUs;
    mc->prevMemPsiFullUs = sample->hasFull ? sample->fullTotalUs : 0ULL;
    mc->prevMemPsiWallNs = nowNs;
    mc->hasPrevMemPsiSample = true;
}

static uint64_t mcComputeContainerHeapLimit64(uint64_t hostMemCapBytes,
                                              uint64_t maxRepresentableBytes,
                                              uint64_t cgroupMemLimitBytes,
                                              bool hasCgroupLimit) {
    uint64_t hostClamped = hostMemCapBytes > maxRepresentableBytes
                               ? maxRepresentableBytes
                               : hostMemCapBytes;
    if (!hasCgroupLimit || cgroupMemLimitBytes == 0ULL) {
        return hostClamped;
    }
    // Only fast-return `hostClamped` when `hostClamped` is strictly below the
    // address-space ceiling; when `hostClamped == maxRepresentableBytes` (e.g.
    // 32-bit `getMemorySize()` saturated to `UINT32_MAX` on a >= 4 GiB host),
    // compute `cgroupMemLimitBytes - reserve` first so a 4.0 GiB ILP32
    // container still deducts its 15% reserve (~3.4 GiB) while >= 4.71 GiB
    // containers clamp cleanly to `maxRepresentableBytes`.
    if (hostClamped > 0ULL && hostClamped < maxRepresentableBytes &&
        cgroupMemLimitBytes >= hostClamped) {
        return hostClamped;
    }
    // Reserve max(15%, 256 MiB) for Helix side tables (~6.25%) + OS/stacks on
    // >= 1 GiB containers; on sub-1 GiB containers reserve 25% so small
    // 128-512 MiB containers retain usable heap capacity without OOM-kill.
    uint64_t reserve;
    if (cgroupMemLimitBytes >= ((uint64_t)1ULL << 30)) {
        uint64_t reserve15 = (cgroupMemLimitBytes / 100ULL) * 15ULL +
                             ((cgroupMemLimitBytes % 100ULL) * 15ULL) / 100ULL;
        const uint64_t minRes = (uint64_t)256ULL << 20;
        reserve = reserve15 > minRes ? reserve15 : minRes;
    } else {
        reserve = cgroupMemLimitBytes >> 2;
    }
    uint64_t limit = cgroupMemLimitBytes - reserve;
    uint64_t minFloor = cgroupMemLimitBytes < (uint64_t)HELIX_MIN_HEAP_SIZE
                            ? cgroupMemLimitBytes
                            : (uint64_t)HELIX_MIN_HEAP_SIZE;
    if (limit < minFloor) {
        limit = minFloor;
    }
    if (hostClamped > 0ULL && limit > hostClamped) {
        limit = hostClamped;
    }
    if (limit > maxRepresentableBytes) {
        limit = maxRepresentableBytes;
    }
    return limit;
}

size_t HelixMemoryControl_ComputeContainerHeapLimit(
    size_t hostMemBytes, uint64_t cgroupMemLimitBytes, bool hasCgroupLimit) {
    return (size_t)mcComputeContainerHeapLimit64(
        (uint64_t)hostMemBytes, (uint64_t)SIZE_MAX, cgroupMemLimitBytes,
        hasCgroupLimit);
}

uint32_t
HelixMemoryControl_ComputeContainerHeapLimit32(uint32_t hostMemBytes32,
                                               uint64_t cgroupMemLimitBytes,
                                               bool hasCgroupLimit) {
    return (uint32_t)mcComputeContainerHeapLimit64(
        (uint64_t)hostMemBytes32, (uint64_t)UINT32_MAX, cgroupMemLimitBytes,
        hasCgroupLimit);
}

int HelixMemoryControl_ClampThreadsToCpuQuota(int affinityProcs,
                                              double cpuQuotaCores,
                                              bool hasQuota) {
    int n = affinityProcs;
    if (n < 1) {
        n = 1;
    }
    if (n > HELIX_MAX_GC_THREADS) {
        n = HELIX_MAX_GC_THREADS;
    }
    if (!hasQuota || !(cpuQuotaCores > 0.0)) {
        return n;
    }
    if (cpuQuotaCores >= (double)n) {
        return n;
    }
    int q = (int)cpuQuotaCores;
    if ((double)q < cpuQuotaCores && q < n) {
        q++;
    }
    if (q < 1) {
        q = 1;
    }
    return q < n ? q : n;
}

uint32_t
HelixMemoryControl_ComputeNextSoftMaxRegions(const HelixSoftMaxInput *in) {
    if (in == NULL || in->maxRegions == 0U || in->regionSize == 0U) {
        return 1U;
    }
    uint32_t minR = in->minRegions > 0U ? in->minRegions : 1U;
    if (minR > in->maxRegions) {
        minR = in->maxRegions;
    }
    uint32_t ceiling =
        in->softMaxCeiling > 0U ? in->softMaxCeiling : in->maxRegions;
    if (ceiling > in->maxRegions) {
        ceiling = in->maxRegions;
    }
    if (ceiling < minR) {
        ceiling = minR;
    }
    uint32_t cur = in->curSoftMax;
    if (cur < minR) {
        cur = minR;
    }
    if (cur > ceiling) {
        cur = ceiling;
    }
    uint32_t targetPm = in->targetIntensityPermille > 0U
                            ? in->targetIntensityPermille
                            : (HELIX_DEFAULT_GC_INTENSITY_PCT * 10U);
    if (targetPm > 1000U) {
        targetPm = 1000U;
    }
    uint32_t usedR =
        in->usedRegions > in->committed ? in->committed : in->usedRegions;

    // 1. Good-Neighbor host/cgroup memory pressure (< 12% free RAM): back off
    //    softMaxRegions by -12.5% down to live working set + 25% headroom.
    if (in->freeHostMemPermille < HELIX_GOOD_NEIGHBOR_FREE_PERMILLE) {
        uint64_t liveFloor64 = (uint64_t)usedR + ((uint64_t)usedR >> 2) + 4ULL;
        uint32_t liveFloor =
            liveFloor64 > (uint64_t)ceiling ? ceiling : (uint32_t)liveFloor64;
        if (liveFloor < minR) {
            liveFloor = minR;
        }
        if (cur <= liveFloor) {
            return cur;
        }
        uint32_t dec = cur >> 3;
        if (dec < 2U) {
            dec = 2U;
        }
        uint32_t next = (cur > dec) ? (cur - dec) : liveFloor;
        if (next < liveFloor) {
            next = liveFloor;
        }
        return next > ceiling ? ceiling : next;
    }

    // 2. Idle decay tick: gently decay -10% down toward 1.5x used + 8 regions.
    if (in->isIdleTick != 0U) {
        uint64_t idleFloor64 = (uint64_t)usedR + ((uint64_t)usedR >> 1) + 8ULL;
        uint32_t idleFloor =
            idleFloor64 > (uint64_t)ceiling ? ceiling : (uint32_t)idleFloor64;
        if (idleFloor < minR) {
            idleFloor = minR;
        }
        if (cur <= idleFloor) {
            return cur;
        }
        uint32_t dec = cur / 10U;
        if (dec < 1U) {
            dec = 1U;
        }
        uint32_t next = (cur > dec) ? (cur - dec) : idleFloor;
        if (next < idleFloor) {
            next = idleFloor;
        }
        return next > ceiling ? ceiling : next;
    }

    uint64_t committedBytes =
        (uint64_t)in->committed * (uint64_t)in->regionSize;
    uint32_t base = in->committed > cur ? in->committed : cur;
    if (base > ceiling) {
        base = ceiling;
    }
    uint32_t peakUsed =
        in->peakUsedRegions > usedR ? in->peakUsedRegions : usedR;
    if (peakUsed > in->committed) {
        peakUsed = in->committed;
    }
    // Never expand softMaxRegions when < 37.5% of committed regions were even
    // utilized before collection (prevents spurious bloat from manual/idle
    // collections on mostly-empty heaps while permitting real Young/Old cycles
    // that trigger at >= 50% occupancy).
    bool meaningfulUtil =
        ((uint64_t)peakUsed * 8ULL >= (uint64_t)in->committed * 3ULL);

    // 3. GC CPU intensity exceeds target: expand softMaxRegions logarithmically
    //    during startup bursts (32M -> 64M -> 128M -> 256M) or +25..33% in
    //    steady state.
    if (meaningfulUtil && in->gcIntensityPermille > targetPm) {
        uint64_t next64;
        if (in->committed < ceiling &&
            committedBytes < (uint64_t)HELIX_STARTUP_BURST_CAP_BYTES) {
            if (committedBytes < (uint64_t)HELIX_STARTUP_BURST_DOUBLE_BYTES) {
                next64 = (uint64_t)base * 2ULL;
            } else {
                next64 = (uint64_t)base + ((uint64_t)base >> 1);
            }
        } else {
            uint64_t step = (in->gcIntensityPermille >= targetPm * 2U)
                                ? ((uint64_t)base / 3ULL)
                                : ((uint64_t)base >> 2);
            if (step < 4ULL) {
                step = 4ULL;
            }
            next64 = (uint64_t)base + step;
        }
        if (next64 > (uint64_t)ceiling) {
            next64 = (uint64_t)ceiling;
        }
        uint32_t next = (uint32_t)next64;
        return next < minR ? minR : next;
    }

    // 4. High-velocity startup burst with meaningful survival (>= 10%): smooth
    //    logarithmic expansion so CLI/batch workloads (e.g. sjsonnet) avoid
    //    repeated tiny Young cycles while pure-garbage 0%-survival loops stay
    //    compact when GC CPU intensity is already below target.
    if (meaningfulUtil && in->isOldGc == 0U && in->committed < ceiling &&
        in->youngSurvivalPermille >= 100U &&
        in->youngAllocRateBps >= HELIX_STARTUP_BURST_VELOCITY_BPS) {
        uint64_t burstCapBytes =
            (in->youngAllocRateBps >= HELIX_STARTUP_BURST_FAST_BPS &&
             in->youngSurvivalPermille >= 150U)
                ? (uint64_t)HELIX_STARTUP_BURST_CAP_BYTES
                : (uint64_t)HELIX_STARTUP_BURST_DOUBLE_BYTES;
        if (committedBytes < burstCapBytes) {
            uint64_t capR64 = burstCapBytes / (uint64_t)in->regionSize;
            uint32_t capR =
                capR64 > (uint64_t)ceiling ? ceiling : (uint32_t)capR64;
            uint64_t next64 = (uint64_t)base * 2ULL;
            if (next64 > (uint64_t)capR) {
                next64 = (uint64_t)capR;
            }
            uint32_t next = (uint32_t)next64;
            if (next > cur) {
                return next < minR ? minR : next;
            }
        }
    }

    // 5. Low-GC Old completion: gently decay excess softMaxRegions by -10%.
    if (in->isOldGc != 0U && in->gcIntensityPermille < (targetPm >> 1)) {
        uint64_t floor64 = (uint64_t)usedR * 2ULL + 8ULL;
        uint32_t lowFloor =
            floor64 > (uint64_t)ceiling ? ceiling : (uint32_t)floor64;
        if (lowFloor < minR) {
            lowFloor = minR;
        }
        if (cur > lowFloor) {
            uint32_t dec = cur / 10U;
            if (dec < 1U) {
                dec = 1U;
            }
            uint32_t next = (cur > dec) ? (cur - dec) : lowFloor;
            if (next < lowFloor) {
                next = lowFloor;
            }
            return next > ceiling ? ceiling : next;
        }
    }

    return cur;
}

uint32_t HelixMemoryControl_ComputeGrowRegions(const HelixGrowInput *in) {
    if (in == NULL || in->curCommitted >= in->maxRegions ||
        in->regionSize == 0U) {
        return 0U;
    }
    uint32_t cur = in->curCommitted;
    uint32_t growable = in->maxRegions - cur;
    uint32_t ceiling =
        in->softMaxCeiling > 0U ? in->softMaxCeiling : in->maxRegions;
    if (ceiling > in->maxRegions) {
        ceiling = in->maxRegions;
    }
    uint32_t softMax = in->softMaxRegions > 0U ? in->softMaxRegions : cur;
    if (softMax > ceiling) {
        softMax = ceiling;
    }

    // Bound any single non-Humongous growth jump to max(cur, 256 MiB) so an
    // unexpected burst cannot over-commit gigabytes in one step; cap runtime
    // post-startup +50% burst steps strictly at 256 MiB (`burstCapStep`).
    uint64_t capStepR64 =
        (uint64_t)HELIX_STARTUP_BURST_CAP_BYTES / (uint64_t)in->regionSize;
    uint32_t burstCapStep =
        capStepR64 > (uint64_t)UINT32_MAX ? UINT32_MAX : (uint32_t)capStepR64;
    if (burstCapStep < 4U) {
        burstCapStep = 4U;
    }
    uint32_t maxStep = burstCapStep;
    if (maxStep < cur) {
        maxStep = cur;
    }

    uint64_t curBytes64 =
        ((uint64_t)cur <= (UINT64_MAX / (uint64_t)in->regionSize))
            ? ((uint64_t)cur * (uint64_t)in->regionSize)
            : UINT64_MAX;
    uint64_t relBurstThreshBps =
        (curBytes64 <= (UINT64_MAX / 2ULL)) ? (curBytes64 * 2ULL) : UINT64_MAX;
    if (relBurstThreshBps < HELIX_RUNTIME_BURST_FLOOR_BPS) {
        relBurstThreshBps = HELIX_RUNTIME_BURST_FLOOR_BPS;
    } else if (relBurstThreshBps > HELIX_RUNTIME_BURST_CEIL_BPS) {
        relBurstThreshBps = HELIX_RUNTIME_BURST_CEIL_BPS;
    }

    uint32_t growBy;
    if (in->epsilonMode != 0U) {
        // Epsilon mode: clean 2x doubling up to maxRegions with zero GC.
        growBy = cur >= 4U ? cur : 4U;
    } else if (cur < softMax) {
        growBy = softMax - cur;
    } else if (cur < ceiling &&
               in->freeHostMemPermille >= HELIX_GOOD_NEIGHBOR_FREE_PERMILLE &&
               curBytes64 < (uint64_t)HELIX_STARTUP_BURST_DOUBLE_BYTES &&
               (in->youngAllocRateBps >= HELIX_STARTUP_BURST_VELOCITY_BPS ||
                in->youngGcCount <= 2ULL)) {
        // Logarithmic startup burst doubling (32M -> 64M -> 128M) when the
        // initial free list drains rapidly under startup pressure.
        growBy = cur >= 4U ? cur : 4U;
        if (growBy > ceiling - cur) {
            growBy = ceiling - cur;
        }
    } else if (cur < ceiling &&
               in->freeHostMemPermille >= HELIX_GOOD_NEIGHBOR_FREE_PERMILLE &&
               in->youngAllocRateBps >= relBurstThreshBps) {
        // Scale-invariant square-wave pulse fast-attack: +50% up to 1 GiB
        // heaps, and steady +25% plus an extra burst bonus capped at 256 MiB on
        // larger heaps (monotonically >= steady +25% at every heap scale).
        uint32_t steadyQuarter = (cur >> 2) >= 4U ? (cur >> 2) : 4U;
        uint32_t burstBonus =
            steadyQuarter > burstCapStep ? burstCapStep : steadyQuarter;
        growBy = steadyQuarter + burstBonus;
        if (growBy > ceiling - cur) {
            growBy = ceiling - cur;
        }
    } else {
        // Steady-state or post-softMax emergency growth: gentle +25%.
        growBy = cur >> 2;
        if (growBy < 4U) {
            growBy = 4U;
        }
        if (cur < ceiling && growBy > ceiling - cur) {
            growBy = ceiling - cur;
        }
    }

    if (growBy > maxStep) {
        growBy = maxStep;
    }
    if (growBy > growable) {
        growBy = growable;
    }
    if (growBy == 0U && growable > 0U) {
        growBy = 1U;
    }
    return growBy;
}

uint32_t HelixMemoryControl_ComputeOldHeadroomTargetRegions(
    uint32_t survivingOldR, size_t regionSize, double oldTriggerRatio,
    uint32_t softMaxCeiling, uint32_t maxRegions) {
    if (survivingOldR == 0U || regionSize == 0U || maxRegions == 0U) {
        return 0U;
    }
    double denom = oldTriggerRatio * 0.60;
    if (!(denom >= 0.25)) {
        denom = 0.25;
    }
    if (denom > 0.80) {
        denom = 0.80;
    }
    double baseMult = 1.0 / denom; // ~2.564x at default oldTriggerRatio=0.65
    if (baseMult < 1.50) {
        baseMult = 1.50;
    }
    // Smoothly converge post-Old-GC headroom multiplier from 2.56x (<= 4 GiB
    // live set) down to 1.50x (>= 16 GiB live set) so 32-128 GiB servers do
    // not over-reserve tens of gigabytes of idle headroom.
    const uint64_t lowBytes = (uint64_t)4ULL << 30;
    const uint64_t highBytes = (uint64_t)16ULL << 30;
    uint64_t liveBytes =
        ((uint64_t)survivingOldR > (UINT64_MAX / (uint64_t)regionSize))
            ? UINT64_MAX
            : ((uint64_t)survivingOldR * (uint64_t)regionSize);
    double effMult = baseMult;
    if (liveBytes >= highBytes) {
        effMult = 1.50;
    } else if (liveBytes > lowBytes && baseMult > 1.50) {
        double frac =
            (double)(liveBytes - lowBytes) / (double)(highBytes - lowBytes);
        effMult = baseMult - frac * (baseMult - 1.50);
    }

    double rawDesired = (double)survivingOldR * effMult + 4.0;
    uint32_t limit = (softMaxCeiling > 0U && softMaxCeiling < maxRegions)
                         ? softMaxCeiling
                         : maxRegions;
    if (!(rawDesired > 0.0)) {
        return 0U;
    }
    if (rawDesired >= (double)limit) {
        return limit;
    }
    return (uint32_t)rawDesired;
}

uint32_t HelixMemoryControl_ComputeEffectiveMaxYoungRegions(
    size_t heapMaxBytes, size_t regionSize, uint32_t regionShift,
    size_t explicitMaxYoungBytes, uint64_t estimatedYoungGcNs,
    uint32_t youngSurvivalPermille, uint32_t softMaxRegions) {
    if (regionSize == 0U || regionShift >= 63U) {
        return UINT32_MAX;
    }
    uint64_t capBytes;
    if (explicitMaxYoungBytes > 0U) {
        capBytes = (uint64_t)explicitMaxYoungBytes;
    } else {
        uint64_t heapMax64 = (uint64_t)heapMaxBytes;
        capBytes = (heapMax64 > ((uint64_t)32ULL << 30))
                       ? ((uint64_t)8ULL << 30)
                       : ((heapMax64 > ((uint64_t)16ULL << 30))
                              ? ((uint64_t)4ULL << 30)
                              : ((uint64_t)2ULL << 30));
        // Evac-time-bounded nursery tightening on >= 4 GiB heaps when recent
        // concurrent Young GC duration exceeds 150 ms under >= 15% survival:
        // tighten cap toward 150 ms copy budget so big nursery cycles never
        // stretch to 500-800 ms, while adapting the floor to small softMax.
        if (heapMax64 >= ((uint64_t)4ULL << 30) &&
            estimatedYoungGcNs > HELIX_NURSERY_TARGET_EVAC_NS &&
            youngSurvivalPermille >= 150U) {
            double scale = (double)HELIX_NURSERY_TARGET_EVAC_NS /
                           (double)estimatedYoungGcNs;
            if (scale < 0.125) {
                scale = 0.125;
            }
            uint64_t tightened = (uint64_t)((double)capBytes * scale);
            uint64_t minFloor = (uint64_t)256ULL << 20;
            if (softMaxRegions > 0U) {
                uint64_t eighthSoft =
                    ((uint64_t)softMaxRegions >> 3) * (uint64_t)regionSize;
                uint64_t maxFloor = (uint64_t)512ULL << 20;
                uint64_t tinyFloor = (uint64_t)64ULL << 20;
                if (eighthSoft > maxFloor) {
                    minFloor = maxFloor;
                } else if (eighthSoft < tinyFloor) {
                    minFloor = tinyFloor;
                } else {
                    minFloor = eighthSoft;
                }
                if (minFloor >= capBytes) {
                    minFloor = capBytes >> 1;
                }
            }
            if (tightened < minFloor) {
                tightened = minFloor;
            }
            if (tightened < capBytes) {
                capBytes = tightened;
            }
        }
    }
    uint64_t capR64 = capBytes >> regionShift;
    if (capR64 < 8ULL) {
        capR64 = 8ULL;
    }
    if (capR64 > (uint64_t)UINT32_MAX) {
        return UINT32_MAX;
    }
    return (uint32_t)capR64;
}

bool HelixMemoryControl_ShouldBypassMuzzyPure(int muzzyDecayMode,
                                              bool hasActiveCgroupLimit,
                                              uint32_t freeMemPermille) {
    if (muzzyDecayMode == 0) {
        return true;
    }
    if (muzzyDecayMode > 0) {
        return false;
    }
    if (freeMemPermille < HELIX_MUZZY_BYPASS_HOST_FREE_PERMILLE) {
        return true;
    }
    if (hasActiveCgroupLimit &&
        freeMemPermille < HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE) {
        return true;
    }
    return false;
}

bool HelixMemoryControl_ShouldBypassMuzzyStage(uint32_t freeHostMemPermille,
                                               bool hasCgroupMemLimit) {
    return HelixMemoryControl_ShouldBypassMuzzyPure(-1, hasCgroupMemLimit,
                                                    freeHostMemPermille);
}

#ifndef HELIX_MEMORY_CONTROL_PURE_ONLY

#include "HelixHeapInternal.h"
#include "HelixSynchronizer.h"
#include "shared/Log.h"
#include "shared/MemoryInfo.h"
#include "shared/Parsing.h"
#include "shared/Time.h"
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#if !defined(_WIN32_WINNT) || (_WIN32_WINNT < 0x0601)
#undef _WIN32_WINNT
#define _WIN32_WINNT 0x0601
#endif
#ifndef PSAPI_VERSION
#define PSAPI_VERSION 2
#endif
#include <windows.h>
#include <psapi.h>
#else
#include <fcntl.h>
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
#include <sys/mman.h>
#endif
#ifdef __linux__
#include <sys/stat.h>
#endif
#include <time.h>
#include <unistd.h>
#endif

#ifdef __APPLE__
#include <sys/sysctl.h>
#endif

// =============================================================================
// Platform Thread CPU Clock & Host/Cgroup Memory / CPU Quota Probing
// =============================================================================
uint64_t HelixMemoryControl_ThreadCpuTimeNs(void) {
#if defined(_WIN32)
    FILETIME createT, exitT, kernelT, userT;
    if (GetThreadTimes(GetCurrentThread(), &createT, &exitT, &kernelT,
                       &userT)) {
        uint64_t k = ((uint64_t)kernelT.dwHighDateTime << 32) |
                     (uint64_t)kernelT.dwLowDateTime;
        uint64_t u = ((uint64_t)userT.dwHighDateTime << 32) |
                     (uint64_t)userT.dwLowDateTime;
        return (k + u) * 100ULL;
    }
    return 0ULL;
#elif defined(CLOCK_THREAD_CPUTIME_ID)
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0) {
        return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
    }
    return 0ULL;
#else
    return 0ULL;
#endif
}

static void mcAcquireCpuProbeGuard(HelixMemoryController *mc) {
    uint32_t spins = 0U;
    while (atomic_exchange_explicit(&mc->cpuOversubBusy, true,
                                    memory_order_acq_rel)) {
        if (++spins < 64U) {
            Helix_CpuPause();
        } else {
            Helix_MicroYield();
        }
    }
}

static void mcReleaseCpuProbeGuard(HelixMemoryController *mc) {
    atomic_store_explicit(&mc->cpuOversubBusy, false, memory_order_release);
}

static void mcAcquireMemProbeGuard(HelixMemoryController *mc) {
    uint32_t spins = 0U;
    while (atomic_exchange_explicit(&mc->memProbeBusy, true,
                                    memory_order_acq_rel)) {
        if (++spins < 64U) {
            Helix_CpuPause();
        } else {
            Helix_MicroYield();
        }
    }
}

static void mcReleaseMemProbeGuard(HelixMemoryController *mc) {
    atomic_store_explicit(&mc->memProbeBusy, false, memory_order_release);
}

#if (defined(__linux__) || defined(_WIN32)) &&                                 \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static uint64_t mcGetHostTotalMemBytes64(void) {
#if defined(_WIN32)
    MEMORYSTATUSEX st;
    st.dwLength = sizeof(st);
    if (GlobalMemoryStatusEx(&st) && st.ullTotalPhys > 0ULL) {
        return (uint64_t)st.ullTotalPhys;
    }
    return (uint64_t)getMemorySize();
#elif defined(_SC_PHYS_PAGES) && defined(_SC_PAGESIZE)
    long pages = sysconf(_SC_PHYS_PAGES);
    long pageSz = sysconf(_SC_PAGESIZE);
    if (pages > 0L && pageSz > 0L) {
        return (uint64_t)pages * (uint64_t)pageSz;
    }
    return (uint64_t)getMemorySize();
#else
    return (uint64_t)getMemorySize();
#endif
}
#endif

#if defined(__linux__) || defined(_WIN32)
static void mcApplyDynamicContainerSoftMax(HelixHeap *heap, uint64_t newLim) {
    if (heap == NULL || heap->regionSize == 0U || heap->maxRegions == 0U) {
        return;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    if (HelixMemoryControl_IsSoftMaxExplicit(mc)) {
        return;
    }
    size_t dynBytes = (newLim > 0ULL)
                          ? HelixMemoryControl_ComputeContainerHeapLimit(
                                SIZE_MAX, newLim, true)
                          : heap->maxHeapSize;
    if (dynBytes < heap->minHeapSize) {
        dynBytes = heap->minHeapSize;
    }
    if (dynBytes > heap->maxHeapSize) {
        dynBytes = heap->maxHeapSize;
    }
    uint32_t minR = (uint32_t)(heap->minHeapSize >> heap->regionShift);
    if (minR < 1U) {
        minR = 1U;
    }
    size_t dynR64 = dynBytes >> heap->regionShift;
    if (dynR64 < (size_t)minR) {
        dynR64 = (size_t)minR;
    }
    if (dynR64 > (size_t)heap->maxRegions) {
        dynR64 = (size_t)heap->maxRegions;
    }
    uint32_t dynCeilR = (uint32_t)dynR64;
    if (HelixMemoryControl_IsSoftMaxExplicit(mc)) {
        return;
    }
    atomic_store_explicit(&mc->softMaxCeilingRegions, dynCeilR,
                          memory_order_release);
    uint32_t cur =
        atomic_load_explicit(&mc->softMaxRegions, memory_order_acquire);
    while (cur > dynCeilR) {
        if (atomic_compare_exchange_weak_explicit(
                &mc->softMaxRegions, &cur, dynCeilR, memory_order_acq_rel,
                memory_order_acquire)) {
            break;
        }
    }
}
#endif

#ifdef _WIN32
#ifdef JOB_OBJECT_CPU_RATE_CONTROL_ENABLE
static int mcPopcountU64(uint64_t v) {
    int cnt = 0;
    while (v != 0ULL) {
        v &= (v - 1ULL);
        cnt++;
    }
    return cnt;
}

static int mcWindowsEffectiveAffinityCap(int affinityProcs) {
    int cap = affinityProcs > 0 ? affinityProcs : 1;
    DWORD_PTR procMask = 0U;
    DWORD_PTR sysMask = 0U;
    if (GetProcessAffinityMask(GetCurrentProcess(), &procMask, &sysMask) &&
        procMask != 0U && sysMask != 0U && procMask != sysMask) {
        int maskProcs = mcPopcountU64((uint64_t)procMask);
        if (maskProcs > 0 && maskProcs < cap) {
            cap = maskProcs;
        }
    }
    JOBOBJECT_BASIC_LIMIT_INFORMATION basicInfo;
    memset(&basicInfo, 0, sizeof(basicInfo));
    if (QueryInformationJobObject(NULL, JobObjectBasicLimitInformation,
                                  &basicInfo, (DWORD)sizeof(basicInfo), NULL) &&
        (basicInfo.LimitFlags & JOB_OBJECT_LIMIT_AFFINITY) != 0U &&
        basicInfo.Affinity != 0U) {
        int jobProcs = mcPopcountU64((uint64_t)basicInfo.Affinity);
        if (jobProcs > 0 && jobProcs < cap) {
            cap = jobProcs;
        }
    }
    return cap > 0 ? cap : 1;
}
#endif

static bool mcProbeWindowsJobMemLimit(uint64_t *outLimitBytes) {
    if (outLimitBytes == NULL) {
        return false;
    }
    JOBOBJECT_EXTENDED_LIMIT_INFORMATION extInfo;
    memset(&extInfo, 0, sizeof(extInfo));
    if (!QueryInformationJobObject(NULL, JobObjectExtendedLimitInformation,
                                   &extInfo, (DWORD)sizeof(extInfo), NULL)) {
        return false;
    }
    DWORD flags = extInfo.BasicLimitInformation.LimitFlags;
    bool hasJob = (flags & JOB_OBJECT_LIMIT_JOB_MEMORY) != 0U &&
                  extInfo.JobMemoryLimit > 0U;
    bool hasProc = (flags & JOB_OBJECT_LIMIT_PROCESS_MEMORY) != 0U &&
                   extInfo.ProcessMemoryLimit > 0U;
    uint64_t lim = HelixMemoryControl_SelectTightestMemLimit(
        hasJob ? (uint64_t)extInfo.JobMemoryLimit : 0ULL, hasJob,
        hasProc ? (uint64_t)extInfo.ProcessMemoryLimit : 0ULL, hasProc);
    if (lim == 0ULL) {
        return false;
    }
    *outLimitBytes = lim;
    return true;
}
#endif // _WIN32

#ifdef __linux__
static int mcOpenReadOnly(const char *path) {
    if (path == NULL) {
        return -1;
    }
    int fd;
    do {
        fd = open(path, O_RDONLY | O_CLOEXEC);
    } while (fd < 0 && errno == EINTR);
    return fd;
}

static ssize_t mcReadFileSmall(const char *path, char *buf, size_t cap) {
    if (path == NULL || buf == NULL || cap < 2U) {
        return -1;
    }
    int fd = mcOpenReadOnly(path);
    if (fd < 0) {
        return -1;
    }
    ssize_t n;
    do {
        n = read(fd, buf, cap - 1U);
    } while (n < 0 && errno == EINTR);
    close(fd);
    if (n <= 0) {
        return -1;
    }
    buf[n] = '\0';
    return n;
}

static ssize_t mcPreadSmall(int fd, char *buf, size_t cap) {
    if (fd < 0 || buf == NULL || cap < 2U) {
        return -1;
    }
    ssize_t n;
    do {
        n = pread(fd, buf, cap - 1U, 0);
    } while (n < 0 && errno == EINTR);
    if (n <= 0) {
        return -1;
    }
    buf[n] = '\0';
    return n;
}

static bool mcSameFileFd(int fdA, int fdB) {
    if (fdA < 0 || fdB < 0) {
        return false;
    }
    struct stat stA;
    struct stat stB;
    if (fstat(fdA, &stA) != 0 || fstat(fdB, &stB) != 0) {
        return false;
    }
    return stA.st_dev == stB.st_dev && stA.st_ino == stB.st_ino;
}

// Stream cgroup v2 `memory.stat` in bounded stack chunks with `EINTR` retry to
// find `inactive_file <bytes>` without 4096-byte truncation or heap allocation.
static bool mcReadCgroupV2InactiveFileFd(int fd, uint64_t *outBytes) {
    if (fd < 0 || outBytes == NULL) {
        return false;
    }
    char chunk[2048];
    char lineBuf[128];
    size_t lineLen = 0U;
    bool lineOverflow = false;
    off_t offset = 0;
    const off_t maxScanBytes = 65536;
    bool hitEof = false;
    while (offset < maxScanBytes) {
        ssize_t n;
        do {
            n = pread(fd, chunk, sizeof(chunk), offset);
        } while (n < 0 && errno == EINTR);
        if (n < 0) {
            return false;
        }
        if (n == 0) {
            hitEof = true;
            break;
        }
        for (ssize_t i = 0; i < n; i++) {
            char c = chunk[i];
            if (c == '\n') {
                if (!lineOverflow && lineLen > 14U &&
                    memcmp(lineBuf, "inactive_file ", 14U) == 0 &&
                    HelixMemoryControl_ParseCgroupV2InactiveFile(
                        lineBuf, lineLen, outBytes)) {
                    return true;
                }
                lineLen = 0U;
                lineOverflow = false;
            } else if (lineLen < sizeof(lineBuf)) {
                lineBuf[lineLen++] = c;
            } else {
                lineOverflow = true;
            }
        }
        offset += (off_t)n;
    }
    if (hitEof && !lineOverflow && lineLen > 14U &&
        memcmp(lineBuf, "inactive_file ", 14U) == 0 &&
        HelixMemoryControl_ParseCgroupV2InactiveFile(lineBuf, lineLen,
                                                     outBytes)) {
        return true;
    }
    return false;
}

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
bool HelixMemoryControl_ReadCgroupV2InactiveFileFd(int fd, uint64_t *outBytes) {
    return mcReadCgroupV2InactiveFileFd(fd, outBytes);
}

static bool mcReadLinuxPsiFd(int fd, HelixLinuxPsiSample *outSample) {
    if (fd < 0 || outSample == NULL) {
        return false;
    }
    char buf[256];
    ssize_t n = mcPreadSmall(fd, buf, sizeof(buf));
    if (n <= 0) {
        return false;
    }
    return HelixMemoryControl_ParseLinuxPsi(buf, (size_t)n, outSample);
}

bool HelixMemoryControl_ReadLinuxPsiFd(int fd, HelixLinuxPsiSample *outSample) {
    return mcReadLinuxPsiFd(fd, outSample);
}
#endif

// Parse `/proc/self/cgroup` for the relative cgroup path of a controller:
// - controller == NULL -> cgroup v2 unified hierarchy (`0::/<relpath>`).
// - controller != NULL -> cgroup v1 matching controller name (e.g. "memory",
//   "cpu").
static bool mcFindProcCgroupPath(const char *controller, char *outPath,
                                 size_t outCap) {
    char procBuf[4096];
    ssize_t n = mcReadFileSmall("/proc/self/cgroup", procBuf, sizeof(procBuf));
    if (n <= 0) {
        return false;
    }
    char *line = procBuf;
    char *end = procBuf + n;
    while (line < end) {
        char *nl = (char *)memchr(line, '\n', (size_t)(end - line));
        size_t lineLen =
            (nl != NULL) ? (size_t)(nl - line) : (size_t)(end - line);
        char *c1 = (char *)memchr(line, ':', lineLen);
        if (c1 != NULL) {
            size_t rem1 = lineLen - (size_t)(c1 - line) - 1U;
            char *c2 = (rem1 > 0U) ? (char *)memchr(c1 + 1, ':', rem1) : NULL;
            if (c2 != NULL) {
                char *ctrlStart = c1 + 1;
                size_t ctrlLen = (size_t)(c2 - ctrlStart);
                char *pathStart = c2 + 1;
                size_t pathLen = lineLen - (size_t)(pathStart - line);
                bool match = false;
                if (controller == NULL) {
                    match = (c1 == line + 1 && line[0] == '0' && ctrlLen == 0U);
                } else {
                    size_t wantLen = strlen(controller);
                    char *tok = ctrlStart;
                    char *tokEnd = ctrlStart + ctrlLen;
                    while (tok < tokEnd) {
                        char *comma =
                            (char *)memchr(tok, ',', (size_t)(tokEnd - tok));
                        size_t tLen = (comma != NULL) ? (size_t)(comma - tok)
                                                      : (size_t)(tokEnd - tok);
                        if (tLen == wantLen &&
                            memcmp(tok, controller, wantLen) == 0) {
                            match = true;
                            break;
                        }
                        if (comma == NULL) {
                            break;
                        }
                        tok = comma + 1;
                    }
                }
                if (match && pathLen > 0U && pathLen < outCap) {
                    memcpy(outPath, pathStart, pathLen);
                    outPath[pathLen] = '\0';
                    return true;
                }
            }
        }
        if (nl == NULL) {
            break;
        }
        line = nl + 1;
    }
    return false;
}

static bool mcJoinDirPath(char *dst, size_t cap, const char *base,
                          const char *rel) {
    if (base == NULL || base[0] == '\0') {
        return false;
    }
    size_t bLen = strlen(base);
    while (bLen > 1U && base[bLen - 1U] == '/') {
        bLen--;
    }
    size_t rLen = (rel != NULL) ? strlen(rel) : 0U;
    while (rLen > 0U && rel[0] == '/') {
        rel++;
        rLen--;
    }
    while (rLen > 0U && rel[rLen - 1U] == '/') {
        rLen--;
    }
    size_t need = bLen + (rLen > 0U ? (1U + rLen) : 0U) + 1U;
    if (need > cap) {
        return false;
    }
    size_t pos = 0U;
    memcpy(dst + pos, base, bLen);
    pos += bLen;
    if (rLen > 0U) {
        dst[pos++] = '/';
        memcpy(dst + pos, rel, rLen);
        pos += rLen;
    }
    dst[pos] = '\0';
    return true;
}

static bool mcJoinPath(char *dst, size_t cap, const char *base, const char *rel,
                       const char *file) {
    char dir[640];
    if (!mcJoinDirPath(dir, sizeof(dir), base, rel)) {
        return false;
    }
    size_t dLen = strlen(dir);
    size_t fLen = strlen(file);
    if (dLen + 1U + fLen + 1U > cap) {
        return false;
    }
    memcpy(dst, dir, dLen);
    dst[dLen] = '/';
    memcpy(dst + dLen + 1U, file, fLen);
    dst[dLen + 1U + fLen] = '\0';
    return true;
}

// Step one level up a relative cgroup path in place ("/a/b/c" -> "/a/b" ->
// "/a" -> ""). Returns false once the root ("") has been visited. Shared by
// both cgroup v2 and cgroup v1 memory/CPU hierarchy walks.
static bool mcStepParentRelPath(char *rel) {
    size_t rLen = strlen(rel);
    while (rLen > 0U && rel[rLen - 1U] == '/') {
        rel[--rLen] = '\0';
    }
    if (rLen == 0U) {
        return false;
    }
    char *slash = strrchr(rel, '/');
    if (slash == NULL) {
        rel[0] = '\0';
    } else {
        *slash = '\0';
        size_t nLen = strlen(rel);
        while (nLen > 0U && rel[nLen - 1U] == '/') {
            rel[--nLen] = '\0';
        }
    }
    return true;
}

static void mcCopyBoundedStr(char *dst, size_t dstCap, const char *src) {
    if (dst == NULL || dstCap == 0U) {
        return;
    }
    if (src == NULL) {
        dst[0] = '\0';
        return;
    }
    size_t len = strlen(src);
    if (len < dstCap) {
        memcpy(dst, src, len + 1U);
    } else {
        dst[0] = '\0';
    }
}

// Probe Linux cgroup v2 or v1 memory limit in bytes, walking parent ancestors
// for BOTH v2 (`min(memory.max, memory.high)`) and v1
// (`memory.limit_in_bytes`). Optionally outputs the limiting ancestor directory
// (`outDir`) and leaf readable usage directory (`outLeafDir`, used when limits
// are initially "max" so future in-place tightening is picked up). Zero heap
// allocations.
static HELIX_COLD bool mcProbeLinuxCgroupMemAtRootsEx(
    const char *v2Root, const char *v2Rel, const char *v1MemRoot,
    const char *v1Rel, uint64_t *outLimitBytes, char *outDir, size_t outDirCap,
    bool *outIsV2, char *outLeafDir, size_t outLeafDirCap, bool *outLeafIsV2) {
    char buf[128];
    char rel[512];
    char dir[640];
    char path[768];
    char bestDir[640];
    char leafDir[640];
    bestDir[0] = '\0';
    leafDir[0] = '\0';
    bool leafIsV2 = true;
    uint64_t best = 0ULL;
    bool found = false;

    // 1. Cgroup v2 unified hierarchy: walk leaf -> ancestors -> root checking
    //    both `memory.max` and `memory.high` (`min(memory.max, memory.high)`).
    if (v2Root != NULL && v2Root[0] != '\0') {
        if (v2Rel != NULL) {
            mcCopyBoundedStr(rel, sizeof(rel), v2Rel);
        } else {
            rel[0] = '\0';
        }
        for (;;) {
            if (mcJoinDirPath(dir, sizeof(dir), v2Root, rel)) {
                if (leafDir[0] == '\0' && mcJoinPath(path, sizeof(path), dir,
                                                     NULL, "memory.current")) {
                    int probeFd = mcOpenReadOnly(path);
                    if (probeFd >= 0) {
                        close(probeFd);
                        mcCopyBoundedStr(leafDir, sizeof(leafDir), dir);
                        leafIsV2 = true;
                    }
                }
                uint64_t maxVal = 0ULL;
                bool hasMax = false;
                if (mcJoinPath(path, sizeof(path), dir, NULL, "memory.max")) {
                    ssize_t n = mcReadFileSmall(path, buf, sizeof(buf));
                    if (n > 0 && HelixMemoryControl_ParseCgroupMemoryValue(
                                     buf, (size_t)n, &maxVal)) {
                        hasMax = true;
                    }
                }
                uint64_t highVal = 0ULL;
                bool hasHigh = false;
                if (mcJoinPath(path, sizeof(path), dir, NULL, "memory.high")) {
                    ssize_t n = mcReadFileSmall(path, buf, sizeof(buf));
                    if (n > 0 && HelixMemoryControl_ParseCgroupMemoryValue(
                                     buf, (size_t)n, &highVal)) {
                        hasHigh = true;
                    }
                }
                uint64_t eff = HelixMemoryControl_SelectTightestMemLimit(
                    maxVal, hasMax, highVal, hasHigh);
                if (eff > 0ULL && (!found || eff <= best)) {
                    best = eff;
                    found = true;
                    mcCopyBoundedStr(bestDir, sizeof(bestDir), dir);
                }
            }
            if (!mcStepParentRelPath(rel)) {
                break;
            }
        }
        if (found) {
            if (outLimitBytes != NULL) {
                *outLimitBytes = best;
            }
            mcCopyBoundedStr(outDir, outDirCap, bestDir);
            if (outIsV2 != NULL) {
                *outIsV2 = true;
            }
            mcCopyBoundedStr(outLeafDir, outLeafDirCap, leafDir);
            if (outLeafIsV2 != NULL) {
                *outLeafIsV2 = leafIsV2;
            }
            return true;
        }
    }

    // 2. Cgroup v1 memory hierarchy: walk leaf -> ancestors -> root checking
    //    `memory.limit_in_bytes`.
    if (v1MemRoot != NULL && v1MemRoot[0] != '\0') {
        if (v1Rel != NULL) {
            mcCopyBoundedStr(rel, sizeof(rel), v1Rel);
        } else {
            rel[0] = '\0';
        }
        for (;;) {
            if (mcJoinDirPath(dir, sizeof(dir), v1MemRoot, rel)) {
                if (leafDir[0] == '\0' &&
                    mcJoinPath(path, sizeof(path), dir, NULL,
                               "memory.usage_in_bytes")) {
                    int probeFd = mcOpenReadOnly(path);
                    if (probeFd >= 0) {
                        close(probeFd);
                        mcCopyBoundedStr(leafDir, sizeof(leafDir), dir);
                        leafIsV2 = false;
                    }
                }
                if (mcJoinPath(path, sizeof(path), dir, NULL,
                               "memory.limit_in_bytes")) {
                    ssize_t n = mcReadFileSmall(path, buf, sizeof(buf));
                    uint64_t val = 0ULL;
                    if (n > 0 && HelixMemoryControl_ParseCgroupMemoryValue(
                                     buf, (size_t)n, &val)) {
                        if (!found || val <= best) {
                            best = val;
                            found = true;
                            mcCopyBoundedStr(bestDir, sizeof(bestDir), dir);
                        }
                    }
                }
            }
            if (!mcStepParentRelPath(rel)) {
                break;
            }
        }
        if (found) {
            if (outLimitBytes != NULL) {
                *outLimitBytes = best;
            }
            mcCopyBoundedStr(outDir, outDirCap, bestDir);
            if (outIsV2 != NULL) {
                *outIsV2 = false;
            }
            mcCopyBoundedStr(outLeafDir, outLeafDirCap, leafDir);
            if (outLeafIsV2 != NULL) {
                *outLeafIsV2 = leafIsV2;
            }
            return true;
        }
    }

    mcCopyBoundedStr(outDir, outDirCap, "");
    mcCopyBoundedStr(outLeafDir, outLeafDirCap, leafDir);
    if (outLeafIsV2 != NULL) {
        *outLeafIsV2 = leafIsV2;
    }
    return false;
}

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
bool HelixMemoryControl_ProbeLinuxCgroupMemAtRoots(
    const char *v2Root, const char *v2Rel, const char *v1MemRoot,
    const char *v1Rel, uint64_t *outLimitBytes, char *outDir, size_t outDirCap,
    bool *outIsV2) {
    return mcProbeLinuxCgroupMemAtRootsEx(v2Root, v2Rel, v1MemRoot, v1Rel,
                                          outLimitBytes, outDir, outDirCap,
                                          outIsV2, NULL, 0U, NULL);
}
#endif

static bool mcProbeLinuxCgroupMemLimitWithDirEx(uint64_t *outLimitBytes,
                                                char *outDir, size_t outDirCap,
                                                bool *outIsV2, char *outLeafDir,
                                                size_t outLeafDirCap,
                                                bool *outLeafIsV2) {
    char v2Rel[512];
    char v1Rel[512];
    const char *v2RelPtr =
        mcFindProcCgroupPath(NULL, v2Rel, sizeof(v2Rel)) ? v2Rel : NULL;
    const char *v1RelPtr =
        mcFindProcCgroupPath("memory", v1Rel, sizeof(v1Rel)) ? v1Rel : NULL;
    return mcProbeLinuxCgroupMemAtRootsEx(
        "/sys/fs/cgroup", v2RelPtr, "/sys/fs/cgroup/memory", v1RelPtr,
        outLimitBytes, outDir, outDirCap, outIsV2, outLeafDir, outLeafDirCap,
        outLeafIsV2);
}

static void mcCloseMemFdsLocked(HelixMemoryController *mc) {
    if (mc->cgroupMemMaxFd >= 0) {
        close(mc->cgroupMemMaxFd);
        mc->cgroupMemMaxFd = -1;
    }
    if (mc->cgroupMemHighFd >= 0) {
        close(mc->cgroupMemHighFd);
        mc->cgroupMemHighFd = -1;
    }
    if (mc->cgroupMemCurFd >= 0) {
        close(mc->cgroupMemCurFd);
        mc->cgroupMemCurFd = -1;
    }
    if (mc->cgroupMemStatFd >= 0) {
        close(mc->cgroupMemStatFd);
        mc->cgroupMemStatFd = -1;
    }
    if (mc->cgroupMemPressureFd >= 0) {
        close(mc->cgroupMemPressureFd);
        mc->cgroupMemPressureFd = -1;
    }
    mc->hasPrevMemPsiSample = false;
}

// Refresh Linux cgroup memory limit & cached fds under `mc->memProbeBusy`.
// Re-runs on first query and every 2s so runtime memory limit tightening
// (including ancestor changes and `"max" -> finite` transitions) takes effect
// without fd churn when the limiting directory inode is unchanged.
static bool
mcRefreshLinuxCgroupMemAtRootsLocked(HelixHeap *heap, const char *v2Root,
                                     const char *v2Rel, const char *v1MemRoot,
                                     const char *v1Rel, uint64_t nowNs) {
    HelixMemoryController *mc = &heap->memCtrl;
    int st =
        atomic_load_explicit(&mc->cgroupMemInitState, memory_order_acquire);
    if (st == 3) {
        return false; // shutdown
    }
    uint64_t prevLim =
        atomic_load_explicit(&mc->containerMemLimitBytes, memory_order_relaxed);
    char limitDir[640];
    char leafDir[640];
    limitDir[0] = '\0';
    leafDir[0] = '\0';
    bool isV2 = true;
    bool leafIsV2 = true;
    uint64_t lim = 0ULL;
    bool found = mcProbeLinuxCgroupMemAtRootsEx(
        v2Root, v2Rel, v1MemRoot, v1Rel, &lim, limitDir, sizeof(limitDir),
        &isV2, leafDir, sizeof(leafDir), &leafIsV2);
    uint64_t nextLim = found ? lim : 0ULL;
    atomic_store_explicit(&mc->containerMemLimitBytes, nextLim,
                          memory_order_release);
    if (nextLim != prevLim) {
        mcApplyDynamicContainerSoftMax(heap, nextLim);
    }

    const char *targetDir = (found && limitDir[0] != '\0') ? limitDir : leafDir;
    bool targetIsV2 = (found && limitDir[0] != '\0') ? isV2 : leafIsV2;
    if (targetDir[0] != '\0') {
        char path[768];
        const char *curName =
            targetIsV2 ? "memory.current" : "memory.usage_in_bytes";
        if (mcJoinPath(path, sizeof(path), targetDir, NULL, curName)) {
            int newCurFd = mcOpenReadOnly(path);
            if (newCurFd >= 0) {
                if (mc->cgroupMemIsV2 == targetIsV2 &&
                    mcSameFileFd(newCurFd, mc->cgroupMemCurFd)) {
                    close(newCurFd);
                } else {
                    mcCloseMemFdsLocked(mc);
                    mc->cgroupMemCurFd = newCurFd;
                    mc->cgroupMemIsV2 = targetIsV2;
                    if (targetIsV2) {
                        if (mcJoinPath(path, sizeof(path), targetDir, NULL,
                                       "memory.max")) {
                            mc->cgroupMemMaxFd = mcOpenReadOnly(path);
                        }
                        if (mcJoinPath(path, sizeof(path), targetDir, NULL,
                                       "memory.high")) {
                            mc->cgroupMemHighFd = mcOpenReadOnly(path);
                        }
                        if (mcJoinPath(path, sizeof(path), targetDir, NULL,
                                       "memory.stat")) {
                            mc->cgroupMemStatFd = mcOpenReadOnly(path);
                        }
                        if (mcJoinPath(path, sizeof(path), targetDir, NULL,
                                       "memory.pressure")) {
                            mc->cgroupMemPressureFd = mcOpenReadOnly(path);
                        }
                    } else {
                        if (mcJoinPath(path, sizeof(path), targetDir, NULL,
                                       "memory.limit_in_bytes")) {
                            mc->cgroupMemMaxFd = mcOpenReadOnly(path);
                        }
                    }
                }
            }
        }
    } else {
        mcCloseMemFdsLocked(mc);
    }

    atomic_store_explicit(&mc->hasCgroupMemCurrent, mc->cgroupMemCurFd >= 0,
                          memory_order_release);
    atomic_store_explicit(&mc->lastMemLimitProbeNs, nowNs,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->cgroupMemInitState, 2, memory_order_release);
    return true;
}

static bool mcRefreshLinuxCgroupMemLocked(HelixHeap *heap, uint64_t nowNs) {
    char v2Rel[512];
    char v1Rel[512];
    const char *v2RelPtr =
        mcFindProcCgroupPath(NULL, v2Rel, sizeof(v2Rel)) ? v2Rel : NULL;
    const char *v1RelPtr =
        mcFindProcCgroupPath("memory", v1Rel, sizeof(v1Rel)) ? v1Rel : NULL;
    return mcRefreshLinuxCgroupMemAtRootsLocked(
        heap, "/sys/fs/cgroup", v2RelPtr, "/sys/fs/cgroup/memory", v1RelPtr,
        nowNs);
}

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
bool HelixMemoryControl_RefreshLinuxCgroupMemAtRoots(
    HelixHeap *heap, const char *v2Root, const char *v2Rel,
    const char *v1MemRoot, const char *v1Rel, uint64_t nowNs) {
    if (heap == NULL) {
        return false;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    mcAcquireMemProbeGuard(mc);
    bool ok = mcRefreshLinuxCgroupMemAtRootsLocked(heap, v2Root, v2Rel,
                                                   v1MemRoot, v1Rel, nowNs);
    mcReleaseMemProbeGuard(mc);
    return ok;
}
#endif

#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static void mcCloseCpuFdsLocked(HelixMemoryController *mc) {
    if (mc->cgroupCpuMaxFd >= 0) {
        close(mc->cgroupCpuMaxFd);
        mc->cgroupCpuMaxFd = -1;
    }
    if (mc->cgroupCpuQuotaFd >= 0) {
        close(mc->cgroupCpuQuotaFd);
        mc->cgroupCpuQuotaFd = -1;
    }
    if (mc->cgroupCpuPeriodFd >= 0) {
        close(mc->cgroupCpuPeriodFd);
        mc->cgroupCpuPeriodFd = -1;
    }
    if (mc->cgroupCpuStatFd >= 0) {
        close(mc->cgroupCpuStatFd);
        mc->cgroupCpuStatFd = -1;
    }
    if (mc->cgroupCpuPressureFd >= 0) {
        close(mc->cgroupCpuPressureFd);
        mc->cgroupCpuPressureFd = -1;
    }
    mc->hasPrevCfsSample = false;
    mc->hasPrevCpuPsiSample = false;
}

static void mcInstallCpuV2FdsLocked(HelixMemoryController *mc, int newMaxFd,
                                    const char *dirPath) {
    if (mc->cgroupCpuIsV2 && mcSameFileFd(newMaxFd, mc->cgroupCpuMaxFd)) {
        close(newMaxFd);
        return;
    }
    mcCloseCpuFdsLocked(mc);
    mc->cgroupCpuMaxFd = newMaxFd;
    mc->cgroupCpuIsV2 = true;
    char statPath[768];
    if (dirPath != NULL && dirPath[0] != '\0') {
        if (mcJoinPath(statPath, sizeof(statPath), dirPath, NULL, "cpu.stat")) {
            mc->cgroupCpuStatFd = mcOpenReadOnly(statPath);
        }
        if (mcJoinPath(statPath, sizeof(statPath), dirPath, NULL,
                       "cpu.pressure")) {
            mc->cgroupCpuPressureFd = mcOpenReadOnly(statPath);
        }
    }
}

static void mcInstallCpuV1FdsLocked(HelixMemoryController *mc, int newQFd,
                                    int newPFd, const char *dirPath) {
    if (!mc->cgroupCpuIsV2 && mcSameFileFd(newQFd, mc->cgroupCpuQuotaFd) &&
        mcSameFileFd(newPFd, mc->cgroupCpuPeriodFd)) {
        close(newQFd);
        close(newPFd);
        return;
    }
    mcCloseCpuFdsLocked(mc);
    mc->cgroupCpuQuotaFd = newQFd;
    mc->cgroupCpuPeriodFd = newPFd;
    mc->cgroupCpuIsV2 = false;
    char statPath[768];
    if (dirPath != NULL && dirPath[0] != '\0' &&
        mcJoinPath(statPath, sizeof(statPath), dirPath, NULL, "cpu.stat")) {
        mc->cgroupCpuStatFd = mcOpenReadOnly(statPath);
    }
}

// Walk Linux cgroup v2 (`cpu.max`) and v1 (`cpu.cfs_quota_us` /
// `cpu.cfs_period_us` across both `/cpu` and `/cpu,cpuacct` mounts) from leaf
// through all ancestors to root. Keeps the tightest limiting fd (or leaf fd
// when currently unlimited `"max"` / `-1`), preserves `cpu.stat` continuity via
// inode comparison, and never permanently locks out future 2s re-probes when no
// cgroup CPU files exist yet. Caller must hold `mc->cpuOversubBusy`.
HELIX_COLD uint32_t HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
    HelixMemoryController *mc, const char *v2Root, const char *v2Rel,
    const char *const *v1CpuRoots, size_t v1CpuRootCount, const char *v1Rel,
    int affinityProcs, bool *outHasBandwidthCap) {
    if (outHasBandwidthCap != NULL) {
        *outHasBandwidthCap = false;
    }
    if (mc == NULL) {
        return HelixMemoryControl_ComputeQuotaCpuMilli(affinityProcs, 0U,
                                                       false);
    }

    char rel[512];
    char dir[640];
    char path[768];
    char buf[128];

    // 1. Cgroup v2 unified hierarchy (`cpu.max` + sibling `cpu.stat`).
    if (v2Root != NULL && v2Root[0] != '\0') {
        int bestFd = -1;
        uint64_t bestQ = 0ULL;
        uint64_t bestP = 1ULL;
        uint32_t bestMilli = 0U;
        double bestCores = 0.0;
        char bestDir[640];
        bestDir[0] = '\0';

        int leafFd = -1;
        char leafDir[640];
        leafDir[0] = '\0';

        if (v2Rel != NULL) {
            mcCopyBoundedStr(rel, sizeof(rel), v2Rel);
        } else {
            rel[0] = '\0';
        }
        for (;;) {
            if (mcJoinDirPath(dir, sizeof(dir), v2Root, rel) &&
                mcJoinPath(path, sizeof(path), dir, NULL, "cpu.max")) {
                int fd = mcOpenReadOnly(path);
                if (fd >= 0) {
                    ssize_t n = mcPreadSmall(fd, buf, sizeof(buf));
                    uint64_t qUs = 0ULL;
                    uint64_t pUs = 0ULL;
                    uint32_t qMilli = 0U;
                    if (n > 0 && HelixMemoryControl_ParseCgroupV2CpuMaxMilli(
                                     buf, (size_t)n, &qUs, &pUs, &qMilli)) {
                        double c = (double)qUs / (double)pUs;
                        if (bestFd < 0 || c < bestCores) {
                            if (bestFd >= 0) {
                                close(bestFd);
                            }
                            bestFd = fd;
                            bestQ = qUs;
                            bestP = pUs;
                            bestMilli = qMilli;
                            bestCores = c;
                            mcCopyBoundedStr(bestDir, sizeof(bestDir), dir);
                            fd = -1;
                        }
                    } else if (leafFd < 0) {
                        leafFd = fd;
                        mcCopyBoundedStr(leafDir, sizeof(leafDir), dir);
                        fd = -1;
                    }
                    if (fd >= 0) {
                        close(fd);
                    }
                }
            }
            if (!mcStepParentRelPath(rel)) {
                break;
            }
        }

        if (bestFd >= 0) {
            if (leafFd >= 0) {
                close(leafFd);
            }
            mcInstallCpuV2FdsLocked(mc, bestFd, bestDir);
            mc->cgroupCpuProbed = true;
            mc->cachedCpuQuotaCores = (double)bestQ / (double)bestP;
            mc->hasCachedCpuQuota = true;
            if (outHasBandwidthCap != NULL) {
                *outHasBandwidthCap = true;
            }
            return HelixMemoryControl_ComputeQuotaCpuMilli(affinityProcs,
                                                           bestMilli, true);
        }
        if (leafFd >= 0) {
            mcInstallCpuV2FdsLocked(mc, leafFd, leafDir);
            mc->cgroupCpuProbed = true;
            mc->cachedCpuQuotaCores = 0.0;
            mc->hasCachedCpuQuota = false;
            return HelixMemoryControl_ComputeQuotaCpuMilli(affinityProcs, 0U,
                                                           false);
        }
    }

    // 2. Cgroup v1 hierarchy (`cpu.cfs_quota_us` + `cpu.cfs_period_us` +
    //    `cpu.stat`), walking ancestors under each candidate mount root
    //    (`/sys/fs/cgroup/cpu`, `/sys/fs/cgroup/cpu,cpuacct`).
    if (v1CpuRoots != NULL && v1CpuRootCount > 0U) {
        int bestQFd = -1;
        int bestPFd = -1;
        uint64_t bestQ = 0ULL;
        uint64_t bestP = 1ULL;
        uint32_t bestMilli = 0U;
        double bestCores = 0.0;
        char bestDir[640];
        bestDir[0] = '\0';

        int leafQFd = -1;
        int leafPFd = -1;
        char leafDir[640];
        leafDir[0] = '\0';

        char qPath[768];
        char pPath[768];
        char qBuf[64];
        char pBuf[64];

        for (size_t r = 0U; r < v1CpuRootCount; r++) {
            const char *root = v1CpuRoots[r];
            if (root == NULL || root[0] == '\0') {
                continue;
            }
            if (v1Rel != NULL) {
                mcCopyBoundedStr(rel, sizeof(rel), v1Rel);
            } else {
                rel[0] = '\0';
            }
            for (;;) {
                if (mcJoinDirPath(dir, sizeof(dir), root, rel) &&
                    mcJoinPath(qPath, sizeof(qPath), dir, NULL,
                               "cpu.cfs_quota_us") &&
                    mcJoinPath(pPath, sizeof(pPath), dir, NULL,
                               "cpu.cfs_period_us")) {
                    int qFd = mcOpenReadOnly(qPath);
                    int pFd = mcOpenReadOnly(pPath);
                    if (qFd >= 0 && pFd >= 0) {
                        ssize_t qn = mcPreadSmall(qFd, qBuf, sizeof(qBuf));
                        ssize_t pn = mcPreadSmall(pFd, pBuf, sizeof(pBuf));
                        uint64_t qUs = 0ULL;
                        uint64_t pUs = 0ULL;
                        uint32_t qMilli = 0U;
                        if (qn > 0 && pn > 0 &&
                            HelixMemoryControl_ParseCgroupV1CpuQuotaMilli(
                                qBuf, (size_t)qn, pBuf, (size_t)pn, &qUs, &pUs,
                                &qMilli)) {
                            double c = (double)qUs / (double)pUs;
                            if (bestQFd < 0 || c < bestCores) {
                                if (bestQFd >= 0) {
                                    close(bestQFd);
                                }
                                if (bestPFd >= 0) {
                                    close(bestPFd);
                                }
                                bestQFd = qFd;
                                bestPFd = pFd;
                                bestQ = qUs;
                                bestP = pUs;
                                bestMilli = qMilli;
                                bestCores = c;
                                mcCopyBoundedStr(bestDir, sizeof(bestDir), dir);
                                qFd = -1;
                                pFd = -1;
                            }
                        } else if (leafQFd < 0) {
                            leafQFd = qFd;
                            leafPFd = pFd;
                            mcCopyBoundedStr(leafDir, sizeof(leafDir), dir);
                            qFd = -1;
                            pFd = -1;
                        }
                    }
                    if (qFd >= 0) {
                        close(qFd);
                    }
                    if (pFd >= 0) {
                        close(pFd);
                    }
                }
                if (!mcStepParentRelPath(rel)) {
                    break;
                }
            }
            if (bestQFd >= 0 || leafQFd >= 0) {
                break;
            }
        }

        if (bestQFd >= 0) {
            if (leafQFd >= 0) {
                close(leafQFd);
            }
            if (leafPFd >= 0) {
                close(leafPFd);
            }
            mcInstallCpuV1FdsLocked(mc, bestQFd, bestPFd, bestDir);
            mc->cgroupCpuProbed = true;
            mc->cachedCpuQuotaCores = (double)bestQ / (double)bestP;
            mc->hasCachedCpuQuota = true;
            if (outHasBandwidthCap != NULL) {
                *outHasBandwidthCap = true;
            }
            return HelixMemoryControl_ComputeQuotaCpuMilli(affinityProcs,
                                                           bestMilli, true);
        }
        if (leafQFd >= 0) {
            mcInstallCpuV1FdsLocked(mc, leafQFd, leafPFd, leafDir);
            mc->cgroupCpuProbed = true;
            mc->cachedCpuQuotaCores = 0.0;
            mc->hasCachedCpuQuota = false;
            return HelixMemoryControl_ComputeQuotaCpuMilli(affinityProcs, 0U,
                                                           false);
        }
    }

    // No cgroup CPU hierarchy readable yet: close any stale fds and leave
    // `cgroupCpuProbed = false` so the 2s cadence can re-probe cleanly.
    mcCloseCpuFdsLocked(mc);
    mc->cgroupCpuProbed = false;
    mc->cachedCpuQuotaCores = 0.0;
    mc->hasCachedCpuQuota = false;
    return HelixMemoryControl_ComputeQuotaCpuMilli(affinityProcs, 0U, false);
}
#endif // !SCALANATIVE_GC_HELIX_NO_MMU
#endif // __linux__

static void mcPublishCpuCapacity(HelixMemoryController *mc,
                                 uint32_t quotaMilli) {
    uint32_t stealPm =
        atomic_load_explicit(&mc->stealPermille, memory_order_relaxed);
    uint32_t cpuPsiPen = HelixMemoryControl_ComputeCpuPsiPenaltyPermille(
        atomic_load_explicit(&mc->cpuPsiSomePermille, memory_order_relaxed));
    // PITFALL: cgroup v2 `cpu.pressure` counts CFS bandwidth-throttling wait
    // time inside `some`, overlapping `cpu.stat` `throttled_usec` and
    // `/proc/stat` hypervisor steal. Combine via associative `max` (never sum)
    // so concurrent signals stay idempotent and never double-penalize effective
    // CPU capacity.
    uint32_t combinedStealPm = cpuPsiPen > stealPm ? cpuPsiPen : stealPm;
    uint32_t pen = HelixPolicy_ComputeOversubPenaltyPermille(
        atomic_load_explicit(&mc->cfsThrottlePermille, memory_order_relaxed),
        combinedStealPm,
        atomic_load_explicit(&mc->starveEwmaPermille, memory_order_relaxed));
    uint32_t eff = HelixPolicy_ComputeEffectiveCpuMilli(quotaMilli, pen);
    atomic_store_explicit(&mc->quotaCpuMilli, quotaMilli, memory_order_relaxed);
    atomic_store_explicit(&mc->oversubPenaltyPermille, pen,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->effectiveCpuMilli, eff, memory_order_release);
}

static uint32_t mcProbeQuotaCpuMilliLocked(HelixMemoryController *mc,
                                           int affinityProcs,
                                           bool *outHasBandwidthCap) {
    if (outHasBandwidthCap != NULL) {
        *outHasBandwidthCap = false;
    }
#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    char v2Rel[512];
    char v1Rel[512];
    const char *v2RelPtr =
        mcFindProcCgroupPath(NULL, v2Rel, sizeof(v2Rel)) ? v2Rel : NULL;
    const char *v1RelPtr =
        mcFindProcCgroupPath("cpu", v1Rel, sizeof(v1Rel))
            ? v1Rel
            : (mcFindProcCgroupPath("cpuacct", v1Rel, sizeof(v1Rel)) ? v1Rel
                                                                     : NULL);
    static const char *const kV1CpuRoots[3] = {"/sys/fs/cgroup/cpu",
                                               "/sys/fs/cgroup/cpu,cpuacct",
                                               "/sys/fs/cgroup/cpuacct,cpu"};
    return HelixMemoryControl_ProbeLinuxCgroupCpuAtRoots(
        mc, "/sys/fs/cgroup", v2RelPtr, kV1CpuRoots, 3U, v1RelPtr,
        affinityProcs, outHasBandwidthCap);
#elif defined(_WIN32) && defined(JOB_OBJECT_CPU_RATE_CONTROL_ENABLE)
    // Query Windows container / Job Object CPU rate caps (e.g. Windows Server
    // & AKS pods) without requiring elevated privileges. Use all active
    // logical processors across processor groups so > 64-core hosts compute
    // the exact Job CPU share, clamped by process/Job affinity mask.
    int effAff = mcWindowsEffectiveAffinityCap(affinityProcs);
    JOBOBJECT_CPU_RATE_CONTROL_INFORMATION rateInfo;
    memset(&rateInfo, 0, sizeof(rateInfo));
    if (QueryInformationJobObject(NULL, JobObjectCpuRateControlInformation,
                                  &rateInfo, (DWORD)sizeof(rateInfo), NULL) &&
        (rateInfo.ControlFlags & JOB_OBJECT_CPU_RATE_CONTROL_ENABLE) != 0U) {
        DWORD rate = 0U;
        if ((rateInfo.ControlFlags & JOB_OBJECT_CPU_RATE_CONTROL_HARD_CAP) !=
            0U) {
            rate = rateInfo.CpuRate;
        }
#ifdef JOB_OBJECT_CPU_RATE_CONTROL_MIN_MAX_RATE
        else if ((rateInfo.ControlFlags &
                  JOB_OBJECT_CPU_RATE_CONTROL_MIN_MAX_RATE) != 0U) {
            // MaxRate, a member that some SDK headers do not declare
            rate = HIWORD(rateInfo.CpuRate);
        }
#endif
        if (rate > 0U && rate <= 10000U) {
            uint64_t sysProcs = 0ULL;
#ifdef ALL_PROCESSOR_GROUPS
            DWORD activeProcs = GetActiveProcessorCount(ALL_PROCESSOR_GROUPS);
            if (activeProcs > 0U) {
                sysProcs = (uint64_t)activeProcs;
            }
#endif
            if (sysProcs == 0ULL) {
                SYSTEM_INFO si;
                GetNativeSystemInfo(&si);
                sysProcs = si.dwNumberOfProcessors > 0
                               ? (uint64_t)si.dwNumberOfProcessors
                               : (uint64_t)effAff;
            }
            uint32_t qMilli = HelixMemoryControl_ComputeWindowsJobCpuMilli(
                (uint32_t)rate, sysProcs, effAff);
            mc->cachedCpuQuotaCores = (double)qMilli / 1000.0;
            mc->hasCachedCpuQuota = true;
            if (outHasBandwidthCap != NULL) {
                *outHasBandwidthCap = true;
            }
            return qMilli;
        }
    }
    mc->cachedCpuQuotaCores = 0.0;
    mc->hasCachedCpuQuota = false;
    return HelixMemoryControl_ComputeQuotaCpuMilli(effAff, 0U, false);
#else
    (void)mc;
    return HelixMemoryControl_ComputeQuotaCpuMilli(affinityProcs, 0U, false);
#endif
}

size_t HelixMemoryControl_ProbeContainerHeapLimit(size_t hostMemBytes) {
#ifdef __linux__
    uint64_t cgLim = 0ULL;
    if (mcProbeLinuxCgroupMemLimitWithDirEx(&cgLim, NULL, 0U, NULL, NULL, 0U,
                                            NULL)) {
        return HelixMemoryControl_ComputeContainerHeapLimit(hostMemBytes, cgLim,
                                                            true);
    }
#elif defined(_WIN32)
    uint64_t jobLim = 0ULL;
    if (mcProbeWindowsJobMemLimit(&jobLim)) {
        return HelixMemoryControl_ComputeContainerHeapLimit(hostMemBytes,
                                                            jobLim, true);
    }
#endif
    return hostMemBytes;
}

static int mcEffectiveAffinityCap(const HelixHeap *heap,
                                  const HelixMemoryController *mc) {
    int aff = atomic_load_explicit(&mc->rawAffinityProcs, memory_order_acquire);
    if (aff < 1) {
        aff = 1;
    } else if (aff > HELIX_MAX_GC_THREADS) {
        aff = HELIX_MAX_GC_THREADS;
    }
    int cap = atomic_load_explicit(&mc->nprocsCapProcs, memory_order_relaxed);
    if (cap > 0 && cap < aff) {
        aff = cap;
    }
    if (heap != NULL && heap->envGcThreads == 0 && heap->envNprocsCap > 0 &&
        heap->envNprocsCap < aff) {
        aff = heap->envNprocsCap;
    }
    return aff < 1 ? 1 : aff;
}

int HelixMemoryControl_ResolveEffectiveProcsLocked(HelixHeap *heap,
                                                   int affinityProcs) {
    if (heap == NULL) {
        return HelixMemoryControl_ClampThreadsToCpuQuota(affinityProcs, 0.0,
                                                         false);
    }
    HelixMemoryController *mc = &heap->memCtrl;
    int clampedAff = affinityProcs < 1 ? 1
                                       : (affinityProcs > HELIX_MAX_GC_THREADS
                                              ? HELIX_MAX_GC_THREADS
                                              : affinityProcs);
    mcAcquireCpuProbeGuard(mc);
    atomic_store_explicit(&mc->rawAffinityProcs, clampedAff,
                          memory_order_release);
    int effAff = mcEffectiveAffinityCap(heap, mc);
    bool hasBwCap = false;
    uint32_t quotaMilli = mcProbeQuotaCpuMilliLocked(mc, effAff, &hasBwCap);
    bool hasQuota = mc->hasCachedCpuQuota;
    double quotaCores = mc->cachedCpuQuotaCores;
    atomic_store_explicit(&mc->hasCfsBandwidthQuota, hasBwCap,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->lastCpuQuotaProbeNs, Time_current_nanos(),
                          memory_order_relaxed);
    mcPublishCpuCapacity(mc, quotaMilli);
    mcReleaseCpuProbeGuard(mc);
    if (hasQuota && quotaCores > 0.0) {
        return HelixMemoryControl_ClampThreadsToCpuQuota(clampedAff, quotaCores,
                                                         true);
    }
    return HelixMemoryControl_ClampThreadsToCpuQuota(clampedAff, 0.0, false);
}

void HelixMemoryControl_ApplyNprocsCapLocked(HelixHeap *heap, int nprocsCap) {
    if (heap == NULL || nprocsCap <= 0) {
        return;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    int clampedCap =
        nprocsCap > HELIX_MAX_GC_THREADS ? HELIX_MAX_GC_THREADS : nprocsCap;
    mcAcquireCpuProbeGuard(mc);
    atomic_store_explicit(&mc->nprocsCapProcs, clampedCap,
                          memory_order_relaxed);
    int curAff =
        atomic_load_explicit(&mc->rawAffinityProcs, memory_order_relaxed);
    if (clampedCap < curAff || curAff <= 0) {
        atomic_store_explicit(&mc->rawAffinityProcs, clampedCap,
                              memory_order_release);
    }
    uint32_t capMilli = (uint32_t)clampedCap * HELIX_CPU_MILLI_PER_CORE;
    uint32_t curQuota = HelixMemoryControl_QuotaCpuMilli(mc);
    if (capMilli < curQuota) {
        mcPublishCpuCapacity(mc, capMilli);
    }
    mcReleaseCpuProbeGuard(mc);
}

void HelixMemoryControl_RefreshCpuCapacity(HelixHeap *heap, bool isIdleTick) {
    if (heap == NULL || !atomic_load_explicit(&heap->threadCountsResolved,
                                              memory_order_acquire)) {
        return;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    uint64_t nowNs = Time_current_nanos();
    uint64_t lastProbe =
        atomic_load_explicit(&mc->lastOversubProbeNs, memory_order_acquire);
    if (!isIdleTick && lastProbe != 0ULL && nowNs >= lastProbe &&
        (nowNs - lastProbe) < HELIX_OVERSUB_PROBE_INTERVAL_NS) {
        return;
    }
    if (atomic_exchange_explicit(&mc->cpuOversubBusy, true,
                                 memory_order_acq_rel)) {
        return;
    }
    atomic_store_explicit(&mc->lastOversubProbeNs, nowNs, memory_order_relaxed);

    uint32_t quotaMilli = HelixMemoryControl_QuotaCpuMilli(mc);

    // 1. Live container CPU quota & OS affinity re-probe every >= 2s (supports
    //    Kubernetes in-place pod vertical scaling in BOTH directions — scale-
    //    down AND scale-up — initial `"max" -> finite` limit changes, cpuset
    //    expansion/contraction, and ancestor hierarchy updates without process
    //    restarts).
    bool quotaReprobed = false;
    uint64_t lastQuotaNs =
        atomic_load_explicit(&mc->lastCpuQuotaProbeNs, memory_order_relaxed);
    if (lastQuotaNs == 0ULL || nowNs < lastQuotaNs ||
        (nowNs - lastQuotaNs) >= HELIX_CPU_QUOTA_REPROBE_INTERVAL_NS) {
        int liveAff = HelixWorkers_ProbeLiveAffinityProcs();
        atomic_store_explicit(&mc->rawAffinityProcs, liveAff,
                              memory_order_release);
        bool hasBwCap = false;
        int aff = mcEffectiveAffinityCap(heap, mc);
        quotaMilli = mcProbeQuotaCpuMilliLocked(mc, aff, &hasBwCap);
        atomic_store_explicit(&mc->hasCfsBandwidthQuota, hasBwCap,
                              memory_order_relaxed);
        atomic_store_explicit(&mc->lastCpuQuotaProbeNs, nowNs,
                              memory_order_relaxed);
        quotaReprobed = true;
    }

#if defined(__linux__) && !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    // 2. Linux cgroup CFS bandwidth throttling (`cpu.stat` `throttled_usec` /
    //    `throttled_time`) -> zero-alloc `pread` delta over elapsed wall time.
    if (mc->cgroupCpuStatFd >= 0) {
        char sBuf[1024];
        ssize_t sn = mcPreadSmall(mc->cgroupCpuStatFd, sBuf, sizeof(sBuf));
        uint64_t thrNs = 0ULL;
        if (sn > 0 && HelixMemoryControl_ParseCgroupCpuStatThrottledNs(
                          sBuf, (size_t)sn, mc->cgroupCpuIsV2, &thrNs)) {
            if (mc->hasPrevCfsSample && nowNs > mc->prevCfsWallNs) {
                uint64_t dWall = nowNs - mc->prevCfsWallNs;
                uint64_t dThr = thrNs >= mc->prevCfsThrottledNs
                                    ? (thrNs - mc->prevCfsThrottledNs)
                                    : 0ULL;
                uint32_t instCfsPm = HelixMemoryControl_ComputeDeltaPermille(
                    dThr, dWall, HELIX_OVERSUB_MAX_PENALTY_PERMILLE);
                uint32_t prevCfsPm = atomic_load_explicit(
                    &mc->cfsThrottlePermille, memory_order_relaxed);
                uint32_t nextCfsPm = instCfsPm > prevCfsPm
                                         ? ((prevCfsPm + instCfsPm + 1U) >> 1)
                                         : ((prevCfsPm * 3U + instCfsPm) >> 2);
                atomic_store_explicit(&mc->cfsThrottlePermille, nextCfsPm,
                                      memory_order_relaxed);
            }
            mc->prevCfsThrottledNs = thrNs;
            mc->prevCfsWallNs = nowNs;
            mc->hasPrevCfsSample = true;
        }
    }

    // 3. Linux hypervisor CPU steal time (`/proc/stat` field 8) sampled every
    //    >= 500 ms. Quiet bare-metal / personal Linux hosts report 0 steal.
    uint64_t lastStatNs =
        atomic_load_explicit(&mc->lastProcStatProbeNs, memory_order_relaxed);
    if (lastStatNs == 0ULL || nowNs < lastStatNs ||
        (nowNs - lastStatNs) >= HELIX_PROC_STAT_PROBE_INTERVAL_NS) {
        atomic_store_explicit(&mc->lastProcStatProbeNs, nowNs,
                              memory_order_relaxed);
        if (!mc->procStatProbed) {
            mc->procStatProbed = true;
            mc->procStatFd = mcOpenReadOnly("/proc/stat");
        }
        if (mc->procStatFd >= 0) {
            char pBuf[256];
            ssize_t pn = mcPreadSmall(mc->procStatFd, pBuf, sizeof(pBuf));
            uint64_t stealT = 0ULL;
            uint64_t totalT = 0ULL;
            if (pn > 0 && HelixMemoryControl_ParseLinuxProcStatSteal(
                              pBuf, (size_t)pn, &stealT, &totalT)) {
                if (mc->hasPrevProcStatSample &&
                    totalT > mc->prevProcTotalTicks) {
                    uint64_t dTotal = totalT - mc->prevProcTotalTicks;
                    uint64_t dSteal = stealT >= mc->prevProcStealTicks
                                          ? (stealT - mc->prevProcStealTicks)
                                          : 0ULL;
                    uint32_t instStealPm =
                        HelixMemoryControl_ComputeDeltaPermille(
                            dSteal, dTotal, HELIX_OVERSUB_MAX_PENALTY_PERMILLE);
                    uint32_t prevStealPm = atomic_load_explicit(
                        &mc->stealPermille, memory_order_relaxed);
                    uint32_t nextStealPm =
                        instStealPm > prevStealPm
                            ? ((prevStealPm + instStealPm + 1U) >> 1)
                            : ((prevStealPm * 3U + instStealPm) >> 2);
                    atomic_store_explicit(&mc->stealPermille, nextStealPm,
                                          memory_order_relaxed);
                }
                mc->prevProcStealTicks = stealT;
                mc->prevProcTotalTicks = totalT;
                mc->hasPrevProcStatSample = true;
            }
        }
    }

    // 3b. Linux CPU Pressure Stall Information (`cpu.pressure` when in cgroup
    //     v2, otherwise `/proc/pressure/cpu`) sampled every >= 500 ms. Catches
    //     noisy-neighbor runqueue stalls even on hosts where `/proc/stat` steal
    //     is absent or unthrottled pods share oversubscribed host cores.
    uint64_t lastCpuPsiNs =
        atomic_load_explicit(&mc->lastCpuPsiProbeNs, memory_order_relaxed);
    if (lastCpuPsiNs == 0ULL || nowNs < lastCpuPsiNs ||
        (nowNs - lastCpuPsiNs) >= HELIX_PSI_PROBE_INTERVAL_NS) {
        atomic_store_explicit(&mc->lastCpuPsiProbeNs, nowNs,
                              memory_order_relaxed);
        int cpuPsiFd = mc->cgroupCpuPressureFd;
        if (cpuPsiFd < 0) {
            // PITFALL: containers/kernels without CONFIG_PSI return ENOENT on
            // `/proc/pressure/*`; probe once lazily so quiet/non-PSI hosts
            // never pay recurring `openat` syscalls every 500 ms.
            if (!mc->procCpuPsiProbed) {
                mc->procCpuPsiProbed = true;
                mc->procCpuPsiFd = mcOpenReadOnly("/proc/pressure/cpu");
            }
            cpuPsiFd = mc->procCpuPsiFd;
        }
        if (cpuPsiFd >= 0) {
            HelixLinuxPsiSample psiSample;
            if (mcReadLinuxPsiFd(cpuPsiFd, &psiSample)) {
                HelixMemoryControl_UpdateCpuPsiSampleLocked(mc, &psiSample,
                                                            nowNs);
            }
        }
    }
#endif

    // 4. Decay transient execution-starvation EWMA smoothly back to 0 during
    //    quiet idle ticks so temporary spikes on personal devices never stick.
    if (isIdleTick) {
        uint32_t curStarve =
            atomic_load_explicit(&mc->starveEwmaPermille, memory_order_relaxed);
        if (curStarve > 0U) {
            atomic_store_explicit(&mc->starveEwmaPermille, curStarve >> 1,
                                  memory_order_relaxed);
        }
    }

    mcPublishCpuCapacity(mc, quotaMilli);
    if (quotaReprobed) {
        // Publish live atomic thread ceilings strictly AFTER `quotaCpuMilli`
        // and `effectiveCpuMilli` are updated so observers seeing raised thread
        // counts never read a stale 0.25c effective capacity.
        (void)HelixWorkers_SyncLiveThreadBudgetLocked(heap, quotaMilli,
                                                      &mc->cpuScaleUpStreak);
    }
    mcReleaseCpuProbeGuard(mc);
}

bool HelixMemoryControl_ApplySyntheticCpuQuotaForTest(HelixHeap *heap,
                                                      uint32_t quotaCpuMilli) {
    if (heap == NULL) {
        return false;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    mcAcquireCpuProbeGuard(mc);
    uint32_t effQuota = quotaCpuMilli;
    if (effQuota < HELIX_CPU_MILLI_MIN) {
        effQuota = HELIX_CPU_MILLI_MIN;
    } else if (effQuota > HELIX_CPU_MILLI_MAX) {
        effQuota = HELIX_CPU_MILLI_MAX;
    }
    int cap = mcEffectiveAffinityCap(heap, mc);
    uint32_t capMilli = (uint32_t)cap * HELIX_CPU_MILLI_PER_CORE;
    if (heap->envGcThreads == 0 && heap->envNprocsCap > 0 &&
        effQuota > capMilli) {
        effQuota = capMilli;
    }
    mcPublishCpuCapacity(mc, effQuota);
    bool scaledUp = HelixWorkers_SyncLiveThreadBudgetLocked(
        heap, effQuota, &mc->cpuScaleUpStreak);
    mcReleaseCpuProbeGuard(mc);
    return scaledUp;
}

void HelixMemoryControl_ObservePhaseEfficiency(HelixHeap *heap, uint64_t wallNs,
                                               uint64_t cpuNs,
                                               int workerCount) {
    // Only sample single-thread non-blocking coordinator compute phases so
    // `cond_wait` synchronization stalls never masquerade as CPU starvation.
    if (heap == NULL || workerCount != 1 || wallNs < 500000ULL ||
        cpuNs == 0ULL) {
        return;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    uint32_t instPm = HelixPolicy_ComputeExecutionStarvePermille(wallNs, cpuNs);
    uint32_t prev =
        atomic_load_explicit(&mc->starveEwmaPermille, memory_order_relaxed);
    uint32_t next;
    if (instPm > prev) {
        next = (prev + instPm + 1U) >> 1; // fast attack
    } else {
        next = (prev * 3U + instPm) >> 2; // smooth decay
    }
    if (next != prev) {
        atomic_store_explicit(&mc->starveEwmaPermille, next,
                              memory_order_relaxed);
        mcPublishCpuCapacity(mc, HelixMemoryControl_QuotaCpuMilli(mc));
    }
}

// =============================================================================
// Initialization, Shutdown & Async-Signal-Safe AfterForkChild
// =============================================================================
static bool mcEqualsIgnoreCase(const char *a, const char *b) {
    while (*a != '\0' && *b != '\0') {
        char ca = (*a >= 'A' && *a <= 'Z') ? (char)(*a - 'A' + 'a') : *a;
        char cb = (*b >= 'A' && *b <= 'Z') ? (char)(*b - 'A' + 'a') : *b;
        if (ca != cb) {
            return false;
        }
        a++;
        b++;
    }
    return *a == '\0' && *b == '\0';
}

static bool mcParseModeNoneEnv(void) {
    const char *mode = getenv("GC_HELIX_MODE");
    if (mode == NULL || mode[0] == '\0') {
        return false;
    }
    return mcEqualsIgnoreCase(mode, "none") ||
           mcEqualsIgnoreCase(mode, "epsilon");
}

static int8_t mcParseMuzzyDecayEnv(void) {
    const char *raw = getenv("GC_HELIX_MUZZY_DECAY");
    if (raw == NULL || raw[0] == '\0' || mcEqualsIgnoreCase(raw, "auto")) {
        return (int8_t)-1;
    }
    if (mcEqualsIgnoreCase(raw, "0") || mcEqualsIgnoreCase(raw, "false") ||
        mcEqualsIgnoreCase(raw, "off")) {
        return (int8_t)0;
    }
    if (mcEqualsIgnoreCase(raw, "1") || mcEqualsIgnoreCase(raw, "true") ||
        mcEqualsIgnoreCase(raw, "on")) {
        return (int8_t)1;
    }
    return (int8_t)-1;
}

void HelixMemoryControl_InitFromEnv(HelixHeap *heap) {
    HelixMemoryController *mc = &heap->memCtrl;
    memset(mc, 0, sizeof(*mc));
    mc->cgroupCpuMaxFd = -1;
    mc->cgroupCpuQuotaFd = -1;
    mc->cgroupCpuPeriodFd = -1;
    mc->cgroupCpuStatFd = -1;
    mc->cgroupCpuPressureFd = -1;
    mc->procStatFd = -1;
    mc->procCpuPsiFd = -1;
    mc->cgroupMemMaxFd = -1;
    mc->cgroupMemHighFd = -1;
    mc->cgroupMemCurFd = -1;
    mc->cgroupMemStatFd = -1;
    mc->cgroupMemPressureFd = -1;
    mc->procMemPsiFd = -1;
    atomic_init(&mc->rawAffinityProcs, 1);
    atomic_init(&mc->nprocsCapProcs, 0);

    bool epsMode = mcParseModeNoneEnv();
    atomic_init(&mc->epsilonMode, epsMode);

    uint64_t pretouchEnv = Parse_Env_Or_Default_Long("GC_HELIX_PRETOUCH", 1ULL);
    atomic_init(&mc->pretouchEnabled, (pretouchEnv != 0ULL) && !epsMode);
    atomic_init(&mc->muzzyDecayMode, mcParseMuzzyDecayEnv());

    uint64_t intensityPct = (uint64_t)HELIX_DEFAULT_GC_INTENSITY_PCT;
    const char *rawIntensity = getenv("GC_HELIX_INTENSITY");
    if (rawIntensity != NULL && rawIntensity[0] != '\0') {
        const char *p = rawIntensity;
        while (mcIsSpace(*p)) {
            p++;
        }
        if (*p == '-') {
            intensityPct = HELIX_MIN_GC_INTENSITY_PCT;
        } else {
            intensityPct = Parse_Long_Or_Default(
                rawIntensity, (uint64_t)HELIX_DEFAULT_GC_INTENSITY_PCT);
        }
    }
    if (intensityPct < HELIX_MIN_GC_INTENSITY_PCT) {
        intensityPct = HELIX_MIN_GC_INTENSITY_PCT;
    }
    if (intensityPct > HELIX_MAX_GC_INTENSITY_PCT) {
        intensityPct = HELIX_MAX_GC_INTENSITY_PCT;
    }
    atomic_init(&mc->targetIntensityPermille, (uint32_t)(intensityPct * 10ULL));

    uint32_t initRegions =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    size_t softMaxBytes =
        Parse_Env_Or_Default("GC_HELIX_SOFT_MAX_HEAP_SIZE", 0U);
    if (softMaxBytes > 0U) {
        atomic_init(&mc->softMaxExplicit, true);
        if (softMaxBytes < heap->minHeapSize) {
            softMaxBytes = heap->minHeapSize;
        }
        if (softMaxBytes > heap->maxHeapSize) {
            softMaxBytes = heap->maxHeapSize;
        }
        size_t softR64 = softMaxBytes >> heap->regionShift;
        if (softR64 < (size_t)initRegions) {
            softR64 = (size_t)initRegions;
        }
        if (softR64 > (size_t)heap->maxRegions) {
            softR64 = (size_t)heap->maxRegions;
        }
        atomic_init(&mc->softMaxCeilingRegions, (uint32_t)softR64);
    } else {
        atomic_init(&mc->softMaxExplicit, false);
        atomic_init(&mc->softMaxCeilingRegions, heap->maxRegions);
    }

    atomic_init(&mc->explicitMaxYoungBytes,
                Parse_Env_Or_Default("GC_HELIX_MAX_YOUNG_SIZE", 0U));
    atomic_init(&mc->containerMemLimitBytes, 0ULL);

    uint64_t nowNs = Time_current_nanos();
    atomic_init(&mc->softMaxRegions, initRegions);
    atomic_init(&mc->gcCpuIntensityPermille, 0U);
    atomic_init(&mc->freeHostMemPermille, 1000U);
    atomic_init(&mc->lastHostMemProbeNs, 0ULL);
    atomic_init(&mc->lastMemLimitProbeNs, 0ULL);
    atomic_init(&mc->memProbeBusy, false);
    atomic_init(&mc->hasCgroupMemCurrent, false);
    atomic_init(&mc->gcCpuTimeNs, 0ULL);
    atomic_init(&mc->lastControlWallNs, nowNs);
    atomic_init(&mc->lastControlGcCpuNs, 0ULL);
    atomic_init(&mc->lastControlStallNs, 0ULL);
    atomic_init(&mc->controlMetricsBusy, false);
    atomic_init(&mc->allocEnvRateBps, 0ULL);
    atomic_init(&mc->promoEnvRateBps, 0ULL);
    atomic_init(&mc->pulseHoldTicks, 0U);
    atomic_init(&mc->promoHoldTicks, 0U);
    atomic_init(&mc->allocHoldTicks, 0U);
    atomic_init(&mc->piIntegralPermille, 0);
    // Initialize unpopulated ring slots to `0U` (NOT `250U`): readers guard
    // with `consMarkRingIdx > 0U`, so seeding `250U` poisoned
    // `RollingMax4U32` on Old GC #1..#3 with a phantom 25% `oldScanBps`
    // promotion floor and triggered spurious proactive heap growth right after
    // Old GC #1 on low-promotion services.
    for (int ci = 0; ci < 4; ci++) {
        atomic_init(&mc->consMarkRingPm[ci], 0U);
    }
    atomic_init(&mc->consMarkRingIdx, 0U);
    atomic_init(&mc->memoryPressurePermille, 0U);
    atomic_init(&mc->lastSoftMaxOldGcCount, UINT64_MAX);
    atomic_init(&mc->softMaxOldRetryMinRegions, 0U);
    atomic_init(&mc->pretouchedRegions, 0ULL);
    atomic_init(&mc->madvCollapseAttempts, 0ULL);
    atomic_init(&mc->madvCollapseSuccesses, 0ULL);
    atomic_init(&mc->oldThpCollapsedBlocks, 0ULL);
    atomic_init(&mc->oldThpCollapseCursor, 0U);
    atomic_init(&mc->goodNeighborBackoffs, 0ULL);
    atomic_init(&mc->pretouchPendingRange,
                HelixMemoryControl_PackPretouchRange(initRegions, initRegions));
    atomic_init(&mc->quotaCpuMilli, HELIX_CPU_MILLI_PER_CORE);
    atomic_init(&mc->oversubPenaltyPermille, 0U);
    atomic_init(&mc->effectiveCpuMilli, HELIX_CPU_MILLI_PER_CORE);
    atomic_init(&mc->cfsThrottlePermille, 0U);
    atomic_init(&mc->stealPermille, 0U);
    atomic_init(&mc->starveEwmaPermille, 0U);
    atomic_init(&mc->cpuPsiSomePermille, 0U);
    atomic_init(&mc->memPsiSomePermille, 0U);
    atomic_init(&mc->memPsiFullPermille, 0U);
    atomic_init(&mc->hasCfsBandwidthQuota, false);
    atomic_init(&mc->cpuOversubBusy, false);
    atomic_init(&mc->lastCpuQuotaProbeNs, 0ULL);
    atomic_init(&mc->lastOversubProbeNs, 0ULL);
    atomic_init(&mc->lastProcStatProbeNs, 0ULL);
    atomic_init(&mc->lastCpuPsiProbeNs, 0ULL);
    atomic_init(&mc->lastMemPsiProbeNs, 0ULL);
    atomic_init(&mc->cgroupMemInitState, 0);
}

static void mcCloseCachedFds(HelixMemoryController *mc, int finalMemState) {
#ifndef _WIN32
    if (mc->cgroupCpuMaxFd >= 0) {
        close(mc->cgroupCpuMaxFd);
        mc->cgroupCpuMaxFd = -1;
    }
    if (mc->cgroupCpuQuotaFd >= 0) {
        close(mc->cgroupCpuQuotaFd);
        mc->cgroupCpuQuotaFd = -1;
    }
    if (mc->cgroupCpuPeriodFd >= 0) {
        close(mc->cgroupCpuPeriodFd);
        mc->cgroupCpuPeriodFd = -1;
    }
    if (mc->cgroupCpuStatFd >= 0) {
        close(mc->cgroupCpuStatFd);
        mc->cgroupCpuStatFd = -1;
    }
    if (mc->cgroupCpuPressureFd >= 0) {
        close(mc->cgroupCpuPressureFd);
        mc->cgroupCpuPressureFd = -1;
    }
    if (mc->procStatFd >= 0) {
        close(mc->procStatFd);
        mc->procStatFd = -1;
    }
    if (mc->procCpuPsiFd >= 0) {
        close(mc->procCpuPsiFd);
        mc->procCpuPsiFd = -1;
    }
    if (mc->cgroupMemMaxFd >= 0) {
        close(mc->cgroupMemMaxFd);
        mc->cgroupMemMaxFd = -1;
    }
    if (mc->cgroupMemHighFd >= 0) {
        close(mc->cgroupMemHighFd);
        mc->cgroupMemHighFd = -1;
    }
    if (mc->cgroupMemCurFd >= 0) {
        close(mc->cgroupMemCurFd);
        mc->cgroupMemCurFd = -1;
    }
    if (mc->cgroupMemStatFd >= 0) {
        close(mc->cgroupMemStatFd);
        mc->cgroupMemStatFd = -1;
    }
    if (mc->cgroupMemPressureFd >= 0) {
        close(mc->cgroupMemPressureFd);
        mc->cgroupMemPressureFd = -1;
    }
    if (mc->procMemPsiFd >= 0) {
        close(mc->procMemPsiFd);
        mc->procMemPsiFd = -1;
    }
#else
    (void)mc;
#endif
    mc->cgroupCpuProbed = false;
    mc->procStatProbed = false;
    mc->procCpuPsiProbed = false;
    mc->procMemPsiProbed = false;
    mc->hasCachedCpuQuota = false;
    mc->hasPrevCfsSample = false;
    mc->hasPrevProcStatSample = false;
    mc->hasPrevCpuPsiSample = false;
    mc->hasPrevMemPsiSample = false;
    atomic_store_explicit(&mc->hasCgroupMemCurrent, false,
                          memory_order_release);
    atomic_store_explicit(&mc->cgroupMemInitState, finalMemState,
                          memory_order_release);
}

void HelixMemoryControl_Shutdown(HelixHeap *heap) {
    if (heap == NULL) {
        return;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    // Called strictly after bgThread, oldBgThread, and all GC workers have
    // been joined; acquire both probe guards and mark cgroupMemInitState = 3
    // so no late probe races with close() or re-opens fds.
    mcAcquireCpuProbeGuard(mc);
    mcAcquireMemProbeGuard(mc);
    mcCloseCachedFds(mc, 3);
    mcReleaseMemProbeGuard(mc);
    mcReleaseCpuProbeGuard(mc);
}

void HelixMemoryControl_AfterForkChild(HelixHeap *heap) {
    if (heap == NULL) {
        return;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    mcCloseCachedFds(mc, 0);
    atomic_store_explicit(&mc->containerMemLimitBytes, 0ULL,
                          memory_order_relaxed);
    uint64_t nowNs = Time_current_nanos();
    atomic_store_explicit(&mc->gcCpuTimeNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mc->lastControlWallNs, nowNs, memory_order_relaxed);
    atomic_store_explicit(&mc->lastControlGcCpuNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mc->lastControlStallNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mc->controlMetricsBusy, false, memory_order_relaxed);
    atomic_store_explicit(&mc->allocEnvRateBps, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mc->promoEnvRateBps, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mc->pulseHoldTicks, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->promoHoldTicks, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->allocHoldTicks, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->piIntegralPermille, 0, memory_order_relaxed);
    for (int ci = 0; ci < 4; ci++) {
        atomic_store_explicit(&mc->consMarkRingPm[ci], 0U,
                              memory_order_relaxed);
    }
    atomic_store_explicit(&mc->consMarkRingIdx, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->memoryPressurePermille, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->cpuOversubBusy, false, memory_order_relaxed);
    atomic_store_explicit(&mc->memProbeBusy, false, memory_order_relaxed);
    atomic_store_explicit(&mc->oversubPenaltyPermille, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->cfsThrottlePermille, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->stealPermille, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->starveEwmaPermille, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->cpuPsiSomePermille, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->memPsiSomePermille, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->memPsiFullPermille, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->lastCpuQuotaProbeNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mc->lastOversubProbeNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mc->lastProcStatProbeNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mc->lastCpuPsiProbeNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mc->lastMemPsiProbeNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mc->effectiveCpuMilli,
                          HelixMemoryControl_QuotaCpuMilli(mc),
                          memory_order_relaxed);
    atomic_store_explicit(&mc->lastSoftMaxOldGcCount, UINT64_MAX,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->softMaxOldRetryMinRegions, 0U,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->lastHostMemProbeNs, 0ULL, memory_order_relaxed);
    atomic_store_explicit(&mc->lastMemLimitProbeNs, 0ULL, memory_order_relaxed);
    uint32_t comm = HelixHeap_CommittedRegions(heap);
    atomic_store_explicit(&mc->pretouchPendingRange,
                          HelixMemoryControl_PackPretouchRange(comm, comm),
                          memory_order_release);
}

// =============================================================================
// Host & Cgroup Available Memory Probe (50 ms Cached, Zero Heap Allocation)
// =============================================================================
static uint32_t mcRatioPermille(uint64_t avail, uint64_t total) {
    if (total == 0ULL || avail >= total) {
        return 1000U;
    }
    if (avail > (UINT64_MAX / 1000ULL)) {
        uint64_t denom = total / 1000ULL;
        if (denom == 0ULL) {
            return 1000U;
        }
        uint64_t pm = avail / denom;
        return pm > 1000ULL ? 1000U : (uint32_t)pm;
    }
    return (uint32_t)((avail * 1000ULL) / total);
}

static uint32_t mcReadHostFreeMemPermilleLocked(HelixHeap *heap,
                                                uint64_t nowNs) {
#if defined(__linux__)
    HelixMemoryController *mc = &heap->memCtrl;
    int st =
        atomic_load_explicit(&mc->cgroupMemInitState, memory_order_acquire);
    uint64_t lastLimNs =
        atomic_load_explicit(&mc->lastMemLimitProbeNs, memory_order_relaxed);
    bool needHierarchyReprobe =
        (st == 0) || (st == 2 && (lastLimNs == 0ULL || nowNs < lastLimNs ||
                                  (nowNs - lastLimNs) >=
                                      HELIX_CPU_QUOTA_REPROBE_INTERVAL_NS));
    if (needHierarchyReprobe) {
        (void)mcRefreshLinuxCgroupMemLocked(heap, nowNs);
    } else if (st == 2 && mc->cgroupMemCurFd >= 0 &&
               (mc->cgroupMemMaxFd >= 0 || mc->cgroupMemHighFd >= 0)) {
        // Between 2s hierarchy re-probes, re-read live `memory.max` +
        // `memory.high` (or v1 `memory.limit_in_bytes`) via zero-alloc `pread`.
        uint64_t maxVal = 0ULL;
        bool hasMax = false;
        if (mc->cgroupMemMaxFd >= 0) {
            char maxBuf[64];
            ssize_t mnLim =
                mcPreadSmall(mc->cgroupMemMaxFd, maxBuf, sizeof(maxBuf));
            if (mnLim > 0 && HelixMemoryControl_ParseCgroupMemoryValue(
                                 maxBuf, (size_t)mnLim, &maxVal)) {
                hasMax = true;
            }
        }
        uint64_t highVal = 0ULL;
        bool hasHigh = false;
        if (mc->cgroupMemIsV2 && mc->cgroupMemHighFd >= 0) {
            char highBuf[64];
            ssize_t hnLim =
                mcPreadSmall(mc->cgroupMemHighFd, highBuf, sizeof(highBuf));
            if (hnLim > 0 && HelixMemoryControl_ParseCgroupMemoryValue(
                                 highBuf, (size_t)hnLim, &highVal)) {
                hasHigh = true;
            }
        }
        uint64_t liveLim = HelixMemoryControl_SelectTightestMemLimit(
            maxVal, hasMax, highVal, hasHigh);
        uint64_t prevLim = atomic_load_explicit(&mc->containerMemLimitBytes,
                                                memory_order_relaxed);
        if (liveLim == 0ULL && prevLim > 0ULL) {
            (void)mcRefreshLinuxCgroupMemLocked(heap, nowNs);
        } else {
            atomic_store_explicit(&mc->containerMemLimitBytes, liveLim,
                                  memory_order_release);
            if (liveLim != prevLim) {
                mcApplyDynamicContainerSoftMax(heap, liveLim);
            }
        }
    }

    uint32_t rawPm = 1000U;
    bool gotRawPm = false;
    if (atomic_load_explicit(&mc->cgroupMemInitState, memory_order_acquire) ==
            2 &&
        mc->cgroupMemCurFd >= 0) {
        uint64_t lim = atomic_load_explicit(&mc->containerMemLimitBytes,
                                            memory_order_acquire);
        if (lim > 0ULL) {
            char buf[64];
            ssize_t n = mcPreadSmall(mc->cgroupMemCurFd, buf, sizeof(buf));
            uint64_t cur = 0ULL;
            if (n > 0) {
                size_t pos = 0U;
                if (mcParseU64Span(buf, (size_t)n, &pos, &cur)) {
                    // On cgroup v2, subtract reclaimable `inactive_file` page
                    // cache from `memory.current` using streaming line scan so
                    // large `memory.stat` files (> 4096B) never truncate.
                    if (mc->cgroupMemIsV2 && mc->cgroupMemStatFd >= 0) {
                        uint64_t inactiveFile = 0ULL;
                        if (mcReadCgroupV2InactiveFileFd(mc->cgroupMemStatFd,
                                                         &inactiveFile)) {
                            cur = (cur > inactiveFile) ? (cur - inactiveFile)
                                                       : 0ULL;
                        }
                    }
                    rawPm = (cur >= lim) ? 0U : mcRatioPermille(lim - cur, lim);
                    gotRawPm = true;
                }
            }
        }
    }
    if (!gotRawPm) {
        char miBuf[2048];
        ssize_t mn = mcReadFileSmall("/proc/meminfo", miBuf, sizeof(miBuf));
        if (mn > 0) {
            uint64_t totalKb = 0ULL;
            uint64_t availKb = 0ULL;
            bool hasTotal = false;
            bool hasAvail = false;
            char *line = miBuf;
            char *end = miBuf + mn;
            while (line < end && !(hasTotal && hasAvail)) {
                char *nl = (char *)memchr(line, '\n', (size_t)(end - line));
                size_t lLen =
                    (nl != NULL) ? (size_t)(nl - line) : (size_t)(end - line);
                if (!hasTotal && lLen > 9U &&
                    memcmp(line, "MemTotal:", 9) == 0) {
                    size_t p = 9U;
                    hasTotal = mcParseU64Span(line, lLen, &p, &totalKb);
                } else if (!hasAvail && lLen > 13U &&
                           memcmp(line, "MemAvailable:", 13) == 0) {
                    size_t p = 13U;
                    hasAvail = mcParseU64Span(line, lLen, &p, &availKb);
                }
                if (nl == NULL) {
                    break;
                }
                line = nl + 1;
            }
            if (hasTotal && hasAvail && totalKb > 0ULL) {
                rawPm = mcRatioPermille(availKb, totalKb);
                gotRawPm = true;
            }
        }
    }
    if (!gotRawPm) {
        size_t total = getMemorySize();
        size_t avail = getFreeMemorySize();
        if (total > 0U && avail > 0U) {
            rawPm = mcRatioPermille((uint64_t)avail, (uint64_t)total);
        }
    }
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    // Sample Linux memory PSI (`memory.pressure` in cgroup v2, otherwise
    // `/proc/pressure/memory`) every >= 500 ms to catch page-cache thrashing,
    // swap stalls, and cloud hypervisor ballooning before OOM.
    uint64_t lastMemPsiNs =
        atomic_load_explicit(&mc->lastMemPsiProbeNs, memory_order_relaxed);
    if (lastMemPsiNs == 0ULL || nowNs < lastMemPsiNs ||
        (nowNs - lastMemPsiNs) >= HELIX_PSI_PROBE_INTERVAL_NS) {
        atomic_store_explicit(&mc->lastMemPsiProbeNs, nowNs,
                              memory_order_relaxed);
        int memPsiFd = mc->cgroupMemPressureFd;
        if (memPsiFd < 0) {
            if (!mc->procMemPsiProbed) {
                mc->procMemPsiProbed = true;
                mc->procMemPsiFd = mcOpenReadOnly("/proc/pressure/memory");
            }
            memPsiFd = mc->procMemPsiFd;
        }
        if (memPsiFd >= 0) {
            HelixLinuxPsiSample psiSample;
            if (mcReadLinuxPsiFd(memPsiFd, &psiSample)) {
                HelixMemoryControl_UpdateMemPsiSampleLocked(mc, &psiSample,
                                                            nowNs);
            }
        }
    }
#endif
    return HelixMemoryControl_ApplyMemoryPsiToFreePermille(
        rawPm,
        atomic_load_explicit(&mc->memPsiSomePermille, memory_order_relaxed),
        atomic_load_explicit(&mc->memPsiFullPermille, memory_order_relaxed));
#elif defined(__APPLE__)
    (void)heap;
    (void)nowNs;
    size_t total = getMemorySize();
    if (total == 0U) {
        return 1000U;
    }
    int pressureLevel = 1;
    size_t plLen = sizeof(pressureLevel);
    if (sysctlbyname("kern.memorystatus_vm_pressure_level", &pressureLevel,
                     &plLen, NULL, 0) == 0) {
        if (pressureLevel >= 4) {
            return 0U;
        }
        if (pressureLevel >= 2) {
            return 80U;
        }
    }
    uint64_t availPages = 0ULL;
    const char *keys[4] = {"vm.page_free_count", "vm.page_speculative_count",
                           "vm.page_purgeable_count",
                           "vm.page_pageable_external_count"};
    bool anyRead = false;
    for (int i = 0; i < 4; i++) {
        uint32_t v = 0U;
        size_t vLen = sizeof(v);
        if (sysctlbyname(keys[i], &v, &vLen, NULL, 0) == 0) {
            availPages += (uint64_t)v;
            anyRead = true;
        }
    }
    if (!anyRead) {
        return 1000U;
    }
    uint64_t pageSize = (uint64_t)getPageSize();
    uint64_t availBytes = availPages * pageSize;
    return mcRatioPermille(availBytes, (uint64_t)total);
#elif defined(_WIN32)
    (void)nowNs;
    uint32_t bestPm = 1000U;
    MEMORYSTATUSEX st;
    st.dwLength = sizeof(st);
    if (GlobalMemoryStatusEx(&st) && st.ullTotalPhys > 0ULL) {
        bestPm = mcRatioPermille(st.ullAvailPhys, st.ullTotalPhys);
    }
    uint64_t prevWinLim =
        heap != NULL
            ? atomic_load_explicit(&heap->memCtrl.containerMemLimitBytes,
                                   memory_order_relaxed)
            : 0ULL;
    uint64_t jobLim = 0ULL;
    if (mcProbeWindowsJobMemLimit(&jobLim)) {
        if (heap != NULL) {
            atomic_store_explicit(&heap->memCtrl.containerMemLimitBytes, jobLim,
                                  memory_order_release);
            atomic_store_explicit(&heap->memCtrl.lastMemLimitProbeNs, nowNs,
                                  memory_order_relaxed);
            atomic_store_explicit(&heap->memCtrl.cgroupMemInitState, 2,
                                  memory_order_release);
            if (jobLim != prevWinLim) {
                mcApplyDynamicContainerSoftMax(heap, jobLim);
            }
        }
        PROCESS_MEMORY_COUNTERS pmc;
        memset(&pmc, 0, sizeof(pmc));
        pmc.cb = sizeof(pmc);
        if (GetProcessMemoryInfo(GetCurrentProcess(), &pmc, sizeof(pmc))) {
            uint64_t used = pmc.PagefileUsage > 0U
                                ? (uint64_t)pmc.PagefileUsage
                                : (uint64_t)pmc.WorkingSetSize;
            uint32_t jobPm =
                used >= jobLim ? 0U : mcRatioPermille(jobLim - used, jobLim);
            if (jobPm < bestPm) {
                bestPm = jobPm;
            }
        }
    } else if (heap != NULL) {
        atomic_store_explicit(&heap->memCtrl.containerMemLimitBytes, 0ULL,
                              memory_order_release);
        atomic_store_explicit(&heap->memCtrl.lastMemLimitProbeNs, nowNs,
                              memory_order_relaxed);
        atomic_store_explicit(&heap->memCtrl.cgroupMemInitState, 2,
                              memory_order_release);
        if (prevWinLim != 0ULL) {
            mcApplyDynamicContainerSoftMax(heap, 0ULL);
        }
    }
    return bestPm;
#else
    (void)heap;
    (void)nowNs;
    (void)mcRatioPermille;
    return 1000U;
#endif
}

uint32_t HelixMemoryControl_QueryFreeHostMemPermille(HelixHeap *heap) {
    if (heap == NULL) {
        return 1000U;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    uint64_t nowNs = Time_current_nanos();
    uint64_t lastNs =
        atomic_load_explicit(&mc->lastHostMemProbeNs, memory_order_acquire);
    if (lastNs != 0ULL && nowNs >= lastNs && (nowNs - lastNs) < 50000000ULL) {
        return atomic_load_explicit(&mc->freeHostMemPermille,
                                    memory_order_relaxed);
    }
    if (atomic_exchange_explicit(&mc->memProbeBusy, true,
                                 memory_order_acq_rel)) {
        if (lastNs != 0ULL) {
            return atomic_load_explicit(&mc->freeHostMemPermille,
                                        memory_order_relaxed);
        }
        mcAcquireMemProbeGuard(mc);
        uint64_t refreshedNs =
            atomic_load_explicit(&mc->lastHostMemProbeNs, memory_order_acquire);
        if (refreshedNs != 0ULL && nowNs >= refreshedNs &&
            (nowNs - refreshedNs) < 50000000ULL) {
            uint32_t cachedPm = atomic_load_explicit(&mc->freeHostMemPermille,
                                                     memory_order_relaxed);
            mcReleaseMemProbeGuard(mc);
            return cachedPm;
        }
    }
    uint32_t pm = mcReadHostFreeMemPermilleLocked(heap, nowNs);
    atomic_store_explicit(&mc->freeHostMemPermille, pm, memory_order_relaxed);
    atomic_store_explicit(&mc->lastHostMemProbeNs, nowNs, memory_order_release);
    mcReleaseMemProbeGuard(mc);
    return pm;
}

bool HelixMemoryControl_HasActiveCgroupMemLimit(HelixHeap *heap) {
#if (defined(__linux__) || defined(_WIN32)) &&                                 \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (heap == NULL) {
        return false;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    int st =
        atomic_load_explicit(&mc->cgroupMemInitState, memory_order_acquire);
    if (st == 3) {
        return false;
    }
    uint64_t nowNs = Time_current_nanos();
    uint64_t lastLimNs =
        atomic_load_explicit(&mc->lastMemLimitProbeNs, memory_order_relaxed);
    bool needProbe =
        (st == 0) || (st == 2 && (lastLimNs == 0ULL || nowNs < lastLimNs ||
                                  (nowNs - lastLimNs) >=
                                      HELIX_CPU_QUOTA_REPROBE_INTERVAL_NS));
    if (needProbe) {
        bool acquired = false;
        if (st == 0) {
            mcAcquireMemProbeGuard(mc);
            acquired = true;
        } else if (!atomic_exchange_explicit(&mc->memProbeBusy, true,
                                             memory_order_acq_rel)) {
            acquired = true;
        }
        if (acquired) {
#if defined(__linux__)
            (void)mcRefreshLinuxCgroupMemLocked(heap, nowNs);
#elif defined(_WIN32)
            uint64_t prevLim = atomic_load_explicit(&mc->containerMemLimitBytes,
                                                    memory_order_relaxed);
            uint64_t jobLim = 0ULL;
            (void)mcProbeWindowsJobMemLimit(&jobLim);
            atomic_store_explicit(&mc->containerMemLimitBytes, jobLim,
                                  memory_order_release);
            atomic_store_explicit(&mc->lastMemLimitProbeNs, nowNs,
                                  memory_order_relaxed);
            atomic_store_explicit(&mc->cgroupMemInitState, 2,
                                  memory_order_release);
            if (jobLim != prevLim) {
                mcApplyDynamicContainerSoftMax(heap, jobLim);
            }
#endif
            mcReleaseMemProbeGuard(mc);
        }
        st =
            atomic_load_explicit(&mc->cgroupMemInitState, memory_order_acquire);
    }
    if (st != 2) {
        return false;
    }
    uint64_t cgLim =
        atomic_load_explicit(&mc->containerMemLimitBytes, memory_order_acquire);
    if (cgLim == 0ULL) {
        return false;
    }
#ifdef __linux__
    if (!atomic_load_explicit(&mc->hasCgroupMemCurrent, memory_order_acquire)) {
        return false;
    }
#endif
    uint64_t hostMem64 = mcGetHostTotalMemBytes64();
    if (hostMem64 > 0ULL && cgLim >= hostMem64) {
        return false;
    }
    return true;
#else
    (void)heap;
    return false;
#endif
}

bool HelixMemoryControl_ShouldBypassMuzzyDecay(HelixHeap *heap) {
    if (heap == NULL) {
        return false;
    }
    int mode = HelixMemoryControl_MuzzyDecayMode(&heap->memCtrl);
    if (mode == 0) {
        return true;
    }
    if (mode > 0) {
        return false;
    }
    uint32_t freePm = HelixMemoryControl_QueryFreeHostMemPermille(heap);
    bool hasCg = HelixMemoryControl_HasActiveCgroupMemLimit(heap);
    return HelixMemoryControl_ShouldBypassMuzzyPure(mode, hasCg, freePm);
}

uint32_t HelixMemoryControl_PulseHoldFloorPermille(HelixHeap *heap) {
    if (heap != NULL && HelixMemoryControl_HasActiveCgroupMemLimit(heap)) {
        return HELIX_PULSE_HOLD_CGROUP_FREE_PERMILLE;
    }
    return HELIX_PULSE_HOLD_HOST_FREE_PERMILLE;
}

static inline void mcDecrementAtomicU32IfPos(_Atomic(uint32_t) *slot) {
    uint32_t cur = atomic_load_explicit(slot, memory_order_relaxed);
    while (cur > 0U) {
        if (atomic_compare_exchange_weak_explicit(slot, &cur, cur - 1U,
                                                  memory_order_relaxed,
                                                  memory_order_relaxed)) {
            break;
        }
    }
}

// =============================================================================
// Closed-Loop Controller Updates (Post-GC Cycle & Idle Tick)
// =============================================================================
void HelixMemoryControl_OnGcCycleEnd(HelixHeap *heap, bool isOldGc,
                                     uint64_t cycleStartNs, uint64_t cycleEndNs,
                                     uint32_t reclaimedRegions) {
    if (heap == NULL || HelixMemoryControl_IsEpsilon(&heap->memCtrl)) {
        return;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    HelixMemoryControl_RefreshCpuCapacity(heap, false);
    uint32_t nextEwma =
        atomic_load_explicit(&mc->gcCpuIntensityPermille, memory_order_acquire);
    uint32_t instPm = 0U;
    bool updatedMetrics = false;
    bool hadAllocStall = false;
    if (!atomic_exchange_explicit(&mc->controlMetricsBusy, true,
                                  memory_order_acq_rel)) {
        uint64_t prevWallNs =
            atomic_load_explicit(&mc->lastControlWallNs, memory_order_relaxed);
        uint64_t curCpuNs =
            atomic_load_explicit(&mc->gcCpuTimeNs, memory_order_acquire);
        uint64_t prevCpuNs =
            atomic_load_explicit(&mc->lastControlGcCpuNs, memory_order_relaxed);
        // Drop out-of-order concurrent cycle completion timestamps rather than
        // synthesizing a tiny denominator that saturates GC intensity to 100%.
        // Also defer EWMA/PI updates across degenerate sub-window back-to-back
        // completions (`deltaWallNs < HELIX_CONTROL_MIN_WINDOW_NS`, e.g. a fast
        // Old GC finishing ~1–5 ms after Young GC) whenever monotonic thread
        // CPU accounting is active (`curCpuNs > 0`) and zero allocation stalls
        // occurred (`deltaStallNs == 0`). Leaving `lastControlWallNs` and
        // `lastControlGcCpuNs` untouched guarantees every nanosecond of the
        // deferred GC's CPU time stays accumulated in `curCpuNs - prevCpuNs`
        // for the next >= 25 ms window (zero dropped work, zero aliasing
        // spikes), while any allocation stall (`deltaStallNs > 0`) bypasses
        // the window immediately for 0 ms emergency response.
        if (cycleEndNs > prevWallNs) {
            uint64_t deltaWallNs = cycleEndNs - prevWallNs;
            uint64_t curStallNs = atomic_load_explicit(&heap->allocStallTotalNs,
                                                       memory_order_relaxed);
            uint64_t prevStallNs = atomic_load_explicit(&mc->lastControlStallNs,
                                                        memory_order_relaxed);
            uint64_t deltaStallNs =
                curStallNs > prevStallNs ? (curStallNs - prevStallNs) : 0ULL;
            if (deltaStallNs > 0ULL) {
                hadAllocStall = true;
            }
            if (prevWallNs == 0ULL || curCpuNs == 0ULL || deltaStallNs > 0ULL ||
                deltaWallNs >= HELIX_CONTROL_MIN_WINDOW_NS) {
                atomic_store_explicit(&mc->lastControlWallNs, cycleEndNs,
                                      memory_order_relaxed);
                if (curCpuNs > prevCpuNs) {
                    atomic_store_explicit(&mc->lastControlGcCpuNs, curCpuNs,
                                          memory_order_relaxed);
                }
                uint64_t cycleWallNs = (cycleEndNs > cycleStartNs)
                                           ? (cycleEndNs - cycleStartNs)
                                           : 100000ULL;
                if (deltaWallNs < cycleWallNs) {
                    deltaWallNs = cycleWallNs;
                }
                // Use measured worker+coordinator CLOCK_THREAD_CPUTIME_ID; only
                // fall back to cycle wall time if the platform thread CPU clock
                // is unavailable (`curCpuNs == 0`).
                uint64_t deltaCpuNs =
                    (curCpuNs > 0ULL)
                        ? ((curCpuNs > prevCpuNs) ? (curCpuNs - prevCpuNs)
                                                  : 0ULL)
                        : cycleWallNs;

                // Law 3 + Dimensionally Exact Stall-Inclusive TCP:
                // Combine GC worker CPU time with per-mutator allocation-stall
                // wall fraction scaled to `min(activeMutators, m_eff / 1000)`
                // without double-dividing by `mutCount` on multi-core hosts.
                if (curStallNs > prevStallNs) {
                    atomic_store_explicit(&mc->lastControlStallNs, curStallNs,
                                          memory_order_relaxed);
                }
                size_t mutCount = atomic_load_explicit(
                    &heap->lastStwMutatorCount, memory_order_relaxed);
                uint32_t effCpuMilli = HelixMemoryControl_EffectiveCpuMilli(mc);
                uint64_t tcpWorkNs = HelixPolicy_ComputeStallInclusiveTcpWorkNs(
                    deltaCpuNs, deltaStallNs, mutCount, effCpuMilli);
                instPm = HelixPolicy_ComputeGcIntensityPermille(
                    tcpWorkNs, deltaWallNs, mutCount, effCpuMilli);
                uint32_t prevEwma = atomic_load_explicit(
                    &mc->gcCpuIntensityPermille, memory_order_relaxed);
                nextEwma = (prevEwma == 0U)
                               ? instPm
                               : (uint32_t)(((uint64_t)prevEwma * 3ULL +
                                             (uint64_t)instPm) >>
                                            2);
                atomic_store_explicit(&mc->gcCpuIntensityPermille, nextEwma,
                                      memory_order_release);
                updatedMetrics = true;
            }
        }
        atomic_store_explicit(&mc->controlMetricsBusy, false,
                              memory_order_release);
    }

    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t minR = (uint32_t)(heap->minHeapSize >> heap->regionShift);
    uint32_t usedR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    if (usedR > committed) {
        usedR = committed;
    }
    uint32_t freeHostPm = HelixMemoryControl_QueryFreeHostMemPermille(heap);
    if (freeHostPm < HELIX_GOOD_NEIGHBOR_FREE_PERMILLE) {
        atomic_fetch_add_explicit(&mc->goodNeighborBackoffs, 1ULL,
                                  memory_order_relaxed);
    }
    uint32_t holdFloorPm = HelixMemoryControl_PulseHoldFloorPermille(heap);

    uint64_t peakUsed64 = (uint64_t)usedR + (uint64_t)reclaimedRegions;
    uint32_t peakUsed =
        peakUsed64 > (uint64_t)committed ? committed : (uint32_t)peakUsed64;
    HelixSoftMaxInput sIn = {
        .committed = committed,
        .curSoftMax = 0U,
        .minRegions = minR,
        .softMaxCeiling = HelixMemoryControl_SoftMaxCeiling(mc),
        .maxRegions = heap->maxRegions,
        .usedRegions = usedR,
        .peakUsedRegions = peakUsed,
        .gcIntensityPermille = nextEwma,
        .targetIntensityPermille =
            HelixMemoryControl_TargetIntensityPermille(mc),
        .youngSurvivalPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPermille, memory_order_relaxed),
        .youngAllocRateBps = atomic_load_explicit(&heap->youngAllocRateBps,
                                                  memory_order_relaxed),
        .regionSize = heap->regionSize,
        .freeHostMemPermille = freeHostPm,
        .isOldGc = isOldGc ? 1U : 0U,
        .isIdleTick = 0U,
    };
    uint32_t holdTicks =
        atomic_load_explicit(&mc->pulseHoldTicks, memory_order_relaxed);
    if (freeHostPm < holdFloorPm) {
        if (holdTicks > 0U) {
            atomic_store_explicit(&mc->pulseHoldTicks, 0U,
                                  memory_order_relaxed);
            holdTicks = 0U;
        }
        atomic_store_explicit(&mc->promoHoldTicks, 0U, memory_order_relaxed);
        atomic_store_explicit(&mc->allocHoldTicks, 0U, memory_order_relaxed);
    }
    // Combine baseline heuristic with MemBalancer square-root headroom +
    // 4-cycle rolling-max `consMark` floor (active strictly during pulse hold
    // or above-target GC intensity) + conditional-clamping anti-windup PI.
    uint32_t eagerLeafR = HelixHeap_YoungEagerLeafRegions(heap);
    uint32_t rawOldR =
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    uint32_t liveOldR = rawOldR > eagerLeafR ? (rawOldR - eagerLeafR) : 0U;
    uint32_t nurseryR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) +
        eagerLeafR;
    if (reclaimedRegions > nurseryR) {
        nurseryR = reclaimedRegions;
    }
    uint32_t reserveR = HelixHeap_MinFreeReserveRegions(heap);
    uint64_t envPromoBps =
        atomic_load_explicit(&mc->promoEnvRateBps, memory_order_relaxed);
    uint64_t rawPromoBps =
        atomic_load_explicit(&heap->promotionRateBps, memory_order_relaxed);
    if (rawPromoBps > envPromoBps) {
        envPromoBps = rawPromoBps;
    }
    uint64_t oldScanBps =
        atomic_load_explicit(&heap->oldScanRateBps, memory_order_relaxed);
    if ((holdTicks > 0U || nextEwma > sIn.targetIntensityPermille) &&
        atomic_load_explicit(&mc->consMarkRingIdx, memory_order_relaxed) > 0U &&
        oldScanBps > 0ULL) {
        uint32_t peakConsPm = HelixPolicy_RollingMax4U32(
            atomic_load_explicit(&mc->consMarkRingPm[0], memory_order_relaxed),
            atomic_load_explicit(&mc->consMarkRingPm[1], memory_order_relaxed),
            atomic_load_explicit(&mc->consMarkRingPm[2], memory_order_relaxed),
            atomic_load_explicit(&mc->consMarkRingPm[3], memory_order_relaxed));
        // The peak is 0 as long as the program promotes less than one per mille
        // of what an old cycle scans in the same time.
        uint64_t consFloorBps =
            (peakConsPm == 0U ||
             oldScanBps <= (UINT64_MAX / (uint64_t)peakConsPm))
                ? ((oldScanBps * (uint64_t)peakConsPm) / 1000ULL)
                : ((oldScanBps / 1000ULL) * (uint64_t)peakConsPm);
        if (consFloorBps > envPromoBps) {
            envPromoBps = consFloorBps;
        }
    }
    uint32_t mbBaseR = HelixPolicy_ComputeMemBalancerBaseRegions(
        liveOldR, envPromoBps, oldScanBps, sIn.targetIntensityPermille,
        reserveR, nurseryR);
    uint32_t initEffCeiling =
        (sIn.maxRegions > 0U && sIn.maxRegions < sIn.softMaxCeiling)
            ? sIn.maxRegions
            : sIn.softMaxCeiling;
    uint32_t freePost =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint64_t activeStalls64 =
        atomic_load_explicit(&heap->stalledMutators, memory_order_relaxed);
    uint32_t activeStalls = (activeStalls64 > (uint64_t)UINT32_MAX)
                                ? UINT32_MAX
                                : (uint32_t)activeStalls64;
    bool anyAllocStall = hadAllocStall || (activeStalls > 0U);
    uint32_t stallSignal =
        anyAllocStall ? (activeStalls > 0U ? activeStalls : 1U) : 0U;
    uint32_t oldTrigPm = 650U;
    if (heap->oldTriggerRatio > 0.0 && heap->oldTriggerRatio <= 1.0) {
        oldTrigPm = (uint32_t)(heap->oldTriggerRatio * 1000.0 + 0.5);
        if (oldTrigPm == 0U) {
            oldTrigPm = 1U;
        }
    }
    uint32_t targetPmEff = sIn.targetIntensityPermille > 0U
                               ? sIn.targetIntensityPermille
                               : (HELIX_DEFAULT_GC_INTENSITY_PCT * 10U);
    if (targetPmEff > 1000U) {
        targetPmEff = 1000U;
    }
    bool oldReliefReanchor =
        isOldGc && HelixPolicy_ShouldReanchorAfterOldRelief(
                       committed, reclaimedRegions, liveOldR, freePost,
                       reserveR, oldTrigPm, stallSignal);
    if (oldReliefReanchor) {
        // Old GC just reclaimed substantial dead Old regions and restored
        // ample free headroom while surviving Old stays comfortably below the
        // Old headroom growth threshold (with zero active or newly recorded
        // allocation stalls). Clear stale pre-Old-GC PI windup, monotonically
        // clamp GC CPU intensity to target (and advance the sub-window CPU
        // baseline if it was already above target and no fresh stall arrived,
        // so Old GC's resolved work is never billed to the next quiet Young
        // GC), and re-anchor uncommitted softMaxRegions to `max(committed,
        // minR)` so the next Young GC does not fire a delayed post-relief heap
        // expansion.
        bool hadCpuBacklog = (nextEwma > targetPmEff);
        if (hadCpuBacklog) {
            nextEwma = targetPmEff;
            sIn.gcIntensityPermille = targetPmEff;
            uint32_t curEwma = atomic_load_explicit(&mc->gcCpuIntensityPermille,
                                                    memory_order_relaxed);
            while (curEwma > targetPmEff) {
                if (atomic_compare_exchange_weak_explicit(
                        &mc->gcCpuIntensityPermille, &curEwma, targetPmEff,
                        memory_order_release, memory_order_relaxed)) {
                    break;
                }
            }
            if (!updatedMetrics &&
                !atomic_exchange_explicit(&mc->controlMetricsBusy, true,
                                          memory_order_acq_rel)) {
                uint64_t curSt = atomic_load_explicit(&heap->allocStallTotalNs,
                                                      memory_order_relaxed);
                uint64_t prevSt = atomic_load_explicit(&mc->lastControlStallNs,
                                                       memory_order_relaxed);
                uint64_t prevW = atomic_load_explicit(&mc->lastControlWallNs,
                                                      memory_order_relaxed);
                // Never swallow an allocation stall that arrived mid-function.
                if (curSt <= prevSt && cycleEndNs > prevW) {
                    atomic_store_explicit(&mc->lastControlWallNs, cycleEndNs,
                                          memory_order_relaxed);
                    uint64_t curCpu = atomic_load_explicit(
                        &mc->gcCpuTimeNs, memory_order_acquire);
                    uint64_t prevCpu = atomic_load_explicit(
                        &mc->lastControlGcCpuNs, memory_order_relaxed);
                    if (curCpu > prevCpu) {
                        atomic_store_explicit(&mc->lastControlGcCpuNs, curCpu,
                                              memory_order_relaxed);
                    }
                }
                atomic_store_explicit(&mc->controlMetricsBusy, false,
                                      memory_order_release);
            }
        }
        int32_t curPiInt =
            atomic_load_explicit(&mc->piIntegralPermille, memory_order_relaxed);
        while (curPiInt > 0) {
            if (atomic_compare_exchange_weak_explicit(
                    &mc->piIntegralPermille, &curPiInt, 0, memory_order_relaxed,
                    memory_order_relaxed)) {
                break;
            }
        }
    } else if (!updatedMetrics && !anyAllocStall &&
               sIn.gcIntensityPermille > targetPmEff) {
        // Deferred sub-window completion (< 25 ms) with no allocation stall:
        // do not ratchet softMaxRegions upward via Rule 3 on a stale
        // pre-window EWMA (holding at `targetPmEff` also preserves Rule 5).
        sIn.gcIntensityPermille = targetPmEff;
    }

    uint32_t piTargetR = 0U;
    if (!oldReliefReanchor) {
        if (updatedMetrics) {
            int32_t curPiInt = atomic_load_explicit(&mc->piIntegralPermille,
                                                    memory_order_relaxed);
            for (;;) {
                int32_t nextPiInt = curPiInt;
                piTargetR = HelixPolicy_StepElasticSoftMaxPi(
                    &nextPiInt, mbBaseR, minR, initEffCeiling, nextEwma,
                    sIn.targetIntensityPermille);
                if (nextPiInt == curPiInt ||
                    atomic_compare_exchange_weak_explicit(
                        &mc->piIntegralPermille, &curPiInt, nextPiInt,
                        memory_order_relaxed, memory_order_relaxed)) {
                    break;
                }
            }
        } else {
            int32_t snapPiInt = atomic_load_explicit(&mc->piIntegralPermille,
                                                     memory_order_relaxed);
            piTargetR = HelixPolicy_StepElasticSoftMaxPi(
                &snapPiInt, mbBaseR, minR, initEffCeiling, nextEwma,
                sIn.targetIntensityPermille);
        }
    }
    bool meaningfulPiUtil =
        ((uint64_t)peakUsed * 8ULL >= (uint64_t)committed * 3ULL);

    uint32_t curSoftMax =
        atomic_load_explicit(&mc->softMaxRegions, memory_order_acquire);
    uint32_t nextSoftMax;
    for (;;) {
        sIn.curSoftMax = curSoftMax;
        sIn.softMaxCeiling = HelixMemoryControl_SoftMaxCeiling(mc);
        uint32_t effCeiling =
            (sIn.maxRegions > 0U && sIn.maxRegions < sIn.softMaxCeiling)
                ? sIn.maxRegions
                : sIn.softMaxCeiling;
        nextSoftMax = HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        if (oldReliefReanchor) {
            // Preserve Rule 1 Good-Neighbor RAM backoff and Rule 5 low-GC Old
            // decay from `ComputeNextSoftMaxRegions`, while clamping away any
            // stale uncommitted inflation above `anchor = max(committed, minR)`
            // (and never letting valley hold preserve stale `curSoftMax >
            // anchor`).
            uint32_t anchor = committed > minR ? committed : minR;
            if (anchor > effCeiling) {
                anchor = effCeiling;
            }
            if (anchor < minR) {
                anchor = minR;
            }
            if (freeHostPm >= HELIX_GOOD_NEIGHBOR_FREE_PERMILLE &&
                holdTicks > 0U && freeHostPm >= holdFloorPm) {
                uint32_t holdCap = curSoftMax < anchor ? curSoftMax : anchor;
                if (nextSoftMax < holdCap && holdCap <= effCeiling) {
                    nextSoftMax = holdCap;
                }
            }
            if (nextSoftMax > anchor) {
                nextSoftMax = anchor;
            }
            if (nextSoftMax > curSoftMax) {
                nextSoftMax = curSoftMax;
            }
        } else if (freeHostPm >= HELIX_GOOD_NEIGHBOR_FREE_PERMILLE) {
            uint32_t clampedPi =
                piTargetR > effCeiling ? effCeiling : piTargetR;
            if (clampedPi > nextSoftMax && meaningfulPiUtil &&
                (updatedMetrics || anyAllocStall) &&
                nextEwma > sIn.targetIntensityPermille) {
                nextSoftMax = clampedPi;
            }
            if (holdTicks > 0U && freeHostPm >= holdFloorPm &&
                nextSoftMax < curSoftMax && curSoftMax <= effCeiling) {
                nextSoftMax = curSoftMax;
            }
        }
        if (nextSoftMax == curSoftMax) {
            break;
        }
        if (atomic_compare_exchange_weak_explicit(
                &mc->softMaxRegions, &curSoftMax, nextSoftMax,
                memory_order_acq_rel, memory_order_acquire)) {
            break;
        }
    }
    freePost =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t maxEffR =
        sIn.softMaxCeiling > 0U && sIn.softMaxCeiling < heap->maxRegions
            ? sIn.softMaxCeiling
            : heap->maxRegions;
    atomic_store_explicit(
        &mc->memoryPressurePermille,
        HelixPolicy_ComputeMemoryPressurePermille(
            HelixHeap_CommittedRegions(heap), maxEffR, freePost, reserveR),
        memory_order_relaxed);

    // Proactively expand committed regions right outside STW on Young GC ONLY
    // when `nextSoftMax > committed` (either raised this cycle or catching up
    // to `effCeiling` with meaningful utilization) AND backed by a fresh-window
    // instantaneous CPU exceedance, an active/recent allocation stall, or a
    // Rule-4 startup velocity burst (Old GC handles post-mark headroom growth
    // inside `helix_updateOldTriggerAfterMajorGC`), using
    // `HelixPolicy_ComputeProactiveYoungGrowStep` (`max(256 MiB / reg,
    // committed / 8)` clamped to `[4, 1024]` regions) so TB-scale heaps ramp
    // smoothly without stalling `regionLock`.
    _Static_assert(
        (uint64_t)HELIX_STARTUP_BURST_CAP_BYTES ==
            HELIX_PROACTIVE_YOUNG_GROW_FLOOR_BYTES,
        "HELIX_STARTUP_BURST_CAP_BYTES must match proactive grow floor");
    bool startupBurstActive = false;
    if (!isOldGc && meaningfulPiUtil && committed < maxEffR &&
        sIn.youngSurvivalPermille >= 100U &&
        sIn.youngAllocRateBps >= HELIX_STARTUP_BURST_VELOCITY_BPS) {
        uint64_t burstCapBytes =
            (sIn.youngAllocRateBps >= HELIX_STARTUP_BURST_FAST_BPS &&
             sIn.youngSurvivalPermille >= 150U)
                ? (uint64_t)HELIX_STARTUP_BURST_CAP_BYTES
                : (uint64_t)HELIX_STARTUP_BURST_DOUBLE_BYTES;
        uint64_t committedBytes =
            (uint64_t)committed * (uint64_t)heap->regionSize;
        if (committedBytes < burstCapBytes) {
            startupBurstActive = true;
        }
    }
    if (!isOldGc &&
        HelixPolicy_ShouldProactiveYoungGrow(
            curSoftMax, nextSoftMax, committed, maxEffR, instPm,
            sIn.targetIntensityPermille, updatedMetrics, meaningfulPiUtil,
            startupBurstActive, anyAllocStall) &&
        freeHostPm >= HELIX_GOOD_NEIGHBOR_FREE_PERMILLE &&
        !atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) &&
        !atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire)) {
        uint32_t add = HelixPolicy_ComputeProactiveYoungGrowStep(
            committed, nextSoftMax, heap->regionSize);
        if (add > 0U) {
            (void)HelixHeap_TryGrow(heap, add);
        }
    }
}

void HelixMemoryControl_OnIdleTick(HelixHeap *heap) {
    if (heap == NULL || HelixMemoryControl_IsEpsilon(&heap->memCtrl)) {
        return;
    }
    HelixMemoryControl_RefreshCpuCapacity(heap, true);
    HelixMemoryController *mc = &heap->memCtrl;
    uint32_t committed = HelixHeap_CommittedRegions(heap);
    uint32_t minR = (uint32_t)(heap->minHeapSize >> heap->regionShift);
    uint32_t usedR =
        atomic_load_explicit(&heap->youngRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->oldRegionCount, memory_order_relaxed) +
        atomic_load_explicit(&heap->humongousRegionCount, memory_order_relaxed);
    if (usedR > committed) {
        usedR = committed;
    }
    uint32_t freeHostPm = HelixMemoryControl_QueryFreeHostMemPermille(heap);
    uint32_t holdFloorPm = HelixMemoryControl_PulseHoldFloorPermille(heap);

    HelixSoftMaxInput sIn = {
        .committed = committed,
        .curSoftMax = 0U,
        .minRegions = minR,
        .softMaxCeiling = HelixMemoryControl_SoftMaxCeiling(mc),
        .maxRegions = heap->maxRegions,
        .usedRegions = usedR,
        .peakUsedRegions = usedR,
        .gcIntensityPermille = atomic_load_explicit(&mc->gcCpuIntensityPermille,
                                                    memory_order_relaxed),
        .targetIntensityPermille =
            HelixMemoryControl_TargetIntensityPermille(mc),
        .youngSurvivalPermille = (uint32_t)atomic_load_explicit(
            &heap->youngSurvivalPermille, memory_order_relaxed),
        .youngAllocRateBps = 0ULL,
        .regionSize = heap->regionSize,
        .freeHostMemPermille = freeHostPm,
        .isOldGc = 0U,
        .isIdleTick = 1U,
    };
    uint32_t holdTicks =
        atomic_load_explicit(&mc->pulseHoldTicks, memory_order_relaxed);
    bool holdValley = false;
    if (freeHostPm < holdFloorPm) {
        if (holdTicks > 0U) {
            atomic_store_explicit(&mc->pulseHoldTicks, 0U,
                                  memory_order_relaxed);
        }
        atomic_store_explicit(&mc->promoHoldTicks, 0U, memory_order_relaxed);
        atomic_store_explicit(&mc->allocHoldTicks, 0U, memory_order_relaxed);
    } else if (holdTicks > 0U) {
        mcDecrementAtomicU32IfPos(&mc->pulseHoldTicks);
        mcDecrementAtomicU32IfPos(&mc->promoHoldTicks);
        mcDecrementAtomicU32IfPos(&mc->allocHoldTicks);
        holdValley = true;
    }
    uint32_t curSoftMax =
        atomic_load_explicit(&mc->softMaxRegions, memory_order_acquire);
    uint32_t nextSoftMax;
    for (;;) {
        sIn.curSoftMax = curSoftMax;
        sIn.softMaxCeiling = HelixMemoryControl_SoftMaxCeiling(mc);
        nextSoftMax =
            holdValley ? (curSoftMax > sIn.softMaxCeiling ? sIn.softMaxCeiling
                                                          : curSoftMax)
                       : HelixMemoryControl_ComputeNextSoftMaxRegions(&sIn);
        if (nextSoftMax == curSoftMax) {
            break;
        }
        if (atomic_compare_exchange_weak_explicit(
                &mc->softMaxRegions, &curSoftMax, nextSoftMax,
                memory_order_acq_rel, memory_order_acquire)) {
            break;
        }
    }
    uint32_t freeIdle =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    uint32_t maxEffIdle =
        sIn.softMaxCeiling > 0U && sIn.softMaxCeiling < heap->maxRegions
            ? sIn.softMaxCeiling
            : heap->maxRegions;
    atomic_store_explicit(&mc->memoryPressurePermille,
                          HelixPolicy_ComputeMemoryPressurePermille(
                              committed, maxEffIdle, freeIdle,
                              HelixHeap_MinFreeReserveRegions(heap)),
                          memory_order_relaxed);

    bool youngIdle =
        !atomic_load_explicit(&heap->youngGcActive, memory_order_acquire);
    bool copyIdle =
        youngIdle &&
        !atomic_load_explicit(&heap->oldGroupEvacActive, memory_order_acquire);
    if (youngIdle) {
        // Bidirectional MIMD idle stripe contraction across non-pinned active
        // region pools (converges peak stripes logarithmically down to each
        // pool's NUMA socket floor during quiet periods).
        (void)HelixActivePool_ContractOnIdleFloorEx(
            &heap->activeYoungPool, 2U,
            HelixActivePool_MinStripesFor(heap, &heap->activeYoungPool,
                                          committed));
        (void)HelixActivePool_ContractOnIdleFloorEx(
            &heap->activeYoungLeafPool, 2U,
            HelixActivePool_MinStripesFor(heap, &heap->activeYoungLeafPool,
                                          committed));
        (void)HelixActivePool_ContractOnIdle(&heap->activeRawPtrPool);
    }
    if (copyIdle) {
        (void)HelixActivePool_ContractOnIdleFloorEx(
            &heap->activeOldCopyPool, 2U,
            HelixActivePool_MinStripesFor(heap, &heap->activeOldCopyPool,
                                          committed));
        (void)HelixActivePool_ContractOnIdleFloorEx(
            &heap->activeOldLeafCopyPool, 2U,
            HelixActivePool_MinStripesFor(heap, &heap->activeOldLeafCopyPool,
                                          committed));
        (void)HelixActivePool_ContractOnIdleFloorEx(
            &heap->activeSurvivorCopyPool, 2U,
            HelixActivePool_MinStripesFor(heap, &heap->activeSurvivorCopyPool,
                                          committed));
    }

    bool gcIdle = youngIdle && !atomic_load_explicit(&heap->oldGcActive,
                                                     memory_order_acquire);
    if (committed > nextSoftMax && gcIdle &&
        !atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire) &&
        atomic_load_explicit(&heap->oldPreclearLimit, memory_order_acquire) ==
            0U) {
        HelixHeap_TryShrinkTail(heap);
    }
}

// =============================================================================
// Lazy Background Pre-Touch + Bounded Linux 6.1+ MADV_COLLAPSE
// =============================================================================
#if defined(__linux__) && defined(MADV_COLLAPSE) &&                            \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
static _Atomic(int) helixMadvCollapseSupported = 0; // 0=unknown, 1=ok, -1=no
#endif

static bool mcTryBoundedMadvCollapseEx(HelixHeap *heap, uintptr_t base,
                                       size_t len, bool allowBackgroundBypass) {
#if defined(__linux__) && defined(MADV_COLLAPSE) &&                            \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (heap->backingStore != NULL &&
        !heap->backingStore->supportsPageRelease) {
        return false;
    }
    if (allowBackgroundBypass) {
        if (heap->thpExplicitOff) {
            return false;
        }
    } else if (!heap->thpEnabled && !heap->thpCoalesceEnabled) {
        return false;
    }
    if (len < HELIX_THP_PAGE_SIZE ||
        (base & (HELIX_THP_PAGE_SIZE - 1U)) != 0U) {
        return false;
    }
    int st =
        atomic_load_explicit(&helixMadvCollapseSupported, memory_order_relaxed);
    if (st < 0) {
        return false;
    }
    size_t thpLen = len & ~(HELIX_THP_PAGE_SIZE - 1U);
    int savedErrno = errno;
    for (uint32_t attempt = 0U; attempt < HELIX_MADV_COLLAPSE_MAX_ATTEMPTS;
         attempt++) {
        if (atomic_load_explicit(&heap->bgShutdown, memory_order_acquire) ||
            atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                 memory_order_relaxed)) {
            HelixSynchronizer_YieldIfStwActive();
            break;
        }
        atomic_fetch_add_explicit(&heap->memCtrl.madvCollapseAttempts, 1ULL,
                                  memory_order_relaxed);
        int rc = madvise((void *)base, thpLen, MADV_COLLAPSE);
        if (rc == 0) {
            if (st == 0) {
                atomic_store_explicit(&helixMadvCollapseSupported, 1,
                                      memory_order_relaxed);
            }
            atomic_fetch_add_explicit(&heap->memCtrl.madvCollapseSuccesses,
                                      1ULL, memory_order_relaxed);
            errno = savedErrno;
            return true;
        }
        if (errno == EINVAL || errno == ENOSYS || errno == EPERM ||
            errno == EACCES) {
            atomic_store_explicit(&helixMadvCollapseSupported, -1,
                                  memory_order_relaxed);
            break;
        }
        if (errno != EAGAIN) {
            break;
        }
    }
    errno = savedErrno;
    return false;
#else
    (void)heap;
    (void)base;
    (void)len;
    (void)allowBackgroundBypass;
    return false;
#endif
}

static void mcTryBoundedMadvCollapse(HelixHeap *heap, uintptr_t base,
                                     size_t len) {
    (void)mcTryBoundedMadvCollapseEx(heap, base, len, false);
}

uint32_t HelixMemoryControl_IdleCollapseOldStep(HelixHeap *heap,
                                                uint32_t maxBlocksPerStep) {
#if defined(__linux__) && defined(MADV_COLLAPSE) &&                            \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU)
    if (heap == NULL || !heap->initialized || heap->thpExplicitOff ||
        maxBlocksPerStep == 0U ||
        HelixMemoryControl_IsEpsilon(&heap->memCtrl)) {
        return 0U;
    }
    if (heap->backingStore != NULL &&
        !heap->backingStore->supportsPageRelease) {
        return 0U;
    }
    if (heap->maxHeapSize < (64ULL * 1024ULL * 1024ULL)) {
        return 0U;
    }
    if (atomic_load_explicit(&helixMadvCollapseSupported,
                             memory_order_relaxed) < 0) {
        return 0U;
    }
    if (atomic_load_explicit(&heap->bgShutdown, memory_order_acquire) ||
        atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
        atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire) ||
        atomic_load_explicit(&HelixSynchronizer_stopThreads,
                             memory_order_relaxed)) {
        return 0U;
    }
    uint32_t freeHostPm = HelixMemoryControl_QueryFreeHostMemPermille(heap);
    if (freeHostPm < HELIX_GOOD_NEIGHBOR_FREE_PERMILLE) {
        return 0U;
    }
    if (HelixMemoryControl_ShouldSuppressThpCollapseForPsi(
            HelixMemoryControl_MemPsiSomePermille(&heap->memCtrl),
            HelixMemoryControl_MemPsiFullPermille(&heap->memCtrl))) {
        return 0U;
    }
    if (HelixPolicy_ShouldDeferBackgroundOverhead(
            HelixMemoryControl_CfsThrottlePermille(&heap->memCtrl),
            HelixMemoryControl_OversubPenaltyPermille(&heap->memCtrl),
            freeHostPm, HELIX_GOOD_NEIGHBOR_FREE_PERMILLE)) {
        return 0U;
    }
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_acquire);
    uint32_t stride =
        (heap->regionSize >= HELIX_THP_PAGE_SIZE)
            ? 1U
            : (uint32_t)(HELIX_THP_PAGE_SIZE >> heap->regionShift);
    size_t blockBytes = (heap->regionSize >= HELIX_THP_PAGE_SIZE)
                            ? heap->regionSize
                            : HELIX_THP_PAGE_SIZE;
    if (stride == 0U || (blockBytes & (HELIX_THP_PAGE_SIZE - 1U)) != 0U ||
        committed < stride) {
        return 0U;
    }
    uint32_t totalBlocks = committed / stride;
    if (totalBlocks == 0U) {
        return 0U;
    }
    uint32_t curBlock =
        atomic_load_explicit(&heap->memCtrl.oldThpCollapseCursor,
                             memory_order_relaxed) %
        totalBlocks;
    uint32_t scanLimit = (totalBlocks < 64U) ? totalBlocks : 64U;
    uint32_t collapsed = 0U;
    const size_t minDenseUsed = heap->regionSize >> 1;

    for (uint32_t scanned = 0U;
         scanned < scanLimit && collapsed < maxBlocksPerStep; scanned++) {
        if (atomic_load_explicit(&heap->bgShutdown, memory_order_acquire) ||
            atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
            atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
            atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                 memory_order_relaxed) ||
            atomic_load_explicit(&helixMadvCollapseSupported,
                                 memory_order_relaxed) < 0) {
            break;
        }
        uint32_t startId = curBlock * stride;
        curBlock = (curBlock + 1U) % totalBlocks;
        uintptr_t blkBase =
            HelixRegion_Base(heap->heapBase, heap->regionShift, startId);
        if ((blkBase & (HELIX_THP_PAGE_SIZE - 1U)) != 0U) {
            continue;
        }
        bool eligible = true;
        bool alreadyAllCollapsed = true;
        for (uint32_t j = 0U; j < stride; j++) {
            uint32_t rId = startId + j;
            HelixRegion *r = &heap->regions[rId];
            HelixRegionState st = (HelixRegionState)atomic_load_explicit(
                &r->state, memory_order_acquire);
            if (st != HELIX_REGION_OLD ||
                atomic_load_explicit((_Atomic(uint8_t) *)&heap->csetTable[rId],
                                     memory_order_acquire) != HELIX_CSET_NONE) {
                eligible = false;
                break;
            }
            if (!HelixRegion_HasFlag(r, HELIX_REGION_FLAG_THP_COLLAPSED)) {
                alreadyAllCollapsed = false;
            }
            uintptr_t rBase =
                HelixRegion_Base(heap->heapBase, heap->regionShift, rId);
            uintptr_t rTop =
                atomic_load_explicit(&r->top, memory_order_relaxed);
            if (rTop <= rBase || (size_t)(rTop - rBase) < minDenseUsed) {
                eligible = false;
                break;
            }
        }
        if (!eligible || alreadyAllCollapsed) {
            continue;
        }
        if (mcTryBoundedMadvCollapseEx(heap, blkBase, blockBytes, true)) {
            for (uint32_t j = 0U; j < stride; j++) {
                HelixRegion *r = &heap->regions[startId + j];
                if ((HelixRegionState)atomic_load_explicit(
                        &r->state, memory_order_acquire) == HELIX_REGION_OLD) {
                    HelixRegion_SetFlag(r, HELIX_REGION_FLAG_THP_COLLAPSED);
                }
            }
            collapsed++;
            atomic_fetch_add_explicit(&heap->memCtrl.oldThpCollapsedBlocks,
                                      1ULL, memory_order_relaxed);
        }
    }
    atomic_store_explicit(&heap->memCtrl.oldThpCollapseCursor, curBlock,
                          memory_order_relaxed);
    return collapsed;
#else
    (void)heap;
    (void)maxBlocksPerStep;
    return 0U;
#endif
}

uint32_t HelixMemoryControl_PretouchStep(HelixHeap *heap,
                                         uint32_t maxRegionsPerStep) {
    if (heap == NULL || !heap->initialized ||
        !HelixMemoryControl_IsPretouchEnabled(&heap->memCtrl) ||
        HelixMemoryControl_IsEpsilon(&heap->memCtrl) ||
        maxRegionsPerStep == 0U) {
        return 0U;
    }
    if (atomic_load_explicit(&heap->bgShutdown, memory_order_acquire) ||
        atomic_load_explicit(&heap->youngGcActive, memory_order_acquire) ||
        atomic_load_explicit(&heap->oldGcActive, memory_order_acquire) ||
        atomic_load_explicit(&heap->youngGcBlocked, memory_order_acquire) ||
        atomic_load_explicit(&HelixSynchronizer_stopThreads,
                             memory_order_relaxed)) {
        return 0U;
    }
    if (!HelixMemoryControl_HasPendingPretouch(&heap->memCtrl)) {
        return 0U;
    }
    uint32_t freeHostPm = HelixMemoryControl_QueryFreeHostMemPermille(heap);
    if (freeHostPm < HELIX_GOOD_NEIGHBOR_FREE_PERMILLE) {
        return 0U;
    }
    if (HelixMemoryControl_ShouldSuppressThpCollapseForPsi(
            HelixMemoryControl_MemPsiSomePermille(&heap->memCtrl),
            HelixMemoryControl_MemPsiFullPermille(&heap->memCtrl))) {
        return 0U;
    }
    // Law 8: Never burn scarce CFS burst tokens or oversubscribed CPU cycles
    // speculatively faulting zero pages while the container is actively
    // throttled or severely oversubscribed.
    // PITFALL: Unlike memory-releasing decay (which must bypass CPU throttling
    // under low host/cgroup RAM so pages are still returned to the OS),
    // speculative pretouch faults fresh pages into RAM. Pass
    // `HELIX_GOOD_NEIGHBOR_FREE_PERMILLE` (120 permille) — never
    // `HELIX_MUZZY_BYPASS_CGROUP_FREE_PERMILLE` (350 permille) — so pretouch
    // defers across the entire `[120, 1000]` permille band whenever CFS
    // throttling or oversubscription is active.
    if (HelixPolicy_ShouldDeferBackgroundOverhead(
            HelixMemoryControl_CfsThrottlePermille(&heap->memCtrl),
            HelixMemoryControl_OversubPenaltyPermille(&heap->memCtrl),
            freeHostPm, HELIX_GOOD_NEIGHBOR_FREE_PERMILLE)) {
        return 0U;
    }

    // Keep a bounded sliding lookahead window (<= 16 MiB, clamped to [2, 8]
    // regions) strictly over newly grown FREE/CLEAN regions queued under
    // `regionLock` by `tryGrowLocked` so elastic growth faults pages lazily
    // during idle windows without stealing CPU or VM locks from fixed-cap hot
    // servers.
    uint32_t numaMult =
        (heap->numaNodeCount > 1U)
            ? (heap->numaNodeCount > 4U ? 4U : heap->numaNodeCount)
            : 1U;
    uint32_t windowR = (uint32_t)((((size_t)16U << 20) * (size_t)numaMult) >>
                                  heap->regionShift);
    uint32_t minWindow = 2U * numaMult;
    if (minWindow > 8U) {
        minWindow = 8U;
    }
    uint32_t maxWindow = (heap->numaNodeCount > 1U) ? 16U : 8U;
    if (windowR < minWindow) {
        windowR = minWindow;
    }
    if (windowR > maxWindow) {
        windowR = maxWindow;
    }
    if (maxRegionsPerStep > windowR) {
        maxRegionsPerStep = windowR;
    }

    uint32_t minSafeFree = HelixHeap_EffectiveMutatorMinFree(heap) + 6U;
    uint32_t batch[16];
    uint32_t batchCount = 0U;

    mutex_lock(&heap->regionLock);
    uint32_t committed =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    uint64_t packedRange = atomic_load_explicit(
        &heap->memCtrl.pretouchPendingRange, memory_order_relaxed);
    uint32_t pendStart = HelixMemoryControl_PretouchRangeStart(packedRange);
    uint32_t pendEnd = HelixMemoryControl_PretouchRangeEnd(packedRange);
    if (pendEnd > committed) {
        pendEnd = committed;
    }
    if (pendStart >= pendEnd) {
        atomic_store_explicit(
            &heap->memCtrl.pretouchPendingRange,
            HelixMemoryControl_PackPretouchRange(committed, committed),
            memory_order_release);
        mutex_unlock(&heap->regionLock);
        return 0U;
    }
    uint32_t nextPendStart = pendStart;
    uint32_t freeNow =
        atomic_load_explicit(&heap->freeRegionCount, memory_order_relaxed);
    if (freeNow > minSafeFree) {
        for (uint32_t id = pendStart;
             id < pendEnd && batchCount < maxRegionsPerStep &&
             (freeNow - batchCount) > minSafeFree;
             id++) {
            nextPendStart = id + 1U;
            uint32_t w = id >> 6;
            uint64_t bitMask = 1ULL << (id & 63U);
            if (((heap->freeColdBitmap[w] & ~heap->freeMuzzyBitmap[w]) &
                 bitMask) == 0ULL) {
                continue;
            }
            HelixRegion *r = &heap->regions[id];
            if (r->decayState != HELIX_REGION_DECAY_CLEAN ||
                HelixRegion_HasFlagRelaxed(r, HELIX_REGION_FLAG_PRETOUCHED)) {
                continue;
            }
            uintptr_t base =
                HelixRegion_Base(heap->heapBase, heap->regionShift, id);
            if (atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed) >
                base) {
                continue;
            }
            heap->freeColdBitmap[w] &= ~bitMask;
            helixFreeCountAdjustCleanLocked(heap, -1);
            atomic_store_explicit(&r->state, HELIX_REGION_RECLAIMING,
                                  memory_order_release);
            batch[batchCount++] = id;
        }
        if (batchCount > 0U) {
            atomic_fetch_sub_explicit(&heap->freeRegionCount, batchCount,
                                      memory_order_relaxed);
            heap->reclaimingTransientCount += batchCount;
        }
        atomic_store_explicit(
            &heap->memCtrl.pretouchPendingRange,
            HelixMemoryControl_PackPretouchRange(nextPendStart, pendEnd),
            memory_order_release);
    }
    mutex_unlock(&heap->regionLock);

    if (batchCount == 0U) {
        return 0U;
    }

    size_t pageSize = (size_t)getPageSize();
    if (pageSize < 4096U) {
        pageSize = 4096U;
    }
    uint32_t touchedCount = 0U;
    for (uint32_t i = 0U; i < batchCount; i++) {
        uint32_t id = batch[i];
        HelixRegion *r = &heap->regions[id];
        if (UNLIKELY(!helix_ensureCleanSpanCommitted(heap, id, 1U))) {
            break;
        }
        uintptr_t base =
            HelixRegion_Base(heap->heapBase, heap->regionShift, id);
        uintptr_t end = base + heap->regionSize;
        bool aborted = false;
        uint32_t pagesInChunk = 0U;
        for (uintptr_t p = base; p < end; p += pageSize) {
            if (UNLIKELY((pagesInChunk & 3U) == 0U)) {
                if (atomic_load_explicit(&heap->bgShutdown,
                                         memory_order_acquire)) {
                    aborted = true;
                    break;
                }
                if (atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                         memory_order_relaxed)) {
                    HelixSynchronizer_YieldForPendingStw();
                    aborted = true;
                    break;
                }
            }
            // Writing 0 to byte 0 of each zero-filled anonymous page faults in
            // physical backing while preserving `dirtyLimit == base` (all bytes
            // remain 0).
            volatile uint8_t *vp = (volatile uint8_t *)p;
            *vp = 0U;
            pagesInChunk++;
        }
        if (aborted) {
            if (pagesInChunk > 0U) {
                // Record that physical pages were partially faulted so decay /
                // tail-shrink always issues madvise/VirtualAlloc for this
                // region instead of early-returning on `dirtyLimit == base`.
                HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
            }
            break;
        }
        mcTryBoundedMadvCollapse(heap, base, heap->regionSize);
        HelixRegion_SetFlag(r, HELIX_REGION_FLAG_PRETOUCHED);
        touchedCount++;
    }

    if (touchedCount > 0U) {
        atomic_fetch_add_explicit(&heap->memCtrl.pretouchedRegions,
                                  (uint64_t)touchedCount, memory_order_relaxed);
#if defined(__linux__) && defined(MADV_HUGEPAGE)
        // Zero-coupling 2 MiB THP coalescing on Linux heaps with sub-2 MiB
        // regions (`regionSize < 2 MiB`): when a full 2 MiB-aligned contiguous
        // run of freshly pre-touched FREE regions completes cleanly, promote
        // the exact 2 MiB block via MADV_HUGEPAGE + bounded MADV_COLLAPSE
        // without adding any region-descriptor coupling.
        if (heap->thpCoalesceEnabled &&
            heap->regionSize < HELIX_THP_PAGE_SIZE) {
            uint32_t stride =
                (uint32_t)(HELIX_THP_PAGE_SIZE >> heap->regionShift);
            if (stride >= 2U && touchedCount >= stride) {
                uint32_t k = 0U;
                while (k + stride <= touchedCount) {
                    uint32_t startId = batch[k];
                    if ((startId & (stride - 1U)) != 0U) {
                        k++;
                        continue;
                    }
                    bool contiguous = true;
                    for (uint32_t j = 1U; j < stride; j++) {
                        if (batch[k + j] != startId + j) {
                            contiguous = false;
                            k += j;
                            break;
                        }
                    }
                    if (contiguous) {
                        uintptr_t blkBase = HelixRegion_Base(
                            heap->heapBase, heap->regionShift, startId);
                        if ((blkBase & (HELIX_THP_PAGE_SIZE - 1U)) == 0U &&
                            (heap->backingStore == NULL ||
                             heap->backingStore->supportsPageRelease)) {
#if !defined(SCALANATIVE_GC_HELIX_NO_MMU)
                            if (!atomic_load_explicit(&heap->bgShutdown,
                                                      memory_order_acquire)) {
                                HelixSynchronizer_YieldIfStwActive();
                                int savedErrno = errno;
                                (void)madvise((void *)blkBase,
                                              HELIX_THP_PAGE_SIZE,
                                              MADV_HUGEPAGE);
                                mcTryBoundedMadvCollapse(heap, blkBase,
                                                         HELIX_THP_PAGE_SIZE);
                                errno = savedErrno;
                            }
#endif
                        }
                        k += stride;
                    }
                }
            }
        }
#endif
    }

    mutex_lock(&heap->regionLock);
    assert(heap->reclaimingTransientCount >= batchCount);
    heap->reclaimingTransientCount =
        (heap->reclaimingTransientCount >= batchCount)
            ? (heap->reclaimingTransientCount - batchCount)
            : 0U;
    uint32_t restoreCommitted =
        atomic_load_explicit(&heap->committedRegions, memory_order_relaxed);
    uint32_t restoredCount = 0U;
    for (uint32_t i = 0U; i < batchCount; i++) {
        uint32_t id = batch[i];
        // TryShrinkTail stops at the first non-FREE (including RECLAIMING)
        // region, so every claimed batch ID must remain < committedRegions.
        if (LIKELY(id < restoreCommitted)) {
            HelixRegion *r = &heap->regions[id];
            atomic_store_explicit(&r->state, HELIX_REGION_FREE,
                                  memory_order_release);
            helixFreeBitmapAddLocked(heap, id);
            restoredCount++;
        }
    }
    atomic_fetch_add_explicit(&heap->freeRegionCount, restoredCount,
                              memory_order_release);
    mutex_unlock(&heap->regionLock);
    return touchedCount;
}

// =============================================================================
// Runtime Setters (Tests & Dynamic Configuration)
// =============================================================================
void HelixMemoryControl_SetSoftMaxBytes(HelixHeap *heap, size_t softMaxBytes) {
    if (heap == NULL || heap->regionSize == 0U) {
        return;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    uint32_t minR = (uint32_t)(heap->minHeapSize >> heap->regionShift);
    if (softMaxBytes == 0U) {
        atomic_store_explicit(&mc->softMaxExplicit, false,
                              memory_order_release);
        atomic_store_explicit(&mc->softMaxCeilingRegions, heap->maxRegions,
                              memory_order_release);
        atomic_store_explicit(&mc->softMaxOldRetryMinRegions, 0U,
                              memory_order_release);
        atomic_store_explicit(&mc->lastSoftMaxOldGcCount, UINT64_MAX,
                              memory_order_release);
        return;
    }
    if (softMaxBytes < heap->minHeapSize) {
        softMaxBytes = heap->minHeapSize;
    }
    if (softMaxBytes > heap->maxHeapSize) {
        softMaxBytes = heap->maxHeapSize;
    }
    size_t softR64 = softMaxBytes >> heap->regionShift;
    if (softR64 < (size_t)minR) {
        softR64 = (size_t)minR;
    }
    if (softR64 > (size_t)heap->maxRegions) {
        softR64 = (size_t)heap->maxRegions;
    }
    uint32_t softR = (uint32_t)softR64;
    atomic_store_explicit(&mc->softMaxCeilingRegions, softR,
                          memory_order_release);
    atomic_store_explicit(&mc->softMaxOldRetryMinRegions, 0U,
                          memory_order_release);
    atomic_store_explicit(&mc->lastSoftMaxOldGcCount, UINT64_MAX,
                          memory_order_release);
    atomic_store_explicit(&mc->softMaxExplicit, true, memory_order_release);
    uint32_t cur =
        atomic_load_explicit(&mc->softMaxRegions, memory_order_acquire);
    while (cur > softR) {
        if (atomic_compare_exchange_weak_explicit(&mc->softMaxRegions, &cur,
                                                  softR, memory_order_acq_rel,
                                                  memory_order_acquire)) {
            break;
        }
    }
}

void HelixMemoryControl_SetIntensityPct(HelixHeap *heap,
                                        uint32_t intensityPct) {
    if (heap == NULL) {
        return;
    }
    if (intensityPct < HELIX_MIN_GC_INTENSITY_PCT) {
        intensityPct = HELIX_MIN_GC_INTENSITY_PCT;
    }
    if (intensityPct > HELIX_MAX_GC_INTENSITY_PCT) {
        intensityPct = HELIX_MAX_GC_INTENSITY_PCT;
    }
    atomic_store_explicit(&heap->memCtrl.targetIntensityPermille,
                          intensityPct * 10U, memory_order_release);
}

void HelixMemoryControl_SetMaxYoungBytes(HelixHeap *heap,
                                         size_t maxYoungBytes) {
    if (heap == NULL) {
        return;
    }
    atomic_store_explicit(&heap->memCtrl.explicitMaxYoungBytes, maxYoungBytes,
                          memory_order_release);
}

void HelixMemoryControl_SetEpsilonMode(HelixHeap *heap, bool enabled) {
    if (heap == NULL) {
        return;
    }
    atomic_store_explicit(&heap->memCtrl.epsilonMode, enabled,
                          memory_order_release);
    if (enabled) {
        atomic_store_explicit(&heap->memCtrl.pretouchEnabled, false,
                              memory_order_release);
    }
}

void HelixMemoryControl_SetPretouchEnabled(HelixHeap *heap, bool enabled) {
    if (heap == NULL) {
        return;
    }
    bool allow = enabled && !HelixMemoryControl_IsEpsilon(&heap->memCtrl);
    atomic_store_explicit(&heap->memCtrl.pretouchEnabled, allow,
                          memory_order_release);
}

void HelixMemoryControl_SetMuzzyDecayMode(HelixHeap *heap, int mode) {
    if (heap == NULL) {
        return;
    }
    int8_t norm =
        (mode < 0) ? (int8_t)-1 : ((mode == 0) ? (int8_t)0 : (int8_t)1);
    atomic_store_explicit(&heap->memCtrl.muzzyDecayMode, norm,
                          memory_order_release);
}

void HelixMemoryControl_SetSyntheticCpuCapacity(HelixHeap *heap,
                                                uint32_t quotaCpuMilli,
                                                uint32_t oversubPenaltyPermille,
                                                uint32_t cfsThrottlePermille) {
    if (heap == NULL) {
        return;
    }
    HelixMemoryController *mc = &heap->memCtrl;
    uint32_t clampedQuota =
        HelixPolicy_ComputeEffectiveCpuMilli(quotaCpuMilli, 0U);
    uint32_t clampedCfs =
        cfsThrottlePermille > HELIX_OVERSUB_MAX_PENALTY_PERMILLE
            ? HELIX_OVERSUB_MAX_PENALTY_PERMILLE
            : cfsThrottlePermille;
    uint32_t clampedPen =
        oversubPenaltyPermille > HELIX_OVERSUB_MAX_PENALTY_PERMILLE
            ? HELIX_OVERSUB_MAX_PENALTY_PERMILLE
            : oversubPenaltyPermille;
    if (clampedCfs > clampedPen) {
        clampedPen = clampedCfs;
    }
    uint32_t eff =
        HelixPolicy_ComputeEffectiveCpuMilli(clampedQuota, clampedPen);
    mcAcquireCpuProbeGuard(mc);
    uint64_t nowNs = Time_current_nanos();
    atomic_store_explicit(&mc->lastCpuQuotaProbeNs, nowNs,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->lastOversubProbeNs, nowNs, memory_order_relaxed);
    atomic_store_explicit(&mc->lastCpuPsiProbeNs, nowNs, memory_order_relaxed);
    atomic_store_explicit(&mc->quotaCpuMilli, clampedQuota,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->cfsThrottlePermille, clampedCfs,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->stealPermille, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->cpuPsiSomePermille, 0U, memory_order_relaxed);
    atomic_store_explicit(&mc->starveEwmaPermille, clampedPen,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->oversubPenaltyPermille, clampedPen,
                          memory_order_relaxed);
    atomic_store_explicit(&mc->effectiveCpuMilli, eff, memory_order_release);
    mcReleaseCpuProbeGuard(mc);
}

#endif // !HELIX_MEMORY_CONTROL_PURE_ONLY

#endif // defined(SCALANATIVE_GC_HELIX)
