#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include "HelixStackMap.h"

#include <stdlib.h>
#include <string.h>

static bool readU8(const uint8_t *base, size_t size, size_t *off,
                   uint8_t *out) {
    if (*off + 1 > size) {
        return false;
    }
    *out = base[*off];
    *off += 1;
    return true;
}

static bool readU16(const uint8_t *base, size_t size, size_t *off,
                    uint16_t *out) {
    if (*off + 2 > size) {
        return false;
    }
    memcpy(out, base + *off, 2);
    *off += 2;
    return true;
}

static bool readU32(const uint8_t *base, size_t size, size_t *off,
                    uint32_t *out) {
    if (*off + 4 > size) {
        return false;
    }
    memcpy(out, base + *off, 4);
    *off += 4;
    return true;
}

static bool readU64(const uint8_t *base, size_t size, size_t *off,
                    uint64_t *out) {
    if (*off + 8 > size) {
        return false;
    }
    memcpy(out, base + *off, 8);
    *off += 8;
    return true;
}

static void align8(size_t *off) { *off = (*off + 7u) & ~(size_t)7u; }

static const uintptr_t *g_sortReturnAddrs = NULL;

static int compareIndexByReturnAddr(const void *a, const void *b) {
    uint32_t ia = *(const uint32_t *)a;
    uint32_t ib = *(const uint32_t *)b;
    uintptr_t ra = g_sortReturnAddrs[ia];
    uintptr_t rb = g_sortReturnAddrs[ib];
    if (ra < rb) {
        return -1;
    }
    if (ra > rb) {
        return 1;
    }
    return 0;
}

static inline uint32_t helixStackMapHash(uintptr_t addr) {
    uint64_t h = (uint64_t)addr;
    h ^= h >> 17;
    h *= UINT64_C(0xbf58476d1ce4e5b9);
    h ^= h >> 31;
    return (uint32_t)(h ^ (h >> 16));
}

static uint32_t *buildHashTable(const uintptr_t *returnAddrs, size_t entryCount,
                                uint32_t *outMask) {
    *outMask = 0;
    if (entryCount == 0 || entryCount >= (size_t)UINT32_MAX / 2u) {
        return NULL;
    }
    // Load factor <= 0.5 for ~1.25 avg probes with 4-byte uint32_t slots.
    size_t minCap = entryCount * 2u;
    size_t cap = 64u;
    while (cap < minCap) {
        cap <<= 1;
        if (cap == 0 || cap > (size_t)UINT32_MAX) {
            return NULL;
        }
    }
    uint32_t *slots = (uint32_t *)malloc(cap * sizeof(uint32_t));
    if (slots == NULL) {
        return NULL;
    }
    memset(slots, 0xFF, cap * sizeof(uint32_t)); // HELIX_SM_HASH_EMPTY
    uint32_t mask = (uint32_t)(cap - 1u);
    for (size_t i = 0; i < entryCount; i++) {
        uint32_t idx = helixStackMapHash(returnAddrs[i]) & mask;
        while (slots[idx] != HELIX_SM_HASH_EMPTY) {
            idx = (idx + 1u) & mask;
        }
        slots[idx] = (uint32_t)i;
    }
    *outMask = mask;
    return slots;
}

static bool resolveBaseRegister(uint16_t dwarfRegNum, uintptr_t framePtr,
                                uintptr_t stackPtr, uintptr_t *outBase) {
#if defined(__x86_64__) || defined(_M_X64)
    if (dwarfRegNum == 6) { // RBP
        *outBase = framePtr;
        return framePtr != 0;
    }
    if (dwarfRegNum == 7) { // RSP
        *outBase = stackPtr;
        return stackPtr != 0;
    }
#elif defined(__aarch64__) || defined(_M_ARM64)
    if (dwarfRegNum == 29) { // FP (x29)
        *outBase = framePtr;
        return framePtr != 0;
    }
    if (dwarfRegNum == 31) { // SP
        *outBase = stackPtr;
        return stackPtr != 0;
    }
#else
    (void)dwarfRegNum;
    (void)framePtr;
    (void)stackPtr;
    (void)outBase;
#endif
    return false;
}

typedef struct FuncInfo {
    uint64_t address;
    uint64_t stackSize;
    uint64_t recordCount;
} FuncInfo;

// The most words of raw stack slots that one record can list.
#define HELIX_SM_MAX_RAW_SLOT_WORDS 4096u

static inline void helixReadLocation(const uint8_t *loc, uint8_t *type,
                                     uint16_t *reg, int32_t *offset) {
    *type = loc[0];
    memcpy(reg, loc + 4, sizeof(*reg));
    memcpy(offset, loc + 8, sizeof(*offset));
}

// The deopt operands come in threes, one for each run of words in a raw stack
// slot: the slot (DIRECT: the location is its address), the offset of the first
// word and the number of words. Returns that number, 0 if the slot is gone, or
// SIZE_MAX if the operands say something else.
static size_t helixRawSlotRun(const uint8_t *loc, uint32_t left, uint16_t *reg,
                              int32_t *offset) {
    uint8_t type = 0, firstType = 0, countType = 0;
    uint16_t unusedReg = 0;
    int32_t slotOff = 0, first = 0, count = 0;
    if (left < 3u) {
        return SIZE_MAX;
    }
    helixReadLocation(loc, &type, reg, &slotOff);
    helixReadLocation(loc + 12, &firstType, &unusedReg, &first);
    helixReadLocation(loc + 24, &countType, &unusedReg, &count);
    if (type == HELIX_SM_LOC_CONSTANT || type == HELIX_SM_LOC_CONST_INDEX) {
        return 0;
    }
    if (type != HELIX_SM_LOC_DIRECT || firstType != HELIX_SM_LOC_CONSTANT ||
        countType != HELIX_SM_LOC_CONSTANT || first < 0 || count <= 0 ||
        (uint32_t)count > HELIX_SM_MAX_RAW_SLOT_WORDS ||
        slotOff > INT32_MAX - first ||
        slotOff + first > INT32_MAX - count * (int32_t)sizeof(uint64_t)) {
        return SIZE_MAX;
    }
    *offset = slotOff + first;
    return (size_t)count;
}

// How many locations the deopt operands of the record at `off` take: one for
// each word, or a single one if they can't be listed.
static size_t helixCountRawSlotWords(const uint8_t *base, size_t size,
                                     size_t off, uint16_t numLocs) {
    uint8_t type = 0;
    uint16_t reg = 0;
    int32_t numDeopt = 0, offset = 0;
    if (numLocs < 4u || (size_t)numLocs * 12u > size - off) {
        return 0;
    }
    for (int i = 0; i < 3; i++) {
        helixReadLocation(base + off + 12 * i, &type, &reg, &numDeopt);
        if (type != HELIX_SM_LOC_CONSTANT) {
            return 0;
        }
    }
    if (numDeopt <= 0 || (uint32_t)numDeopt + 3u > numLocs) {
        return 0;
    }
    size_t words = 0;
    for (uint32_t d = 0; d < (uint32_t)numDeopt; d += 3u) {
        const size_t run = helixRawSlotRun(
            base + off + 12u * (3u + d), (uint32_t)numDeopt - d, &reg, &offset);
        if (run == SIZE_MAX || words + run > HELIX_SM_MAX_RAW_SLOT_WORDS ||
            words + run + numLocs > UINT16_MAX) {
            return SIZE_MAX;
        }
        words += run;
    }
    return words;
}

// A word may hold a reference or anything else, so it is kept as a derived
// pointer without a base: what it points into stays in place, and the word is
// never written. If the words can't be listed, a location that no walk can
// resolve has the frame scanned word by word.
static uint16_t helixKeepRawSlotWords(const uint8_t *loc, uint32_t numDeopt,
                                      size_t words, HelixStackMapLocation *out,
                                      bool *hasFpIndirect) {
    uint16_t kept = 0;
    if (words == SIZE_MAX) {
        memset(out, 0, sizeof(*out));
        out->baseLocIndex = HELIX_SM_NO_BASE;
        out->isDerived = 1;
        return 1;
    }
    for (uint32_t d = 0; d < numDeopt; d += 3u) {
        uint16_t reg = 0;
        int32_t offset = 0;
        const size_t run =
            helixRawSlotRun(loc + 12u * d, numDeopt - d, &reg, &offset);
        for (size_t w = 0; w < run; w++) {
            HelixStackMapLocation *word = &out[kept++];
            word->offset = offset + (int32_t)(w * sizeof(uint64_t));
            word->dwarfRegNum = reg;
            word->isDerived = 1;
            word->baseLocIndex = HELIX_SM_NO_BASE;
            word->locType = HELIX_SM_LOC_INDIRECT;
        }
#if defined(__x86_64__) || defined(_M_X64)
        if (run > 0 && reg == 6u) {
            *hasFpIndirect = true;
        }
#endif
    }
    (void)hasFpIndirect;
    return kept;
}

static bool helixStackMapParseImpl(HelixStackMap *map, const uint8_t *base,
                                   size_t size, const uint8_t *textData,
                                   uintptr_t textVaddr, size_t textSize) {
    if (map == NULL) {
        return false;
    }
    memset(map, 0, sizeof(*map));
    if (base == NULL || size < 16) {
        return false;
    }

    size_t off = 0;
    uint32_t totalFunctions = 0;
    uint32_t totalConstants = 0;
    size_t entryCount = 0;
    bool entriesSorted = true;
    uintptr_t prevReturnAddr = 0;
    size_t entryCap = (size >= 65536u) ? (size / 96u) : 0u;
    uintptr_t *returnAddrs =
        (entryCap > 0) ? (uintptr_t *)malloc(entryCap * sizeof(uintptr_t))
                       : NULL;
    HelixStackMapEntry *entries =
        (entryCap > 0) ? (HelixStackMapEntry *)malloc(
                             entryCap * sizeof(HelixStackMapEntry))
                       : NULL;
    if (returnAddrs == NULL || entries == NULL) {
        free(returnAddrs);
        free(entries);
        returnAddrs = NULL;
        entries = NULL;
        entryCap = 0;
    }
    size_t locCap = (size >= 65536u) ? (size / 48u) : 0u;
    size_t locCount = 0;
    HelixStackMapLocation *locs =
        (locCap > 0) ? (HelixStackMapLocation *)malloc(
                           locCap * sizeof(HelixStackMapLocation))
                     : NULL;
    if (locs == NULL) {
        locCap = 0;
    }

    // A linked ELF `.llvm_stackmaps` section concatenates one StackMap v3
    // chunk per object file that contained statepoints.
    while (off < size) {
        if (size - off < 16) {
            free(locs);
            free(returnAddrs);
            free(entries);
            return false;
        }
        uint8_t version = 0, reserved0 = 0;
        uint16_t reserved1 = 0;
        uint32_t numFunctions = 0, numConstants = 0, numRecords = 0;

        if (!readU8(base, size, &off, &version) ||
            !readU8(base, size, &off, &reserved0) ||
            !readU16(base, size, &off, &reserved1) ||
            !readU32(base, size, &off, &numFunctions) ||
            !readU32(base, size, &off, &numConstants) ||
            !readU32(base, size, &off, &numRecords)) {
            free(locs);
            free(returnAddrs);
            free(entries);
            return false;
        }

        // Only LLVM StackMap format v3 (LLVM 3.7+ including LLVM 16).
        if (version != 3) {
            free(locs);
            free(returnAddrs);
            free(entries);
            return false;
        }

        FuncInfo *funcs = NULL;
        if (numFunctions > 0) {
            funcs = (FuncInfo *)malloc((size_t)numFunctions * sizeof(FuncInfo));
            if (funcs == NULL) {
                free(locs);
                free(returnAddrs);
            free(entries);
                return false;
            }
            for (uint32_t i = 0; i < numFunctions; i++) {
                if (!readU64(base, size, &off, &funcs[i].address) ||
                    !readU64(base, size, &off, &funcs[i].stackSize) ||
                    !readU64(base, size, &off, &funcs[i].recordCount)) {
                    free(funcs);
                    free(locs);
                    free(returnAddrs);
            free(entries);
                    return false;
                }
            }
        }

        // Skip large constants array (8 bytes each).
        if (numConstants > 0) {
            size_t constBytes = (size_t)numConstants * 8u;
            if (constBytes / 8u != numConstants || off + constBytes > size) {
                free(funcs);
                free(locs);
                free(returnAddrs);
            free(entries);
                return false;
            }
            off += constBytes;
        }

        if (entryCount + numRecords > entryCap) {
            size_t newCap = entryCap == 0 ? 64 : entryCap * 2;
            while (newCap < entryCount + numRecords) {
                newCap *= 2;
            }
            uintptr_t *grownAddrs = (uintptr_t *)realloc(
                returnAddrs, newCap * sizeof(uintptr_t));
            if (grownAddrs == NULL) {
                free(funcs);
                free(locs);
                free(returnAddrs);
                free(entries);
                return false;
            }
            returnAddrs = grownAddrs;
            HelixStackMapEntry *grown = (HelixStackMapEntry *)realloc(
                entries, newCap * sizeof(HelixStackMapEntry));
            if (grown == NULL) {
                free(funcs);
                free(locs);
                free(returnAddrs);
                free(entries);
                return false;
            }
            entries = grown;
            entryCap = newCap;
        }

        uint32_t funcIdx = 0;
        uint64_t funcRecRem = (numFunctions > 0) ? funcs[0].recordCount : 0;
        uint32_t cachedPrologueFuncIdx = UINT32_MAX;
        bool cachedFnFpAtTop = false;

        for (uint32_t r = 0; r < numRecords; r++) {
            while (funcIdx < numFunctions && funcRecRem == 0) {
                funcIdx++;
                if (funcIdx < numFunctions) {
                    funcRecRem = funcs[funcIdx].recordCount;
                }
            }
            uint64_t fnAddr =
                (funcIdx < numFunctions) ? funcs[funcIdx].address : 0;
            uint64_t fnStackSize =
                (funcIdx < numFunctions) ? funcs[funcIdx].stackSize : 0;
            if (funcRecRem > 0) {
                funcRecRem--;
            }

            uint64_t patchPointId = 0;
            uint32_t instrOffset = 0;
            uint16_t recReserved = 0;
            uint16_t numLocs = 0;

            if (!readU64(base, size, &off, &patchPointId) ||
                !readU32(base, size, &off, &instrOffset) ||
                !readU16(base, size, &off, &recReserved) ||
                !readU16(base, size, &off, &numLocs)) {
                free(locs);
                free(returnAddrs);
            free(entries);
                free(funcs);
                return false;
            }

            size_t recLocStart = locCount;
            uint32_t gcStartIdx = 0;
            bool headerAllConst = (numLocs >= 3);
            bool hasFpIndirect = false;
            int32_t numDeopt = 0;
            uint16_t keptLocs = 0;
            (void)patchPointId;

            const size_t rawWords =
                helixCountRawSlotWords(base, size, off, numLocs);
            if (locCount + numLocs + rawWords > locCap) {
                size_t newCap = locCap == 0 ? 64 : locCap * 2;
                while (newCap < locCount + numLocs + rawWords) {
                    newCap *= 2;
                }
                HelixStackMapLocation *grown = (HelixStackMapLocation *)realloc(
                    locs, newCap * sizeof(HelixStackMapLocation));
                if (grown == NULL) {
                    free(locs);
                    free(returnAddrs);
            free(entries);
                    free(funcs);
                    return false;
                }
                locs = grown;
                locCap = newCap;
            }

            size_t locBytes = (size_t)numLocs * 12u;
            if (locBytes > size - off) {
                free(locs);
                free(returnAddrs);
            free(entries);
                free(funcs);
                return false;
            }
            const uint8_t *locPtr = base + off;
            off += locBytes;
            uint16_t lastBaseKeptIdx = HELIX_SM_NO_BASE;
            uint16_t rawSlotWords = 0;
            for (uint16_t l = 0; l < numLocs; l++, locPtr += 12u) {
                uint8_t locType = locPtr[0];
                uint16_t locSize = 0, dwarfReg = 0;
                int32_t locOff = 0;
                memcpy(&locSize, locPtr + 2u, 2u);
                memcpy(&dwarfReg, locPtr + 4u, 2u);
                memcpy(&locOff, locPtr + 8u, 4u);
                if (l < 3 && locType != HELIX_SM_LOC_CONSTANT) {
                    headerAllConst = false;
                }
                if (l == 2 && headerAllConst) {
                    numDeopt = locOff;
                    if (numDeopt >= 0 && (uint32_t)numDeopt + 3u <= numLocs) {
                        gcStartIdx = (uint32_t)(3 + numDeopt);
                    }
                }
                if (l == 3 && gcStartIdx > 3) {
                    rawSlotWords =
                        helixKeepRawSlotWords(locPtr, gcStartIdx - 3u, rawWords,
                                              &locs[locCount], &hasFpIndirect);
                    locCount += rawSlotWords;
                    keptLocs = rawSlotWords;
                }
                // Retain pointer-sized INDIRECT (3) stack slots and REGISTER (1)
                // root locations after the statepoint header and deopt operands.
                if (l >= gcStartIdx) {
                    uint8_t isDerived = (uint8_t)(((l - gcStartIdx) & 1u) == 1u);
                    if (!isDerived) {
                        lastBaseKeptIdx = HELIX_SM_NO_BASE;
                    }
                    if ((locType == HELIX_SM_LOC_INDIRECT ||
                         locType == HELIX_SM_LOC_REGISTER) &&
                        locSize == sizeof(void *)) {
                        int32_t normOff =
                            (locType == HELIX_SM_LOC_REGISTER) ? 0 : locOff;
                        // Deduplicate identical (locType, dwarfRegNum, offset)
                        // tuples once at parse time while preserving the paired
                        // baseLocIndex for genuine derived pointer slots.
                        // Self-rooted pairs (base == derived) collapse to
                        // isDerived = 0.
                        bool dup = false;
                        for (uint16_t k = rawSlotWords; k < keptLocs; k++) {
                            HelixStackMapLocation *prev = &locs[recLocStart + k];
                            if (prev->locType == locType &&
                                prev->dwarfRegNum == dwarfReg &&
                                prev->offset == normOff) {
                                if (!isDerived) {
                                    prev->isDerived = 0;
                                    prev->baseLocIndex = HELIX_SM_NO_BASE;
                                    lastBaseKeptIdx = k;
                                } else if (k == lastBaseKeptIdx) {
                                    prev->isDerived = 0;
                                    prev->baseLocIndex = HELIX_SM_NO_BASE;
                                } else if (prev->isDerived &&
                                           prev->baseLocIndex ==
                                               HELIX_SM_NO_BASE &&
                                           lastBaseKeptIdx !=
                                               HELIX_SM_NO_BASE) {
                                    prev->baseLocIndex = lastBaseKeptIdx;
                                }
                                dup = true;
                                break;
                            }
                        }
                        if (!dup) {
                            locs[locCount].offset = normOff;
                            locs[locCount].dwarfRegNum = dwarfReg;
                            locs[locCount].isDerived = isDerived;
                            locs[locCount].baseLocIndex =
                                (isDerived &&
                                 lastBaseKeptIdx != HELIX_SM_NO_BASE)
                                    ? lastBaseKeptIdx
                                    : HELIX_SM_NO_BASE;
                            locs[locCount].locType = locType;
#if defined(__x86_64__) || defined(_M_X64)
                            if (locType == HELIX_SM_LOC_INDIRECT &&
                                dwarfReg == 6u) {
                                hasFpIndirect = true;
                            }
#endif
                            if (!isDerived) {
                                lastBaseKeptIdx = keptLocs;
                            }
                            locCount++;
                            keptLocs++;
                        }
                    }
                }
            }

            uintptr_t retAddr = (uintptr_t)(fnAddr + (uint64_t)instrOffset);
            if (entryCount > 0 && retAddr < prevReturnAddr) {
                entriesSorted = false;
            }
            prevReturnAddr = retAddr;
            size_t curIdx = entryCount++;
            returnAddrs[curIdx] = retAddr;
            HelixStackMapEntry *e = &entries[curIdx];
            e->stackSize = (fnStackSize <= UINT32_MAX) ? (uint32_t)fnStackSize : 0u;
            e->locOffset = (uint32_t)recLocStart;
            e->numLocations = keptLocs;
            e->reserved = 0;
#if defined(__x86_64__) || defined(_M_X64)
            if (hasFpIndirect && textData != NULL && textSize >= 4u &&
                fnStackSize >= sizeof(void *) && fnStackSize <= UINT32_MAX &&
                (fnStackSize % sizeof(void *)) == 0) {
                if (cachedPrologueFuncIdx != funcIdx) {
                    cachedPrologueFuncIdx = funcIdx;
                    cachedFnFpAtTop = false;
                    if ((uintptr_t)fnAddr >= textVaddr &&
                        (uintptr_t)fnAddr - textVaddr + 4u <= textSize) {
                        const uint8_t *pro =
                            textData + ((uintptr_t)fnAddr - textVaddr);
                        size_t avail =
                            textSize - ((uintptr_t)fnAddr - textVaddr);
                        if ((pro[0] == 0x55 && pro[1] == 0x48 &&
                             pro[2] == 0x89 && pro[3] == 0xe5) ||
                            (avail >= 8u && pro[0] == 0xf3 && pro[1] == 0x0f &&
                             pro[2] == 0x1e && pro[3] == 0xfa &&
                             pro[4] == 0x55 && pro[5] == 0x48 &&
                             pro[6] == 0x89 && pro[7] == 0xe5)) {
                            cachedFnFpAtTop = true;
                        }
                    }
                }
                if (cachedFnFpAtTop) {
                    e->reserved |= HELIX_SM_ENTRY_FP_AT_TOP;
                }
            }
#else
            (void)hasFpIndirect;
            (void)textData;
            (void)textVaddr;
            (void)textSize;
            (void)cachedPrologueFuncIdx;
            (void)cachedFnFpAtTop;
#endif

            align8(&off);
            uint16_t pad = 0, numLiveOuts = 0;
            if (!readU16(base, size, &off, &pad) ||
                !readU16(base, size, &off, &numLiveOuts)) {
                free(locs);
                free(returnAddrs);
            free(entries);
                free(funcs);
                return false;
            }
            size_t liveOutBytes = (size_t)numLiveOuts * 4u;
            if (off + liveOutBytes > size) {
                free(locs);
                free(returnAddrs);
            free(entries);
                free(funcs);
                return false;
            }
            off += liveOutBytes;
            align8(&off);
        }

        free(funcs);
        totalFunctions += numFunctions;
        totalConstants += numConstants;
        align8(&off);
    }

    if (entryCount > 1 && !entriesSorted && entryCount < (size_t)UINT32_MAX) {
        uint32_t *order = (uint32_t *)malloc(entryCount * sizeof(uint32_t));
        uintptr_t *sortedAddrs =
            (uintptr_t *)malloc(entryCount * sizeof(uintptr_t));
        HelixStackMapEntry *sortedEntries = (HelixStackMapEntry *)malloc(
            entryCount * sizeof(HelixStackMapEntry));
        if (order != NULL && sortedAddrs != NULL && sortedEntries != NULL) {
            for (size_t i = 0; i < entryCount; i++) {
                order[i] = (uint32_t)i;
            }
            g_sortReturnAddrs = returnAddrs;
            qsort(order, entryCount, sizeof(uint32_t),
                  compareIndexByReturnAddr);
            g_sortReturnAddrs = NULL;
            for (size_t i = 0; i < entryCount; i++) {
                uint32_t src = order[i];
                sortedAddrs[i] = returnAddrs[src];
                sortedEntries[i] = entries[src];
            }
            free(order);
            free(returnAddrs);
            free(entries);
            returnAddrs = sortedAddrs;
            entries = sortedEntries;
        } else {
            free(order);
            free(sortedAddrs);
            free(sortedEntries);
            free(locs);
            free(returnAddrs);
            free(entries);
            return false;
        }
    }

    uint32_t hashMask = 0;
    uint32_t *hashSlots = buildHashTable(returnAddrs, entryCount, &hashMask);

    map->raw = base;
    map->rawSize = size;
    map->numFunctions = totalFunctions;
    map->numConstants = totalConstants;
    map->numRecords = (uint32_t)entryCount;
    map->minReturnAddr = (entryCount > 0) ? returnAddrs[0] : 0;
    map->maxReturnAddr =
        (entryCount > 0) ? returnAddrs[entryCount - 1] : 0;
    map->returnAddrs = returnAddrs;
    map->entries = entries;
    map->entryCount = entryCount;
    map->hashSlots = hashSlots;
    map->hashMask = hashMask;
    map->locations = locs;
    map->locationCount = locCount;
    return true;
}

bool HelixStackMap_Parse(HelixStackMap *map, const uint8_t *base, size_t size) {
    return helixStackMapParseImpl(map, base, size, NULL, 0, 0);
}

void HelixStackMap_Destroy(HelixStackMap *map) {
    if (map == NULL) {
        return;
    }
    free(map->hashSlots);
    free(map->returnAddrs);
    free(map->entries);
    free(map->locations);
    memset(map, 0, sizeof(*map));
}

static const HelixStackMapEntry *helixStackMapFindBinary(
    const HelixStackMap *map, uintptr_t returnAddr) {
    const uintptr_t *addrs = map->returnAddrs;
    size_t lo = 0;
    size_t hi = map->entryCount;
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        uintptr_t cur = addrs[mid];
        if (cur == returnAddr) {
            return &map->entries[mid];
        }
        if (cur < returnAddr) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    return NULL;
}

const HelixStackMapEntry *HelixStackMap_FindRecord(const HelixStackMap *map,
                                                   uintptr_t returnAddr) {
    returnAddr = HelixStackMap_StripReturnAddr(returnAddr);
    if (map == NULL || map->entryCount == 0 ||
        returnAddr < map->minReturnAddr || returnAddr > map->maxReturnAddr) {
        return NULL;
    }
    const uint32_t *slots = map->hashSlots;
    if (slots != NULL) {
        const uintptr_t *addrs = map->returnAddrs;
        const uint32_t mask = map->hashMask;
        uint32_t idx = helixStackMapHash(returnAddr) & mask;
        for (;;) {
            uint32_t ei = slots[idx];
            if (ei == HELIX_SM_HASH_EMPTY) {
                return NULL;
            }
            if (addrs[ei] == returnAddr) {
                return &map->entries[ei];
            }
            idx = (idx + 1u) & mask;
        }
    }
    return helixStackMapFindBinary(map, returnAddr);
}

uint64_t HelixStackMap_GetFrameSize(const HelixStackMap *map,
                                    uintptr_t returnAddr) {
    const HelixStackMapEntry *entry = HelixStackMap_FindRecord(map, returnAddr);
    return entry != NULL ? entry->stackSize : 0;
}

static inline bool resolveLocationSlot(
    const HelixStackMapLocation *loc, uintptr_t framePtr, uintptr_t stackPtr,
    void **const calleeSavedSlot[HELIX_SM_CALLEE_SAVED_REGS],
    uintptr_t *outSlotAddr) {
    if (loc->locType == HELIX_SM_LOC_INDIRECT) {
        uintptr_t baseAddr = 0;
        if (!resolveBaseRegister(loc->dwarfRegNum, framePtr, stackPtr,
                                 &baseAddr)) {
            return false;
        }
        *outSlotAddr = (uintptr_t)((intptr_t)baseAddr + loc->offset);
        return true;
    }
    if (loc->locType == HELIX_SM_LOC_REGISTER) {
        if (calleeSavedSlot != NULL &&
            loc->dwarfRegNum < HELIX_SM_CALLEE_SAVED_REGS &&
            calleeSavedSlot[loc->dwarfRegNum] != NULL) {
            *outSlotAddr = (uintptr_t)calleeSavedSlot[loc->dwarfRegNum];
            return true;
        }
        return false;
    }
    return false;
}

size_t HelixStackMap_VisitEntryRootsWithRegs(
    const HelixStackMap *map, const HelixStackMapEntry *entry,
    uintptr_t framePtr, uintptr_t stackPtr,
    void **const calleeSavedSlot[HELIX_SM_CALLEE_SAVED_REGS],
    HelixStackRootSlotVisitor visitor, void *ctx) {
    if (map == NULL || entry == NULL || visitor == NULL ||
        entry->numLocations == 0) {
        return 0;
    }

    // When framePtr == 0 and calleeSavedSlot == NULL, only SP-indirect slots
    // are resolvable, and identical tuples are already deduplicated in
    // HelixStackMap_Parse.
    const bool needRuntimeDedup = (framePtr != 0 || calleeSavedSlot != NULL);
    uintptr_t seenInline[64];
    size_t seenCount = 0;
    size_t visited = 0;
    const HelixStackMapLocation *baseLoc = &map->locations[entry->locOffset];

    for (uint32_t i = 0; i < entry->numLocations; i++) {
        const HelixStackMapLocation *loc = &baseLoc[i];
        uintptr_t slotAddr = 0;
        if (!resolveLocationSlot(loc, framePtr, stackPtr, calleeSavedSlot,
                                 &slotAddr)) {
            continue;
        }
        if (needRuntimeDedup) {
            bool duplicate = false;
            for (size_t s = 0; s < seenCount; s++) {
                if (seenInline[s] == slotAddr) {
                    duplicate = true;
                    break;
                }
            }
            if (duplicate) {
                continue;
            }
            if (seenCount < 64) {
                seenInline[seenCount++] = slotAddr;
            }
        }
        void **baseSlot = NULL;
        if (loc->isDerived != 0 && loc->baseLocIndex != HELIX_SM_NO_BASE &&
            loc->baseLocIndex < entry->numLocations) {
            const HelixStackMapLocation *bLoc = &baseLoc[loc->baseLocIndex];
            uintptr_t bSlotAddr = 0;
            if (resolveLocationSlot(bLoc, framePtr, stackPtr, calleeSavedSlot,
                                    &bSlotAddr)) {
                baseSlot = (void **)bSlotAddr;
            }
        }
        visitor((void **)slotAddr, loc->isDerived != 0, baseSlot, ctx);
        visited++;
    }

    return visited;
}

size_t HelixStackMap_VisitEntryRoots(const HelixStackMap *map,
                                     const HelixStackMapEntry *entry,
                                     uintptr_t framePtr, uintptr_t stackPtr,
                                     HelixStackRootSlotVisitor visitor,
                                     void *ctx) {
    return HelixStackMap_VisitEntryRootsWithRegs(map, entry, framePtr, stackPtr,
                                                 NULL, visitor, ctx);
}

size_t HelixStackMap_VisitFrameRoots(const HelixStackMap *map,
                                     uintptr_t returnAddr, uintptr_t framePtr,
                                     uintptr_t stackPtr,
                                     HelixStackRootSlotVisitor visitor,
                                     void *ctx) {
    if (map == NULL || visitor == NULL) {
        return 0;
    }
    const HelixStackMapEntry *entry = HelixStackMap_FindRecord(map, returnAddr);
    if (entry == NULL) {
        return 0;
    }
    return HelixStackMap_VisitEntryRoots(map, entry, framePtr, stackPtr,
                                         visitor, ctx);
}

#if defined(__APPLE__)
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>

bool HelixStackMap_LoadFromSelfElf(HelixStackMap *map, uint8_t **outRawBuf,
                                   uintptr_t *outSlide) {
    if (map == NULL) {
        return false;
    }
    if (outRawBuf != NULL) {
        *outRawBuf = NULL;
    }
    if (outSlide != NULL) {
        *outSlide = 0;
    }

    const struct mach_header *hdr = _dyld_get_image_header(0);
    if (hdr == NULL) {
        return false;
    }
    if (outSlide != NULL) {
        *outSlide = (uintptr_t)_dyld_get_image_vmaddr_slide(0);
    }
    unsigned long secSize = 0;
#if defined(__LP64__)
    const uint8_t *secData = getsectiondata(
        (const struct mach_header_64 *)hdr, "__LLVM_STACKMAPS",
        "__llvm_stackmaps", &secSize);
#else
    const uint8_t *secData = getsectiondata(
        hdr, "__LLVM_STACKMAPS", "__llvm_stackmaps", &secSize);
#endif
    if (secData == NULL || secSize == 0) {
        return false;
    }
    bool ok = HelixStackMap_Parse(map, secData, (size_t)secSize);
    map->raw = NULL;
    map->rawSize = 0;
    return ok;
}
#elif (defined(__linux__) || defined(__FreeBSD__) || defined(__NetBSD__) ||    \
       defined(__OpenBSD__)) &&                                                \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU) && !defined(TARGET_PLAYDATE)
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

extern const uint8_t __start___llvm_stackmaps[] __attribute__((weak));
extern const uint8_t __stop___llvm_stackmaps[] __attribute__((weak));

static int helixMainImagePhdrCb(struct dl_phdr_info *info, size_t size,
                                void *data) {
    (void)size;
    uintptr_t *outBias = (uintptr_t *)data;
    if (info->dlpi_name == NULL || info->dlpi_name[0] == '\0') {
        *outBias = (uintptr_t)info->dlpi_addr;
        return 1;
    }
    return 0;
}

static uintptr_t helixQueryMainImageSlide(void) {
    uintptr_t bias = 0;
    dl_iterate_phdr(helixMainImagePhdrCb, &bias);
    return bias;
}

bool HelixStackMap_LoadFromSelfElf(HelixStackMap *map, uint8_t **outRawBuf,
                                   uintptr_t *outSlide) {
    if (map == NULL) {
        return false;
    }
    if (outRawBuf != NULL) {
        *outRawBuf = NULL;
    }
    if (outSlide != NULL) {
        *outSlide = 0;
    }

    uintptr_t slide = helixQueryMainImageSlide();

    // Fast strip-resistant zero-I/O path via linker-provided section symbols.
    if (__start___llvm_stackmaps != NULL && __stop___llvm_stackmaps != NULL &&
        __stop___llvm_stackmaps > __start___llvm_stackmaps) {
        size_t secSize =
            (size_t)(__stop___llvm_stackmaps - __start___llvm_stackmaps);
        if (outSlide != NULL) {
            *outSlide = slide;
        }
        bool ok = HelixStackMap_Parse(map, __start___llvm_stackmaps, secSize);
        map->raw = NULL;
        map->rawSize = 0;
        return ok;
    }

    // Fallback: mmap /proc/self/exe and parse .llvm_stackmaps section header.
    int fd = open("/proc/self/exe", O_RDONLY);
    if (fd < 0) {
        return false;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size <= (off_t)sizeof(Elf64_Ehdr)) {
        close(fd);
        return false;
    }
    size_t fsize = (size_t)st.st_size;
    void *mapped = mmap(NULL, fsize, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    if (mapped == MAP_FAILED) {
        return false;
    }
    const uint8_t *buf = (const uint8_t *)mapped;

    const Elf64_Ehdr *eh = (const Elf64_Ehdr *)buf;
    if (memcmp(eh->e_ident, ELFMAG, SELFMAG) != 0 ||
        eh->e_ident[EI_CLASS] != ELFCLASS64) {
        munmap(mapped, fsize);
        return false;
    }
    const bool isPie = (eh->e_type == ET_DYN);
    const Elf64_Shdr *sh = (const Elf64_Shdr *)(buf + eh->e_shoff);
    const char *shstr = (const char *)(buf + sh[eh->e_shstrndx].sh_offset);

    const uint8_t *secData = NULL;
    size_t secSize = 0;
    const uint8_t *textData = NULL;
    uintptr_t textVaddr = 0;
    size_t textSize = 0;
    for (int i = 0; i < eh->e_shnum; i++) {
        const char *name = shstr + sh[i].sh_name;
        if (strcmp(name, ".llvm_stackmaps") == 0) {
            secSize = (size_t)sh[i].sh_size;
            if (secSize > 0 && sh[i].sh_offset <= fsize &&
                secSize <= fsize - (size_t)sh[i].sh_offset) {
                secData = buf + sh[i].sh_offset;
            }
        } else if (strcmp(name, ".text") == 0) {
            size_t tsz = (size_t)sh[i].sh_size;
            if (tsz > 0 && sh[i].sh_offset <= fsize &&
                tsz <= fsize - (size_t)sh[i].sh_offset) {
                textData = buf + sh[i].sh_offset;
                textVaddr = (uintptr_t)sh[i].sh_addr;
                textSize = tsz;
            }
        }
    }
    if (secData == NULL || secSize == 0) {
        munmap(mapped, fsize);
        return false;
    }

    if (outSlide != NULL && isPie) {
        if (slide != 0) {
            *outSlide = slide;
        } else {
            FILE *mf = fopen("/proc/self/maps", "r");
            if (mf != NULL) {
                unsigned long start = 0, offset = 0;
                char perms[8];
                if (fscanf(mf, "%lx-%*lx %7s %lx", &start, perms, &offset) ==
                    3) {
                    *outSlide = (uintptr_t)(start - offset);
                }
                fclose(mf);
            }
        }
    }

    bool ok = helixStackMapParseImpl(map, secData, secSize, textData, textVaddr,
                                     textSize);
    map->raw = NULL;
    map->rawSize = 0;
    munmap(mapped, fsize);
    return ok;
}
#else
bool HelixStackMap_LoadFromSelfElf(HelixStackMap *map, uint8_t **outRawBuf,
                                   uintptr_t *outSlide) {
    (void)map;
    if (outRawBuf != NULL) {
        *outRawBuf = NULL;
    }
    if (outSlide != NULL) {
        *outSlide = 0;
    }
    return false;
}
#endif
