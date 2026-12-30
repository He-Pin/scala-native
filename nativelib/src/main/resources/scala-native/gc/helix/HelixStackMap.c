#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include "HelixStackMap.h"

#if defined(SCALANATIVE_GC_HELIX)
#include "HelixFootprint.h"
#endif
#include "shared/ThreadUtil.h"
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>

#if (defined(__linux__) || defined(__FreeBSD__) || defined(__NetBSD__) ||      \
     defined(__OpenBSD__)) &&                                                  \
    !defined(SCALANATIVE_GC_HELIX_NO_MMU) && !defined(TARGET_PLAYDATE)
#define HELIX_SM_ELF
#include <sys/mman.h>
#endif

#if defined(SCALANATIVE_GC_HELIX) && !defined(HELIX_FOOTPRINT_DISABLED)
static inline void *helixSmMalloc(size_t size) {
    return HelixFootprint_Malloc(HELIX_FOOTPRINT_RUNTIME_BUFFERS, size);
}
static inline void *helixSmCalloc(size_t nmemb, size_t size) {
    return HelixFootprint_Calloc(HELIX_FOOTPRINT_RUNTIME_BUFFERS, nmemb, size);
}
static inline void *helixSmRealloc(void *ptr, size_t oldSize, size_t newSize) {
    return HelixFootprint_Realloc(HELIX_FOOTPRINT_RUNTIME_BUFFERS, ptr, oldSize,
                                  newSize);
}
static inline void helixSmFree(void *ptr, size_t size) {
    HelixFootprint_Free(HELIX_FOOTPRINT_RUNTIME_BUFFERS, ptr, size);
}
#if defined(HELIX_SM_ELF)
static inline void helixSmAddBytes(size_t bytes) {
    HelixFootprint_Add(HELIX_FOOTPRINT_RUNTIME_BUFFERS, bytes);
}
static inline void helixSmSubBytes(size_t bytes) {
    HelixFootprint_Sub(HELIX_FOOTPRINT_RUNTIME_BUFFERS, bytes);
}
#endif
#else
static inline void *helixSmMalloc(size_t size) { return malloc(size); }
static inline void *helixSmCalloc(size_t nmemb, size_t size) {
    return calloc(nmemb, size);
}
static inline void *helixSmRealloc(void *ptr, size_t oldSize, size_t newSize) {
    (void)oldSize;
    return realloc(ptr, newSize);
}
static inline void helixSmFree(void *ptr, size_t size) {
    (void)size;
    free(ptr);
}
#if defined(HELIX_SM_ELF)
static inline void helixSmAddBytes(size_t bytes) { (void)bytes; }
static inline void helixSmSubBytes(size_t bytes) { (void)bytes; }
#endif
#endif

static inline uint16_t loadU16(const uint8_t *p) {
    uint16_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline uint32_t loadU32(const uint8_t *p) {
    uint32_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline uint64_t loadU64(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

static inline size_t align8(size_t off) { return (off + 7u) & ~(size_t)7u; }

static inline uint32_t helixStackMapHash(uintptr_t addr) {
    uint64_t h = (uint64_t)addr;
    h ^= h >> 17;
    h *= UINT64_C(0xbf58476d1ce4e5b9);
    h ^= h >> 31;
    return (uint32_t)(h ^ (h >> 16));
}

static uint32_t *buildHashTable(const uintptr_t *returnAddrs, size_t entryCount,
                                uint32_t *outMask, size_t *outBytes) {
    *outMask = 0;
    *outBytes = 0;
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
    size_t bytes = cap * sizeof(uint32_t);
    uint32_t *slots = (uint32_t *)helixSmMalloc(bytes);
    if (slots == NULL) {
        return NULL;
    }
    memset(slots, 0xFF, bytes); // HELIX_SM_HASH_EMPTY
    uint32_t mask = (uint32_t)(cap - 1u);
    for (size_t i = 0; i < entryCount; i++) {
        uint32_t idx = helixStackMapHash(returnAddrs[i]) & mask;
        while (slots[idx] != HELIX_SM_HASH_EMPTY) {
            idx = (idx + 1u) & mask;
        }
        slots[idx] = (uint32_t)i;
    }
    *outMask = mask;
    *outBytes = bytes;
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

// The parts of a StackMap v3 section: a header, the functions, 8-byte
// constants, then the records. A record is its header, the locations, and the
// live-outs, both padded to 8 bytes.
#define HELIX_SM_HEADER_BYTES 16u
#define HELIX_SM_FUNCTION_BYTES 24u
#define HELIX_SM_RECORD_HEADER_BYTES 16u
#define HELIX_SM_LOCATION_BYTES 12u
#define HELIX_SM_LIVE_OUTS_BYTES 4u

// Decoding compares each root with the ones before it, which takes long for a
// record of thousands of roots. Records with more locations than this are
// decoded at once, not when a pause finds them.
#define HELIX_SM_LARGE_RECORD 512u

// What is left of the section after parsing: each record is decoded the first
// time a walk finds it. A program meets a small part of its records, so this is
// much cheaper than decoding all of them before the first collection.
typedef struct HelixStackMapSource {
    const uint8_t *base;
    size_t size;
    const uint8_t *textData;
    uintptr_t textVaddr;
    size_t textSize;
    void *mapped; // the file that holds base and textData, if it was mapped
    size_t mappedSize;
    size_t returnAddrsBytes;
    size_t entriesBytes;
    size_t hashSlotsBytes;
    size_t locationsBytes;
    atomic_bool decoding; // held by the thread that decodes a record
    size_t locationCount; // written while decoding
    size_t locationCap;   // enough for every record
    // What a fork needs to undo a decoding that its child can't finish.
    HelixStackMapEntry *current;
    uint32_t currentPlace;
    size_t currentStart;
} HelixStackMapSource;

// The most words of raw stack slots that one record can list.
#define HELIX_SM_MAX_RAW_SLOT_WORDS 4096u

// A location holds the number of its register in 8 bits. No register that a
// walk knows is close to that.
static inline uint8_t helixRegister(uint16_t reg) {
    return reg < UINT8_MAX ? (uint8_t)reg : UINT8_MAX;
}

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

// Where the gc-live roots of a record start among its locations: after the
// three constants of the statepoint header and the deopt operands, which the
// third constant counts.
static uint32_t helixFirstRoot(const uint8_t *loc, uint16_t numLocs) {
    uint8_t type = 0;
    uint16_t reg = 0;
    int32_t value = 0;
    if (numLocs < 3u) {
        return 0;
    }
    for (int i = 0; i < 3; i++) {
        helixReadLocation(loc + HELIX_SM_LOCATION_BYTES * i, &type, &reg,
                          &value);
        if (type != HELIX_SM_LOC_CONSTANT) {
            return 0;
        }
    }
    return value >= 0 && (uint32_t)value + 3u <= numLocs ? (uint32_t)value + 3u
                                                         : 0u;
}

// How many locations the deopt operands of a record take: one for each word,
// or a single one (SIZE_MAX) if they can't be listed.
static size_t helixCountRawSlotWords(const uint8_t *loc, uint32_t firstRoot,
                                     uint16_t numLocs) {
    uint16_t reg = 0;
    int32_t offset = 0;
    size_t words = 0;
    for (uint32_t d = 3u; d < firstRoot; d += 3u) {
        const size_t run = helixRawSlotRun(loc + HELIX_SM_LOCATION_BYTES * d,
                                           firstRoot - d, &reg, &offset);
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
            word->dwarfRegNum = helixRegister(reg);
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

// Whether a function whose code is at `pro` starts by saving the frame pointer
// of its caller at the top of the frame.
static bool helixPrologueSavesFp(const uint8_t *pro, size_t avail,
                                 uint32_t stackSize) {
#if defined(__x86_64__) || defined(_M_X64)
    static const uint8_t endbr64[] = {0xf3, 0x0f, 0x1e, 0xfa};
    static const uint8_t pushMov[] = {0x55, 0x48, 0x89, 0xe5};
    if (stackSize < sizeof(void *) || stackSize % sizeof(void *) != 0) {
        return false;
    }
    if (avail >= 8u && memcmp(pro, endbr64, sizeof(endbr64)) == 0) {
        pro += sizeof(endbr64);
        avail -= sizeof(endbr64);
    }
    return avail >= 4u && memcmp(pro, pushMov, sizeof(pushMov)) == 0;
#else
    (void)pro;
    (void)avail;
    (void)stackSize;
    return false;
#endif
}

static bool helixPrologueSavesFpAtTop(const HelixStackMapSource *src,
                                      uintptr_t fnAddr, uint32_t stackSize) {
    if (src->textData == NULL || fnAddr < src->textVaddr ||
        fnAddr - src->textVaddr >= src->textSize) {
        return false;
    }
    const size_t at = fnAddr - src->textVaddr;
    return helixPrologueSavesFp(src->textData + at, src->textSize - at,
                                stackSize);
}

// Writes the root locations of the record at `off` to `out`. Returns how many.
static uint16_t helixDecodeLocations(const HelixStackMapSource *src, size_t off,
                                     HelixStackMapLocation *out,
                                     bool *outHasFpIndirect) {
    const uint16_t numLocs = loadU16(src->base + off + 14u);
    const uint8_t *first = src->base + off + HELIX_SM_RECORD_HEADER_BYTES;
    const uint32_t gcStartIdx = helixFirstRoot(first, numLocs);
    bool hasFpIndirect = false;
    uint16_t keptLocs = 0;
    if (gcStartIdx > 3u) {
        const size_t words = helixCountRawSlotWords(first, gcStartIdx, numLocs);
        keptLocs =
            helixKeepRawSlotWords(first + 3u * HELIX_SM_LOCATION_BYTES,
                                  gcStartIdx - 3u, words, out, &hasFpIndirect);
    }
    const uint16_t rawSlotWords = keptLocs;
    uint16_t lastBaseKeptIdx = HELIX_SM_NO_BASE;
    // Retain pointer-sized INDIRECT (3) stack slots and REGISTER (1) root
    // locations after the statepoint header and deopt operands.
    for (uint32_t l = gcStartIdx; l < numLocs; l++) {
        const uint8_t *loc = first + (size_t)l * HELIX_SM_LOCATION_BYTES;
        const uint8_t locType = loc[0];
        const uint8_t isDerived = (uint8_t)((l - gcStartIdx) & 1u);
        if (!isDerived) {
            lastBaseKeptIdx = HELIX_SM_NO_BASE;
        }
        if ((locType != HELIX_SM_LOC_INDIRECT &&
             locType != HELIX_SM_LOC_REGISTER) ||
            loadU16(loc + 2u) != sizeof(void *)) {
            continue;
        }
        const uint8_t dwarfReg = helixRegister(loadU16(loc + 4u));
        const int32_t normOff =
            (locType == HELIX_SM_LOC_REGISTER) ? 0 : (int32_t)loadU32(loc + 8u);
        // Deduplicate identical (locType, dwarfRegNum, offset) tuples once
        // while preserving the paired baseLocIndex for genuine derived pointer
        // slots. Self-rooted pairs (base == derived) collapse to isDerived = 0.
        bool dup = false;
        for (uint16_t k = rawSlotWords; k < keptLocs; k++) {
            HelixStackMapLocation *prev = &out[k];
            if (prev->locType == locType && prev->dwarfRegNum == dwarfReg &&
                prev->offset == normOff) {
                if (!isDerived) {
                    prev->isDerived = 0;
                    prev->baseLocIndex = HELIX_SM_NO_BASE;
                    lastBaseKeptIdx = k;
                } else if (k == lastBaseKeptIdx) {
                    prev->isDerived = 0;
                    prev->baseLocIndex = HELIX_SM_NO_BASE;
                } else if (prev->isDerived &&
                           prev->baseLocIndex == HELIX_SM_NO_BASE &&
                           lastBaseKeptIdx != HELIX_SM_NO_BASE) {
                    prev->baseLocIndex = lastBaseKeptIdx;
                }
                dup = true;
                break;
            }
        }
        if (dup) {
            continue;
        }
        out[keptLocs] = (HelixStackMapLocation){
            .offset = normOff,
            .baseLocIndex = isDerived ? lastBaseKeptIdx : HELIX_SM_NO_BASE,
            .dwarfRegNum = dwarfReg,
            .isDerived = isDerived,
            .locType = locType};
#if defined(__x86_64__) || defined(_M_X64)
        if (locType == HELIX_SM_LOC_INDIRECT && dwarfReg == 6u) {
            hasFpIndirect = true;
        }
#endif
        if (!isDerived) {
            lastBaseKeptIdx = keptLocs;
        }
        keptLocs++;
    }
    *outHasFpIndirect = hasFpIndirect;
    return keptLocs;
}

// Decodes the record of an entry in place. Several threads can walk stacks at
// once, so one of them decodes and the others wait; `reserved` is published
// last. Never allocates: other threads may be stopped inside malloc.
static void helixDecodeEntry(const HelixStackMap *map, HelixStackMapEntry *e,
                             uintptr_t returnAddr) {
    HelixStackMapSource *src = map->source;
    while (
        atomic_exchange_explicit(&src->decoding, true, memory_order_acquire)) {
        thread_yield();
    }
    if (__atomic_load_n(&e->reserved, __ATOMIC_RELAXED) ==
        HELIX_SM_ENTRY_ENCODED) {
        const size_t off = (size_t)e->locOffset * 8u;
        bool hasFpIndirect = false;
        uint16_t flags = 0;
        const size_t start = src->locationCount;
        src->currentPlace = e->locOffset;
        src->currentStart = start;
        __atomic_store_n(&src->current, e, __ATOMIC_RELEASE);
        atomic_thread_fence(memory_order_release);
        const uint16_t kept = helixDecodeLocations(
            src, off, &map->locations[start], &hasFpIndirect);
        if (hasFpIndirect &&
            helixPrologueSavesFpAtTop(
                src, returnAddr - loadU32(src->base + off + 8u),
                e->stackSize)) {
            flags |= HELIX_SM_ENTRY_FP_AT_TOP;
        }
        e->locOffset = (uint32_t)start;
        e->numLocations = kept;
        __atomic_store_n(&e->reserved, flags, __ATOMIC_RELEASE);
        __atomic_store_n(&src->locationCount, start + kept, __ATOMIC_RELEASE);
        __atomic_store_n(&src->current, NULL, __ATOMIC_RELEASE);
    }
    atomic_store_explicit(&src->decoding, false, memory_order_release);
}

void HelixStackMap_AfterForkChild(HelixStackMap *map) {
    HelixStackMapSource *src = map->source;
    if (src == NULL) {
        return;
    }
    if (src->current != NULL) {
        // The thread that decoded this entry is not in the child.
        src->current->locOffset = src->currentPlace;
        src->current->reserved = HELIX_SM_ENTRY_ENCODED;
        src->locationCount = src->currentStart;
        src->current = NULL;
    }
    atomic_store_explicit(&src->decoding, false, memory_order_relaxed);
}

#if defined(GC_ASSERTIONS)
bool HelixStackMap_HoldDecodingForTest(HelixStackMap *map, uintptr_t returnAddr,
                                       bool published) {
    HelixStackMapSource *src = map->source;
    for (size_t i = 0; i < map->entryCount; i++) {
        HelixStackMapEntry *e = &map->entries[i];
        if (map->returnAddrs[i] != returnAddr ||
            e->reserved != HELIX_SM_ENTRY_ENCODED) {
            continue;
        }
        helixDecodeEntry(map, e, returnAddr);
        if (!published) {
            e->reserved = HELIX_SM_ENTRY_ENCODED;
        }
        src->current = e;
        atomic_store(&src->decoding, true);
        return true;
    }
    return false;
}

size_t HelixStackMap_LocationCountForTest(const HelixStackMap *map) {
    return map->source->locationCount;
}
#endif

typedef struct HelixStackMapIndex {
    uintptr_t *returnAddrs;
    HelixStackMapEntry *entries;
    size_t count;
    size_t cap;
    bool hasLarge; // some record has more than HELIX_SM_LARGE_RECORD locations
} HelixStackMapIndex;

static bool helixIndexReserve(HelixStackMapIndex *index,
                              HelixStackMapSource *src, size_t more) {
    if (more <= index->cap - index->count) {
        return true;
    }
    size_t newCap = index->cap == 0 ? 64u : index->cap * 2u;
    while (newCap < index->count + more) {
        if (newCap > SIZE_MAX / (2u * sizeof(HelixStackMapEntry))) {
            return false;
        }
        newCap *= 2u;
    }
    size_t newAddrsBytes = newCap * sizeof(uintptr_t);
    uintptr_t *addrs = (uintptr_t *)helixSmRealloc(
        index->returnAddrs, src->returnAddrsBytes, newAddrsBytes);
    if (addrs == NULL) {
        return false;
    }
    index->returnAddrs = addrs;
    src->returnAddrsBytes = newAddrsBytes;
    size_t newEntriesBytes = newCap * sizeof(HelixStackMapEntry);
    HelixStackMapEntry *entries = (HelixStackMapEntry *)helixSmRealloc(
        index->entries, src->entriesBytes, newEntriesBytes);
    if (entries == NULL) {
        return false;
    }
    index->entries = entries;
    src->entriesBytes = newEntriesBytes;
    index->cap = newCap;
    return true;
}

// Walks the headers of all records: checks that every record lies inside the
// section, and notes its return address, frame size and place.
static bool helixStackMapIndexRecords(HelixStackMap *map,
                                      HelixStackMapSource *src,
                                      HelixStackMapIndex *index) {
    const uint8_t *base = src->base;
    const size_t size = src->size;
    size_t off = 0;
    map->minReturnAddr = UINTPTR_MAX;
    // An entry keeps the place of its locations in 32 bits.
    const uint64_t maxPlaces = SIZE_MAX / sizeof(HelixStackMapLocation);
    const uint64_t maxLocations =
        maxPlaces < UINT32_MAX ? maxPlaces : UINT32_MAX;

    // A linked ELF `.llvm_stackmaps` section concatenates one StackMap v3
    // chunk per object file that contained statepoints.
    while (off < size) {
        if (size - off < HELIX_SM_HEADER_BYTES) {
            return false;
        }
        // Only LLVM StackMap format v3 (LLVM 3.7+ including LLVM 16).
        if (base[off] != 3u) {
            return false;
        }
        const uint32_t numFunctions = loadU32(base + off + 4u);
        const uint32_t numConstants = loadU32(base + off + 8u);
        const uint32_t numRecords = loadU32(base + off + 12u);
        off += HELIX_SM_HEADER_BYTES;
        const size_t functions = off;
        if (numFunctions > (size - off) / HELIX_SM_FUNCTION_BYTES) {
            return false;
        }
        off += (size_t)numFunctions * HELIX_SM_FUNCTION_BYTES;
        if (numConstants > (size - off) / 8u) {
            return false;
        }
        off += (size_t)numConstants * 8u;
        if (numRecords > (size - off) / (HELIX_SM_RECORD_HEADER_BYTES +
                                         HELIX_SM_LIVE_OUTS_BYTES) ||
            !helixIndexReserve(index, src, numRecords)) {
            return false;
        }

        uint32_t funcIdx = 0;
        uint64_t funcRecRem = 0;
        uintptr_t fnAddr = 0;
        uint32_t stackSize = 0;
        for (uint32_t r = 0; r < numRecords; r++) {
            while (funcRecRem == 0 && funcIdx < numFunctions) {
                const uint8_t *fn = base + functions +
                                    (size_t)funcIdx * HELIX_SM_FUNCTION_BYTES;
                const uint64_t fnStackSize = loadU64(fn + 8u);
                fnAddr = (uintptr_t)loadU64(fn);
                stackSize =
                    fnStackSize <= UINT32_MAX ? (uint32_t)fnStackSize : 0u;
                funcRecRem = loadU64(fn + 16u);
                funcIdx++;
            }
            if (funcRecRem == 0) { // a record of no function
                fnAddr = 0;
                stackSize = 0;
            } else {
                funcRecRem--;
            }

            if (off > size || size - off < HELIX_SM_RECORD_HEADER_BYTES) {
                return false;
            }
            const size_t record = off;
            const uint16_t numLocs = loadU16(base + off + 14u);
            off += HELIX_SM_RECORD_HEADER_BYTES;
            const size_t locBytes = (size_t)numLocs * HELIX_SM_LOCATION_BYTES;
            if (locBytes > size - off) {
                return false;
            }
            const uint32_t firstRoot = helixFirstRoot(base + off, numLocs);
            const size_t rawWords =
                helixCountRawSlotWords(base + off, firstRoot, numLocs);
            src->locationCap +=
                numLocs - firstRoot + (rawWords == SIZE_MAX ? 1u : rawWords);
            if (src->locationCap > maxLocations) {
                return false;
            }
            index->hasLarge |= numLocs > HELIX_SM_LARGE_RECORD;
            off = align8(off + locBytes);
            if (off > size || size - off < HELIX_SM_LIVE_OUTS_BYTES) {
                return false;
            }
            const size_t liveOutBytes = (size_t)loadU16(base + off + 2u) * 4u;
            off += HELIX_SM_LIVE_OUTS_BYTES;
            if (liveOutBytes > size - off) {
                return false;
            }
            off = align8(off + liveOutBytes);

            const uintptr_t returnAddr = fnAddr + loadU32(base + record + 8u);
            if (returnAddr < map->minReturnAddr) {
                map->minReturnAddr = returnAddr;
            }
            if (returnAddr > map->maxReturnAddr) {
                map->maxReturnAddr = returnAddr;
            }
            index->returnAddrs[index->count] = returnAddr;
            HelixStackMapEntry *e = &index->entries[index->count++];
            e->stackSize = stackSize;
            e->locOffset = (uint32_t)(record / 8u);
            e->numLocations = numLocs; // as encoded
            e->reserved = HELIX_SM_ENTRY_ENCODED;
        }
        map->numFunctions += numFunctions;
        map->numConstants += numConstants;
    }
    if (index->count == 0) {
        map->minReturnAddr = 0;
    }
    return true;
}

static bool helixStackMapParseImpl(HelixStackMap *map, const uint8_t *base,
                                   size_t size, const uint8_t *textData,
                                   uintptr_t textVaddr, size_t textSize) {
    if (map == NULL) {
        return false;
    }
    memset(map, 0, sizeof(*map));
    // An entry keeps the place of its record, a multiple of 8, in 32 bits.
    if (base == NULL || size < HELIX_SM_HEADER_BYTES ||
        size / 8u > UINT32_MAX) {
        return false;
    }
    HelixStackMapSource *src =
        (HelixStackMapSource *)helixSmCalloc(1, sizeof(HelixStackMapSource));
    if (src == NULL) {
        return false;
    }
    src->base = base;
    src->size = size;
    src->textData = textData;
    src->textVaddr = textVaddr;
    src->textSize = textSize;
    atomic_init(&src->decoding, false);
    map->source = src;

    HelixStackMapIndex index = {NULL, NULL, 0, 0, false};
    bool ok = helixIndexReserve(&index, src, size / 128u) &&
              helixStackMapIndexRecords(map, src, &index);
    map->returnAddrs = index.returnAddrs;
    map->entries = index.entries;
    map->entryCount = index.count;
    map->numRecords = (uint32_t)index.count;
    if (ok && index.count > 0) {
        map->hashSlots = buildHashTable(index.returnAddrs, index.count,
                                        &map->hashMask, &src->hashSlotsBytes);
        ok = map->hashSlots != NULL;
    }
    if (ok && src->locationCap > 0) {
        // Untouched pages of this cost no memory on most systems.
        size_t locBytes = src->locationCap * sizeof(HelixStackMapLocation);
        map->locations = (HelixStackMapLocation *)helixSmMalloc(locBytes);
        if (map->locations != NULL) {
            src->locationsBytes = locBytes;
        }
        ok = map->locations != NULL;
    }
    for (size_t i = 0; ok && index.hasLarge && i < index.count; i++) {
        if (index.entries[i].numLocations > HELIX_SM_LARGE_RECORD) {
            helixDecodeEntry(map, &index.entries[i], index.returnAddrs[i]);
        }
    }
    if (!ok) {
        HelixStackMap_Destroy(map);
    }
    return ok;
}

bool HelixStackMap_Parse(HelixStackMap *map, const uint8_t *base, size_t size) {
    return helixStackMapParseImpl(map, base, size, NULL, 0, 0);
}

// Stack maps of the plugin. The linker puts the functions in the order of their
// code, so a binary search finds the one that a return address belongs to, and
// a second one finds the call among those of the function.

_Static_assert(sizeof(HelixStackMapEntry) == 12, "the plugin writes 12 bytes");
_Static_assert(sizeof(HelixStackMapLocation) == 8, "the plugin writes 8 bytes");

// Stacks return to the same few calls again and again, so the results of
// searches are kept. A power of two.
#define HELIX_SM_FOUND_SLOTS 4096u

static inline const HelixStackMapFunction *
helixFunctionAt(const HelixStackMap *map, uint32_t i) {
    return &map->functions[map->functionOrder != NULL ? map->functionOrder[i]
                                                      : i];
}

static inline uintptr_t helixFirstCall(const HelixStackMapFunction *f) {
    return (uintptr_t)&f->firstCall + (uintptr_t)(intptr_t)f->firstCall;
}

static inline const uint32_t *helixCallsOf(const HelixStackMapFunction *f) {
    return (const uint32_t *)((uintptr_t)&f->calls +
                              (uintptr_t)(intptr_t)f->calls);
}

// The last function whose first call returns at or before `returnAddr`, which
// is not less than minReturnAddr.
static const HelixStackMapFunction *helixFindFunction(const HelixStackMap *map,
                                                      uintptr_t returnAddr) {
    uint32_t low = 0, count = map->numFunctions;
    while (count > 1) {
        const uint32_t half = count / 2;
        if (helixFirstCall(helixFunctionAt(map, low + half)) <= returnAddr) {
            low += half;
        }
        count -= half;
    }
    return helixFunctionAt(map, low);
}

static const HelixStackMapEntry *helixSearchInPlace(const HelixStackMap *map,
                                                    uintptr_t returnAddr) {
    const HelixStackMapFunction *f = helixFindFunction(map, returnAddr);
    const uint32_t *calls = helixCallsOf(f);
    const uint32_t numCalls = calls[0];
    if (numCalls == 0u) {
        return NULL;
    }
    const uint32_t *offsets = calls + 1;
    const uintptr_t offset = returnAddr - helixFirstCall(f) + offsets[0];
    uint32_t low = 0, count = numCalls;
    while (count > 1) {
        const uint32_t half = count / 2;
        if (offsets[low + half] <= offset) {
            low += half;
        }
        count -= half;
    }
    if (offsets[low] != offset) {
        return NULL;
    }
    return (const HelixStackMapEntry *)((const uint8_t *)calls +
                                        offsets[numCalls + low]);
}

// A slot holds the distance of the return address from the first one of all,
// plus one, and in the lower half the distance of the entry from the functions,
// which is 0 if there is none.
static const HelixStackMapEntry *helixFindInPlace(const HelixStackMap *map,
                                                  uintptr_t returnAddr) {
#if UINTPTR_MAX > UINT32_MAX
    const uint32_t key = (uint32_t)(returnAddr - map->minReturnAddr) + 1u;
    uint64_t *slot =
        &map->found[helixStackMapHash(returnAddr) & (HELIX_SM_FOUND_SLOTS - 1)];
    const uint64_t known = __atomic_load_n(slot, __ATOMIC_RELAXED);
    if ((uint32_t)(known >> 32) == key) {
        const int32_t place = (int32_t)(uint32_t)known;
        return place == 0
                   ? NULL
                   : (const HelixStackMapEntry *)((uintptr_t)map->functions +
                                                  (uintptr_t)(intptr_t)place);
    }
    const HelixStackMapEntry *e = helixSearchInPlace(map, returnAddr);
    const intptr_t place =
        e == NULL ? 0 : (intptr_t)((uintptr_t)e - (uintptr_t)map->functions);
    if (place == (int32_t)place) {
        __atomic_store_n(slot, (uint64_t)key << 32 | (uint32_t)(int32_t)place,
                         __ATOMIC_RELAXED);
    }
    return e;
#else
    return helixSearchInPlace(map, returnAddr);
#endif
}

typedef struct HelixStackMapPlace {
    uintptr_t firstCall;
    uint32_t index;
} HelixStackMapPlace;

static int helixComparePlaces(const void *a, const void *b) {
    const uintptr_t x = ((const HelixStackMapPlace *)a)->firstCall;
    const uintptr_t y = ((const HelixStackMapPlace *)b)->firstCall;
    return x < y ? -1 : x > y;
}

// For linkers that leave the functions in another order.
static uint32_t *helixOrderFunctions(const HelixStackMapFunction *functions,
                                     uint32_t count) {
    size_t placesBytes = (size_t)count * sizeof(HelixStackMapPlace);
    size_t orderBytes = (size_t)count * sizeof(uint32_t);
    HelixStackMapPlace *places =
        (HelixStackMapPlace *)helixSmMalloc(placesBytes);
    uint32_t *order = (uint32_t *)helixSmMalloc(orderBytes);
    if (places != NULL && order != NULL) {
        for (uint32_t i = 0; i < count; i++) {
            places[i].firstCall = helixFirstCall(&functions[i]);
            places[i].index = i;
        }
        qsort(places, count, sizeof(HelixStackMapPlace), helixComparePlaces);
        for (uint32_t i = 0; i < count; i++) {
            order[i] = places[i].index;
        }
    } else {
        helixSmFree(order, orderBytes);
        order = NULL;
    }
    helixSmFree(places, placesBytes);
    return order;
}

bool HelixStackMap_LoadInPlace(HelixStackMap *map,
                               const HelixStackMapFunction *functions,
                               size_t numFunctions) {
    if (map == NULL) {
        return false;
    }
    memset(map, 0, sizeof(*map));
    if (functions == NULL || numFunctions == 0 || numFunctions > INT32_MAX) {
        return false;
    }
    for (size_t i = 0; i < numFunctions; i++) {
        const uint32_t *calls = helixCallsOf(&functions[i]);
        if (calls[0] == 0u || calls[calls[0]] < calls[1]) {
            return false;
        }
    }
    map->functions = functions;
    map->numFunctions = (uint32_t)numFunctions;
    for (size_t i = 1; i < numFunctions; i++) {
        if (helixFirstCall(&functions[i - 1]) >=
            helixFirstCall(&functions[i])) {
            map->functionOrder =
                helixOrderFunctions(functions, (uint32_t)numFunctions);
            if (map->functionOrder == NULL) {
                HelixStackMap_Destroy(map);
                return false;
            }
            break;
        }
    }
    const HelixStackMapFunction *last =
        helixFunctionAt(map, (uint32_t)numFunctions - 1);
    const uint32_t *lastCalls = helixCallsOf(last);
    map->minReturnAddr = helixFirstCall(helixFunctionAt(map, 0));
    map->maxReturnAddr =
        helixFirstCall(last) + (lastCalls[lastCalls[0]] - lastCalls[1]);
    map->found =
        (uint64_t *)helixSmCalloc(HELIX_SM_FOUND_SLOTS, sizeof(uint64_t));
    if (map->found == NULL || map->maxReturnAddr < map->minReturnAddr ||
        map->maxReturnAddr - map->minReturnAddr >= UINT32_MAX) {
        HelixStackMap_Destroy(map);
        return false;
    }
    return true;
}

size_t HelixStackMap_CountRecords(const HelixStackMap *map) {
    size_t records = map->numRecords;
    if (map->functions != NULL) {
        for (uint32_t i = 0; i < map->numFunctions; i++) {
            records += helixCallsOf(&map->functions[i])[0];
        }
    }
    return records;
}

bool HelixStackMap_ReadsFpAtTop(const HelixStackMap *map,
                                const HelixStackMapEntry *entry,
                                uintptr_t returnAddr) {
    returnAddr = HelixStackMap_StripReturnAddr(returnAddr);
    if (map->functions == NULL || returnAddr < map->minReturnAddr ||
        returnAddr > map->maxReturnAddr) {
        return false;
    }
#if defined(__OpenBSD__)
    return false; // code there can only be executed, not read
#else
    const HelixStackMapFunction *f = helixFindFunction(map, returnAddr);
    const uintptr_t start = helixFirstCall(f) - helixCallsOf(f)[1];
    return helixPrologueSavesFp((const uint8_t *)start, returnAddr - start,
                                entry->stackSize);
#endif
}

size_t HelixStackMap_AccountedBytes(const HelixStackMap *map) {
    if (map == NULL) {
        return 0u;
    }
    size_t total = 0u;
    if (map->source != NULL) {
        const HelixStackMapSource *src = map->source;
        total += sizeof(HelixStackMapSource);
        total += src->returnAddrsBytes;
        total += src->entriesBytes;
        total += src->hashSlotsBytes;
        total += src->locationsBytes;
#if defined(HELIX_SM_ELF)
        if (src->mapped != NULL) {
            total += src->mappedSize;
        }
#endif
    }
    if (map->functionOrder != NULL) {
        total += (size_t)map->numFunctions * sizeof(uint32_t);
    }
    if (map->found != NULL) {
        total += (size_t)HELIX_SM_FOUND_SLOTS * sizeof(uint64_t);
    }
    return total;
}

void HelixStackMap_Destroy(HelixStackMap *map) {
    if (map == NULL) {
        return;
    }
    if (map->source != NULL) {
        HelixStackMapSource *src = map->source;
#if defined(HELIX_SM_ELF)
        if (src->mapped != NULL) {
            munmap(src->mapped, src->mappedSize);
            helixSmSubBytes(src->mappedSize);
        }
#endif
        helixSmFree(map->hashSlots, src->hashSlotsBytes);
        helixSmFree(map->returnAddrs, src->returnAddrsBytes);
        helixSmFree(map->entries, src->entriesBytes);
        helixSmFree(map->locations, src->locationsBytes);
        helixSmFree(src, sizeof(HelixStackMapSource));
    }
    if (map->functionOrder != NULL) {
        helixSmFree(map->functionOrder,
                    (size_t)map->numFunctions * sizeof(uint32_t));
    }
    if (map->found != NULL) {
        helixSmFree(map->found,
                    (size_t)HELIX_SM_FOUND_SLOTS * sizeof(uint64_t));
    }
    memset(map, 0, sizeof(*map));
}

const HelixStackMapEntry *HelixStackMap_FindRecord(const HelixStackMap *map,
                                                   uintptr_t returnAddr) {
    returnAddr = HelixStackMap_StripReturnAddr(returnAddr);
    if (map == NULL || (map->entryCount == 0 && map->functions == NULL) ||
        returnAddr < map->minReturnAddr || returnAddr > map->maxReturnAddr) {
        return NULL;
    }
    if (map->functions != NULL) {
        return helixFindInPlace(map, returnAddr);
    }
    const uint32_t *slots = map->hashSlots;
    const uintptr_t *addrs = map->returnAddrs;
    const uint32_t mask = map->hashMask;
    uint32_t idx = helixStackMapHash(returnAddr) & mask;
    for (;;) {
        uint32_t ei = slots[idx];
        if (ei == HELIX_SM_HASH_EMPTY) {
            return NULL;
        }
        if (addrs[ei] == returnAddr) {
            HelixStackMapEntry *e = &map->entries[ei];
            if (__atomic_load_n(&e->reserved, __ATOMIC_ACQUIRE) ==
                HELIX_SM_ENTRY_ENCODED) {
                helixDecodeEntry(map, e, returnAddr);
            }
            return e;
        }
        idx = (idx + 1u) & mask;
    }
}

uint64_t HelixStackMap_GetFrameSize(const HelixStackMap *map,
                                    uintptr_t returnAddr) {
    const HelixStackMapEntry *entry = HelixStackMap_FindRecord(map, returnAddr);
    return entry != NULL ? entry->stackSize : 0;
}

static inline bool
resolveLocationSlot(const HelixStackMapLocation *loc, uintptr_t framePtr,
                    uintptr_t stackPtr,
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
    // helixDecodeLocations or by the statepoint plugin.
    const bool needRuntimeDedup = (framePtr != 0 || calleeSavedSlot != NULL);
    uintptr_t seenInline[64];
    size_t seenCount = 0;
    size_t visited = 0;
    const HelixStackMapLocation *baseLoc = HelixStackMap_Locations(map, entry);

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

typedef struct HelixElf64Ehdr {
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
} HelixElf64Ehdr;

typedef struct HelixElf64Shdr {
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
} HelixElf64Shdr;

_Static_assert(sizeof(HelixElf64Ehdr) == 64, "ELF64 Ehdr is 64 bytes");
_Static_assert(sizeof(HelixElf64Shdr) == 64, "ELF64 Shdr is 64 bytes");

bool HelixStackMap_ParseElf64(HelixStackMap *map, const uint8_t *buf,
                              size_t fsize, bool *outIsPie) {
    if (outIsPie != NULL) {
        *outIsPie = false;
    }
    if (map == NULL) {
        return false;
    }
    memset(map, 0, sizeof(*map));
    if (buf == NULL || fsize < sizeof(HelixElf64Ehdr)) {
        return false;
    }

    static const uint8_t kElfMag[4] = {0x7fu, 'E', 'L', 'F'};
    HelixElf64Ehdr eh;
    memcpy(&eh, buf, sizeof(eh));
    if (memcmp(eh.e_ident, kElfMag, sizeof(kElfMag)) != 0 ||
        eh.e_ident[4] != 2u /* ELFCLASS64 */ ||
        eh.e_ident[5] != 1u /* ELFDATA2LSB */) {
        return false;
    }
    if (eh.e_shoff == 0u || eh.e_shoff > fsize ||
        eh.e_shentsize != sizeof(HelixElf64Shdr) ||
        sizeof(HelixElf64Shdr) > fsize - (size_t)eh.e_shoff) {
        return false;
    }

    HelixElf64Shdr sh0;
    memcpy(&sh0, buf + (size_t)eh.e_shoff, sizeof(sh0));
    uint64_t shnum64 = eh.e_shnum == 0u ? sh0.sh_size : (uint64_t)eh.e_shnum;
    uint64_t shstrndx64 = eh.e_shstrndx == 0xffffu /* SHN_XINDEX */
                              ? (uint64_t)sh0.sh_link
                              : (uint64_t)eh.e_shstrndx;
    size_t maxSections = (fsize - (size_t)eh.e_shoff) / sizeof(HelixElf64Shdr);
    if (shnum64 == 0u || shnum64 > maxSections || eh.e_shstrndx == 0u ||
        shstrndx64 >= shnum64) {
        return false;
    }
    size_t shnum = (size_t)shnum64;
    size_t shstrndx = (size_t)shstrndx64;

    HelixElf64Shdr strSh;
    memcpy(&strSh, buf + (size_t)eh.e_shoff + shstrndx * sizeof(HelixElf64Shdr),
           sizeof(strSh));
    if (strSh.sh_type == 8u /* SHT_NOBITS */ || strSh.sh_size == 0u ||
        strSh.sh_offset > fsize ||
        strSh.sh_size > fsize - (size_t)strSh.sh_offset) {
        return false;
    }
    const char *shstr = (const char *)(buf + (size_t)strSh.sh_offset);
    size_t shstrSize = (size_t)strSh.sh_size;

    const uint8_t *secData = NULL;
    size_t secSize = 0u;
    const uint8_t *textData = NULL;
    uintptr_t textVaddr = 0u;
    size_t textSize = 0u;
    for (size_t i = 0; i < shnum; i++) {
        HelixElf64Shdr sh;
        memcpy(&sh, buf + (size_t)eh.e_shoff + i * sizeof(HelixElf64Shdr),
               sizeof(sh));
        if (sh.sh_name >= shstrSize) {
            return false;
        }
        const char *name = shstr + sh.sh_name;
        if (memchr(name, '\0', shstrSize - sh.sh_name) == NULL) {
            return false;
        }
        if (strcmp(name, ".llvm_stackmaps") == 0) {
            if (sh.sh_type == 8u /* SHT_NOBITS */ || sh.sh_size == 0u ||
                sh.sh_offset > fsize ||
                sh.sh_size > fsize - (size_t)sh.sh_offset) {
                return false;
            }
            secData = buf + (size_t)sh.sh_offset;
            secSize = (size_t)sh.sh_size;
        } else if (strcmp(name, ".text") == 0) {
            if (sh.sh_type != 8u /* SHT_NOBITS */ && sh.sh_size > 0u) {
                if (sh.sh_offset > fsize ||
                    sh.sh_size > fsize - (size_t)sh.sh_offset) {
                    return false;
                }
                textData = buf + (size_t)sh.sh_offset;
                textVaddr = (uintptr_t)sh.sh_addr;
                textSize = (size_t)sh.sh_size;
            }
        }
    }
    if (secData == NULL || secSize == 0u) {
        return false;
    }
    if (outIsPie != NULL) {
        *outIsPie = (eh.e_type == 3u /* ET_DYN */);
    }
    return helixStackMapParseImpl(map, secData, secSize, textData, textVaddr,
                                  textSize);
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
    const uint8_t *secData =
        getsectiondata((const struct mach_header_64 *)hdr, "__LLVM_STACKMAPS",
                       "__llvm_stackmaps", &secSize);
#else
    const uint8_t *secData =
        getsectiondata(hdr, "__LLVM_STACKMAPS", "__llvm_stackmaps", &secSize);
#endif
    if (secData == NULL || secSize == 0) {
        return false;
    }
    return HelixStackMap_Parse(map, secData, (size_t)secSize);
}
#elif defined(HELIX_SM_ELF)
#include <elf.h>
#include <fcntl.h>
#include <link.h>
#include <stdio.h>
#include <sys/stat.h>
#include <unistd.h>

// The functions with stack maps in the format of the statepoint plugin. Hidden:
// a library that has none must not find those of the program.
extern const HelixStackMapFunction __start_helix_sm_index[]
    __attribute__((weak, visibility("hidden")));
extern const HelixStackMapFunction __stop_helix_sm_index[]
    __attribute__((weak, visibility("hidden")));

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

    uintptr_t idxStart = (uintptr_t)__start_helix_sm_index;
    uintptr_t idxStop = (uintptr_t)__stop_helix_sm_index;
    if (idxStart != 0u && idxStop > idxStart) {
        return HelixStackMap_LoadInPlace(
            map, __start_helix_sm_index,
            (size_t)((idxStop - idxStart) / sizeof(HelixStackMapFunction)));
    }

    uintptr_t slide = helixQueryMainImageSlide();

    // Fast strip-resistant zero-I/O path via linker-provided section symbols.
    uintptr_t smStart = (uintptr_t)__start___llvm_stackmaps;
    uintptr_t smStop = (uintptr_t)__stop___llvm_stackmaps;
    if (smStart != 0u && smStop > smStart) {
        size_t secSize = (size_t)(smStop - smStart);
        if (outSlide != NULL) {
            *outSlide = slide;
        }
        return HelixStackMap_Parse(map, __start___llvm_stackmaps, secSize);
    }

    // Fallback: mmap /proc/self/exe and parse .llvm_stackmaps section header.
    int fd = open("/proc/self/exe", O_RDONLY);
    if (fd < 0) {
        return false;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || st.st_size <= (off_t)sizeof(HelixElf64Ehdr)) {
        close(fd);
        return false;
    }
    size_t fsize = (size_t)st.st_size;
    void *mapped = mmap(NULL, fsize, PROT_READ, MAP_PRIVATE, fd, 0);
    close(fd);
    if (mapped == MAP_FAILED) {
        return false;
    }

    bool isPie = false;
    if (!HelixStackMap_ParseElf64(map, (const uint8_t *)mapped, fsize,
                                  &isPie)) {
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
                if (fscanf(mf, "%lx-%*x %7s %lx", &start, perms, &offset) ==
                    3) {
                    *outSlide = (uintptr_t)(start - offset);
                }
                fclose(mf);
            }
        }
    }

    // Records are decoded later, so the file stays mapped.
    map->source->mapped = mapped;
    map->source->mappedSize = fsize;
    helixSmAddBytes(fsize);
    return true;
}
#elif defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>

// The start of the module this code is linked into
extern const IMAGE_DOS_HEADER __ImageBase;

// The linkers for Windows cut the names of sections down to 8 characters
#define HELIX_SM_PE_SECTION ".llvm_st"
_Static_assert(sizeof(HELIX_SM_PE_SECTION) - 1 == IMAGE_SIZEOF_SHORT_NAME,
               "a section name fills the whole field");

bool HelixStackMap_LoadFromSelfElf(HelixStackMap *map, uint8_t **outRawBuf,
                                   uintptr_t *outSlide) {
    if (map == NULL) {
        return false;
    }
    if (outRawBuf != NULL) {
        *outRawBuf = NULL;
    }
    // The system has relocated the addresses in the table already
    if (outSlide != NULL) {
        *outSlide = 0;
    }
    const uint8_t *image = (const uint8_t *)&__ImageBase;
    const IMAGE_NT_HEADERS *headers =
        (const IMAGE_NT_HEADERS *)(image + __ImageBase.e_lfanew);
    const IMAGE_SECTION_HEADER *section = IMAGE_FIRST_SECTION(headers);
    for (WORD i = 0; i < headers->FileHeader.NumberOfSections; i++) {
        if (memcmp(section[i].Name, HELIX_SM_PE_SECTION,
                   IMAGE_SIZEOF_SHORT_NAME) == 0) {
            return HelixStackMap_Parse(map, image + section[i].VirtualAddress,
                                       section[i].Misc.VirtualSize);
        }
    }
    return false;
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
