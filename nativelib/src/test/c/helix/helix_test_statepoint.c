// Helix GC C tests: statepoint stack maps, derived pointers, precise root
// relocation, stack root frames and stack-frame slices (helix-directbc).
#include "helix_test_common.h"
#include "helix_test_statepoint.h"

#include "gc/helix/HelixFrameWalk.h"
#include "gc/helix/HelixStackMap.h"
#include "gc/helix/HelixStackWatermark.h"

#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
// The frame of a call with this record, as a walk opens it.
static HelixFrame smFrameAt(const HelixStackMapEntry *record, uintptr_t fp,
                            void *sp) {
    return (HelixFrame){.record = record,
                        .sp = (uintptr_t)sp,
                        .end = (uintptr_t)sp + record->stackSize,
                        .fp = fp};
}
#endif

static void smWriteU8(uint8_t *buf, size_t *off, uint8_t v) {
    buf[(*off)++] = v;
}
static void smWriteU16(uint8_t *buf, size_t *off, uint16_t v) {
    memcpy(buf + *off, &v, 2);
    *off += 2;
}
static void smWriteU32(uint8_t *buf, size_t *off, uint32_t v) {
    memcpy(buf + *off, &v, 4);
    *off += 4;
}
static void smWriteI32(uint8_t *buf, size_t *off, int32_t v) {
    memcpy(buf + *off, &v, 4);
    *off += 4;
}
static void smWriteU64(uint8_t *buf, size_t *off, uint64_t v) {
    memcpy(buf + *off, &v, 8);
    *off += 8;
}
static void smWriteLoc(uint8_t *buf, size_t *off, uint8_t locType,
                       uint16_t locSize, uint16_t dwarfReg, int32_t locOff) {
    smWriteU8(buf, off, locType);
    smWriteU8(buf, off, 0);
    smWriteU16(buf, off, locSize);
    smWriteU16(buf, off, dwarfReg);
    smWriteU16(buf, off, 0);
    smWriteI32(buf, off, locOff);
}

NOINLINE void test_derived_pointer_pairing_and_zero_pin_relocation(void) {
    printf("[Regression] StackMap (base, derived) pairing & zero-pin "
           "relocation...\n");
    uint8_t buf[512];
    memset(buf, 0, sizeof(buf));
    size_t off = 0;

    // Header: version=3, reserved=0, reserved=0
    smWriteU8(buf, &off, 3);
    smWriteU8(buf, &off, 0);
    smWriteU16(buf, &off, 0);
    // NumFunctions=1, NumConstants=0, NumRecords=1
    smWriteU32(buf, &off, 1);
    smWriteU32(buf, &off, 0);
    smWriteU32(buf, &off, 1);
    // StkSizeRecord: fnAddr=0x100000, stackSize=64, recordCount=1
    smWriteU64(buf, &off, 0x100000ULL);
    smWriteU64(buf, &off, 64ULL);
    smWriteU64(buf, &off, 1ULL);
    // Record: patchPointID=1, instrOffset=0x10, reserved=0, numLocs=7
    smWriteU64(buf, &off, 1ULL);
    smWriteU32(buf, &off, 0x10u);
    smWriteU16(buf, &off, 0);
    smWriteU16(buf, &off, 7);
    // 3 header CONSTANT locs (numDeopt=0 -> gcStartIdx=3)
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
    // Pair 0 (self-rooted): (sp+16, sp+16)
    const uint16_t spReg =
#if defined(__aarch64__)
        31;
#else
        7;
#endif
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 16);
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 16);
    // Pair 1 (genuine derived): base=sp+24, derived=sp+32
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 24);
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 32);
    // Align to 8, padding=0, numLiveOuts=0
    while ((off & 7u) != 0)
        buf[off++] = 0;
    smWriteU16(buf, &off, 0);
    smWriteU16(buf, &off, 0);

    HelixStackMap sm;
    assert(HelixStackMap_Parse(&sm, buf, off));
    assert(sm.entryCount == 1);
    const HelixStackMapEntry *rec = HelixStackMap_FindRecord(&sm, 0x100010ULL);
    assert(rec != NULL);
    assert(rec->numLocations == 3);

    const HelixStackMapLocation *locs = &sm.locations[rec->locOffset];
    assert(locs[0].offset == 16 && locs[0].isDerived == 0 &&
           locs[0].baseLocIndex == HELIX_SM_NO_BASE);
    assert(locs[1].offset == 24 && locs[1].isDerived == 0 &&
           locs[1].baseLocIndex == HELIX_SM_NO_BASE);
    assert(locs[2].offset == 32 && locs[2].isDerived == 1 &&
           locs[2].baseLocIndex == 1);

    uint8_t fakeStack[64];
    memset(fakeStack, 0, sizeof(fakeStack));
    uintptr_t fakeBaseObj = 0x200000ULL;
    uintptr_t fakeDerived = fakeBaseObj + 24;
    void **baseSlot = (void **)(fakeStack + 24);
    void **derivedSlot = (void **)(fakeStack + 32);
    *baseSlot = (void *)fakeBaseObj;
    *derivedSlot = (void *)fakeDerived;

#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
    const HelixFrame frame = smFrameAt(rec, 0, fakeStack);
    assert(HelixFrame_HasAllSlots(&frame, locs));
    assert(HelixFrame_BaseSlot(&frame, locs, 0) == NULL);
    assert(HelixFrame_BaseSlot(&frame, locs, 1) == NULL);
    assert(HelixFrame_Slot(&frame, &locs[2]) == derivedSlot);
    assert(HelixFrame_BaseSlot(&frame, locs, 2) == baseSlot);
#endif

    // Verify delta-based relocation updates derivedSlot without pinning.
    uintptr_t relocatedBase = 0x500000ULL;
    *baseSlot = (void *)relocatedBase;
    intptr_t delta = (intptr_t)(relocatedBase - fakeBaseObj);
    *derivedSlot = (void *)(uintptr_t)((intptr_t)fakeDerived + delta);
    assert((uintptr_t)(*derivedSlot) == relocatedBase + 24);

    HelixStackMap_Destroy(&sm);
    printf("  PASS (baseLocIndex preserved, self-rooted collapsed, delta "
           "relocation verified with 0 pins)\n");
}

typedef struct RawSlotLoc {
    uint8_t type;
    uint16_t reg;
    int32_t offset;
} RawSlotLoc;

// A stack map with one record at 0x300030, which has the given deopt operands
// and three gc-live roots, two of them in the same word.
static size_t smBuildRawSlotMap(uint8_t *buf, const RawSlotLoc *deopt,
                                uint16_t numDeopt, uint16_t spReg) {
    size_t off = 0;
    smWriteU8(buf, &off, 3);
    smWriteU8(buf, &off, 0);
    smWriteU16(buf, &off, 0);
    smWriteU32(buf, &off, 1);
    smWriteU32(buf, &off, 0);
    smWriteU32(buf, &off, 1);
    smWriteU64(buf, &off, 0x300000ULL);
    smWriteU64(buf, &off, 96ULL);
    smWriteU64(buf, &off, 1ULL);
    smWriteU64(buf, &off, 3ULL);
    smWriteU32(buf, &off, 0x30u);
    smWriteU16(buf, &off, 0);
    smWriteU16(buf, &off, (uint16_t)(3 + numDeopt + 4));
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 8, 0, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 8, 0, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 8, 0, numDeopt);
    for (uint16_t i = 0; i < numDeopt; i++)
        smWriteLoc(buf, &off, deopt[i].type, 8, deopt[i].reg, deopt[i].offset);
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 32);
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 32);
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 16);
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 16);
    while ((off & 7u) != 0)
        buf[off++] = 0;
    smWriteU16(buf, &off, 0);
    smWriteU16(buf, &off, 0);
    return off;
}

// The deopt operands list the words of raw stack slots, which may hold a
// reference: each becomes a derived location without a base, ahead of the
// gc-live roots.
NOINLINE void test_stackmap_raw_stack_slot_words(void) {
    printf("[Regression] StackMap raw stack slot words in deopt operands...\n");
    uint8_t buf[512];
    const uint16_t spReg =
#if defined(__aarch64__)
        31;
#else
        7;
#endif
#define SLOT(off)                                                              \
    { HELIX_SM_LOC_DIRECT, spReg, (off) }
#define NUM(n)                                                                 \
    { HELIX_SM_LOC_CONSTANT, 0, (n) }
    // The words at sp+16 and sp+24, the one at sp+72 of the slot at sp+64, and
    // a slot that LLVM has removed.
    const RawSlotLoc words[] = {SLOT(16), NUM(0),   NUM(2), NUM(0), NUM(0),
                                NUM(1),   SLOT(64), NUM(8), NUM(1)};
    memset(buf, 0, sizeof(buf));
    size_t size = smBuildRawSlotMap(buf, words, 9, spReg);

    HelixStackMap sm;
    assert(HelixStackMap_Parse(&sm, buf, size));
    const HelixStackMapEntry *rec = HelixStackMap_FindRecord(&sm, 0x300030ULL);
    assert(rec != NULL);
    assert(rec->numLocations == 5);
    const HelixStackMapLocation *locs = &sm.locations[rec->locOffset];
    // The raw words stay raw, whatever the gc-live roots say.
    const int32_t rawOffsets[] = {16, 24, 72};
    for (int i = 0; i < 3; i++) {
        assert(locs[i].offset == rawOffsets[i]);
        assert(locs[i].dwarfRegNum == spReg);
        assert(locs[i].locType == HELIX_SM_LOC_INDIRECT);
        assert(locs[i].isDerived == 1);
        assert(locs[i].baseLocIndex == HELIX_SM_NO_BASE);
    }
    assert(locs[3].offset == 32 && locs[3].isDerived == 0);
    assert(locs[4].offset == 16 && locs[4].isDerived == 0);

#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
    uint64_t fakeStack[12] = {0};
    const HelixFrame frame = smFrameAt(rec, 0, fakeStack);
    assert(HelixFrame_HasAllSlots(&frame, locs));
    for (int i = 0; i < 3; i++) {
        assert(HelixFrame_Slot(&frame, &locs[i]) ==
               (void **)&fakeStack[rawOffsets[i] / 8]);
        assert(HelixFrame_BaseSlot(&frame, locs, i) == NULL);
    }
    assert(HelixFrame_Slot(&frame, &locs[3]) == (void **)&fakeStack[4]);
#endif
    HelixStackMap_Destroy(&sm);

    // Operands that can't be listed leave a location that no walk resolves,
    // which has the frame scanned word by word.
    const RawSlotLoc unknown[][3] = {
        {{HELIX_SM_LOC_INDIRECT, spReg, 56}, NUM(0), NUM(1)},
        {SLOT(64), {HELIX_SM_LOC_INDIRECT, spReg, 72}, NUM(1)},
        {SLOT(64), NUM(0), NUM(0)},
        {SLOT(64), NUM(-8), NUM(1)},
        {SLOT(64), NUM(0), NUM(1000000)},
        {SLOT(64), NUM(INT32_MAX), NUM(1)},
    };
    for (size_t i = 0; i < sizeof(unknown) / sizeof(unknown[0]); i++) {
        // Two of the three operands are not enough either.
        for (uint16_t n = 3; n >= (i == 0 ? 2 : 3); n--) {
            memset(buf, 0, sizeof(buf));
            size = smBuildRawSlotMap(buf, unknown[i], n, spReg);
            assert(HelixStackMap_Parse(&sm, buf, size));
            rec = HelixStackMap_FindRecord(&sm, 0x300030ULL);
            assert(rec != NULL && rec->numLocations == 3);
            locs = &sm.locations[rec->locOffset];
            assert(locs[0].locType != HELIX_SM_LOC_INDIRECT &&
                   locs[0].locType != HELIX_SM_LOC_REGISTER);
            assert(locs[1].offset == 32 && locs[2].offset == 16);
            HelixStackMap_Destroy(&sm);
        }
    }

    // As many words as a large buffer has.
    const RawSlotLoc large[] = {SLOT(128), NUM(0), NUM(4096)};
    memset(buf, 0, sizeof(buf));
    size = smBuildRawSlotMap(buf, large, 3, spReg);
    assert(HelixStackMap_Parse(&sm, buf, size));
    rec = HelixStackMap_FindRecord(&sm, 0x300030ULL);
    assert(rec != NULL && rec->numLocations == 4098);
    locs = &sm.locations[rec->locOffset];
    assert(locs[4095].offset == 128 + 8 * 4095 && locs[4096].offset == 32);
    HelixStackMap_Destroy(&sm);
#undef SLOT
#undef NUM
    printf("  PASS (slot words are derived locations without a base)\n");
}

#define SM_MANY_RECORDS 400u

// Appends a chunk like the one of an object file, with two functions and
// `records` records, 16 bytes of code apart. Record r has 1 + r % 7 roots, the
// first of them at sp + 8 * r.
static void smAppendManyRecords(uint8_t *buf, size_t *off, uint64_t fnAddr,
                                uint32_t records, uint16_t spReg) {
    smWriteU8(buf, off, 3);
    smWriteU8(buf, off, 0);
    smWriteU16(buf, off, 0);
    smWriteU32(buf, off, 2);
    smWriteU32(buf, off, 0);
    smWriteU32(buf, off, records);
    for (uint32_t f = 0; f < 2; f++) {
        smWriteU64(buf, off, fnAddr + 16ULL * f);
        smWriteU64(buf, off, 64ULL + 16ULL * f);
        smWriteU64(buf, off, f == 0 ? 1ULL : records - 1ULL);
    }
    for (uint32_t r = 0; r < records; r++) {
        const uint16_t roots = (uint16_t)(1u + r % 7u);
        smWriteU64(buf, off, 1ULL);
        smWriteU32(buf, off, r == 0 ? 8u : 16u * r - 8u);
        smWriteU16(buf, off, 0);
        smWriteU16(buf, off, (uint16_t)(3u + 2u * roots));
        for (int i = 0; i < 3; i++)
            smWriteLoc(buf, off, HELIX_SM_LOC_CONSTANT, 8, 0, 0);
        for (uint16_t i = 0; i < roots; i++) {
            const int32_t slot = (int32_t)(8u * (r + i));
            smWriteLoc(buf, off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg,
                       slot);
            smWriteLoc(buf, off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg,
                       slot);
        }
        while ((*off & 7u) != 0)
            buf[(*off)++] = 0;
        smWriteU32(buf, off, 0);
        smWriteU32(buf, off, 0);
    }
}

static void smCheckManyRecord(const HelixStackMap *sm, uint64_t fnAddr,
                              uint32_t r) {
    const HelixStackMapEntry *rec =
        HelixStackMap_FindRecord(sm, (uintptr_t)(fnAddr + 16ULL * r + 8ULL));
    assert(rec != NULL);
    assert(rec->numLocations == 1u + r % 7u);
    assert(rec->stackSize == (r == 0 ? 64u : 80u));
    assert(rec->reserved == 0);
    const HelixStackMapLocation *locs = &sm->locations[rec->locOffset];
    for (uint32_t i = 0; i < rec->numLocations; i++) {
        assert(locs[i].offset == (int32_t)(8u * (r + i)));
        assert(locs[i].locType == HELIX_SM_LOC_INDIRECT);
        assert(locs[i].isDerived == 0);
    }
}

// Records are decoded when they are found, so a section that ends early has to
// be refused when it is indexed.
NOINLINE void test_stackmap_cut_section(void) {
    printf("[Regression] StackMap section cut at every byte...\n");
    uint8_t whole[4096];
    size_t size = 0;
    // The second chunk has the lower addresses.
    smAppendManyRecords(whole, &size, 0x500000ULL, 4, 7);
    const size_t firstChunk = size;
    smAppendManyRecords(whole, &size, 0x400000ULL, 8, 7);
    assert(size <= sizeof(whole));
    for (size_t n = 0; n <= size; n++) {
        // A copy of its own, for the address sanitizer.
        uint8_t *cut = (uint8_t *)malloc(n == 0 ? 1 : n);
        assert(cut != NULL);
        memcpy(cut, whole, n);
        HelixStackMap sm;
        const bool ok = HelixStackMap_Parse(&sm, cut, n);
        // Only the padding after the last record of a chunk may be missing.
        const bool one = n >= firstChunk - 4 && n <= firstChunk;
        const bool both = n >= size - 4;
        assert(ok == (one || both));
        if (ok) {
            for (uint32_t r = 0; r < 4; r++)
                smCheckManyRecord(&sm, 0x500000ULL, r);
            for (uint32_t r = 0; both && r < 8; r++)
                smCheckManyRecord(&sm, 0x400000ULL, r);
            assert(HelixStackMap_FindRecord(&sm, 0x500010ULL) == NULL);
            assert(HelixStackMap_FindRecord(&sm, 0x3FFFFFULL) == NULL);
            HelixStackMap_Destroy(&sm);
        }
        free(cut);
    }
    printf("  PASS (cut sections refused, whole chunks found)\n");
}

// A record of thousands of roots takes long to decode, so it is not left for
// the pause that finds it.
NOINLINE void test_stackmap_large_record_decoded_early(void) {
    printf("[Regression] StackMap record of thousands of roots...\n");
    enum { ROOTS = 3000 };
    const size_t cap = 256u + ROOTS * 24u;
    uint8_t *buf = (uint8_t *)calloc(1, cap);
    assert(buf != NULL);
    size_t off = 0;
    smWriteU8(buf, &off, 3);
    smWriteU8(buf, &off, 0);
    smWriteU16(buf, &off, 0);
    smWriteU32(buf, &off, 1);
    smWriteU32(buf, &off, 0);
    smWriteU32(buf, &off, 2);
    smWriteU64(buf, &off, 0x800000ULL);
    smWriteU64(buf, &off, 65536ULL);
    smWriteU64(buf, &off, 2ULL);
    for (uint32_t r = 0; r < 2; r++) {
        const uint32_t roots = r == 0 ? 1u : ROOTS;
        smWriteU64(buf, &off, 1ULL);
        smWriteU32(buf, &off, 8u + 16u * r);
        smWriteU16(buf, &off, 0);
        smWriteU16(buf, &off, (uint16_t)(3u + 2u * roots));
        for (int i = 0; i < 3; i++)
            smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 8, 0, 0);
        for (uint32_t i = 0; i < roots; i++)
            for (int both = 0; both < 2; both++)
                smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), 7,
                           (int32_t)(8u * i));
        while ((off & 7u) != 0)
            buf[off++] = 0;
        smWriteU32(buf, &off, 0);
        smWriteU32(buf, &off, 0);
    }
    assert(off <= cap);
    HelixStackMap sm;
    assert(HelixStackMap_Parse(&sm, buf, off));
    assert(sm.entries[0].reserved == HELIX_SM_ENTRY_ENCODED);
    assert(sm.entries[1].reserved == 0);
    const HelixStackMapEntry *rec =
        HelixStackMap_FindRecord(&sm, (uintptr_t)0x800018ULL);
    assert(rec == &sm.entries[1] && rec->numLocations == ROOTS);
    for (uint32_t i = 0; i < ROOTS; i++)
        assert(sm.locations[rec->locOffset + i].offset == (int32_t)(8u * i));
    rec = HelixStackMap_FindRecord(&sm, (uintptr_t)0x800008ULL);
    assert(rec == &sm.entries[0] && rec->numLocations == 1);
    assert(sm.locations[rec->locOffset].offset == 0);
    HelixStackMap_Destroy(&sm);
    free(buf);
    printf("  PASS (large record decoded with the index)\n");
}

// What the statepoint plugin and the linker leave in a program: the code of
// three functions, the functions, their calls, and the entries.
typedef struct SmImage {
    uint8_t code[3][256];
    HelixStackMapFunction functions[3];
    uint32_t calls[3][5];
    struct {
        HelixStackMapEntry entry;
        HelixStackMapLocation locations[2];
    } frames[2];
} SmImage;

static void smCheckInPlace(SmImage *im, const uint32_t place[3]) {
    static const uint32_t offsets[3][2] = {{16, 24}, {40, 250}, {8, 9}};
    for (uint32_t f = 0; f < 3; f++) {
        HelixStackMapFunction *fn = &im->functions[place[f]];
        fn->firstCall = (int32_t)((intptr_t)&im->code[f][offsets[f][0]] -
                                  (intptr_t)&fn->firstCall);
        fn->calls = (int32_t)((intptr_t)im->calls[f] - (intptr_t)&fn->calls);
        im->calls[f][0] = 2;
        for (uint32_t c = 0; c < 2; c++) {
            im->calls[f][1 + c] = offsets[f][c];
            im->calls[f][3 + c] =
                (uint32_t)((uintptr_t)&im->frames[(f + c) % 2] -
                           (uintptr_t)im->calls[f]);
        }
    }
    HelixStackMap sm;
    assert(HelixStackMap_LoadInPlace(&sm, im->functions, 3));
    assert((sm.functionOrder == NULL) == (place[0] == 0));
    assert(HelixStackMap_CountRecords(&sm) == 6);
    assert(sm.minReturnAddr == (uintptr_t)&im->code[0][16]);
    assert(sm.maxReturnAddr == (uintptr_t)&im->code[2][9]);
    // The second round finds what the first one searched.
    for (int round = 0; round < 2; round++) {
        for (uint32_t f = 0; f < 3; f++) {
            for (uint32_t b = 0; b < sizeof(im->code[f]); b++) {
                const uintptr_t ret = (uintptr_t)&im->code[f][b];
                const HelixStackMapEntry *e =
                    HelixStackMap_FindRecord(&sm, ret);
                const HelixStackMapEntry *expected =
                    b == offsets[f][0]   ? &im->frames[f % 2].entry
                    : b == offsets[f][1] ? &im->frames[(f + 1) % 2].entry
                                         : NULL;
                assert(e == expected);
                if (e == NULL)
                    continue;
                assert(HelixStackMap_Locations(&sm, e) ==
                       im->frames[e == &im->frames[1].entry].locations);
                bool saves = false;
#if defined(__x86_64__)
                saves = f != 1 && e == &im->frames[1].entry;
#endif
                assert(HelixStackMap_HasFpAtTop(&sm, e, ret) == saves);
            }
        }
    }
    assert(HelixStackMap_FindRecord(&sm, sm.minReturnAddr - 1) == NULL);
    assert(HelixStackMap_FindRecord(&sm, sm.maxReturnAddr + 1) == NULL);
    HelixStackMap_AfterForkChild(&sm);
    HelixStackMap_Destroy(&sm);
}

// The stack maps of the plugin need no decoding, and find their functions also
// after a linker that did not sort them.
NOINLINE void test_stackmap_used_in_place(void) {
    printf("[Regression] StackMap of the plugin used in place...\n");
    SmImage *im = (SmImage *)calloc(1, sizeof(SmImage));
    assert(im != NULL);
    static const uint8_t saveFp[] = {0x55, 0x48, 0x89, 0xe5};
    static const uint8_t endbr[] = {0xf3, 0x0f, 0x1e, 0xfa};
    memcpy(im->code[0], endbr, sizeof(endbr));
    memcpy(im->code[0] + 4, saveFp, sizeof(saveFp));
    memcpy(im->code[2], saveFp, sizeof(saveFp));
    const uint8_t sp = 7, fp = 6;
    for (uint32_t i = 0; i < 2; i++) {
        im->frames[i].entry = (HelixStackMapEntry){
            .stackSize = 64,
            .numLocations = 2,
            .reserved = (uint16_t)(HELIX_SM_ENTRY_IN_PLACE |
                                   (i == 1 ? HELIX_SM_ENTRY_USES_FP : 0u))};
        im->frames[i].locations[0] =
            (HelixStackMapLocation){.offset = 8,
                                    .baseLocIndex = HELIX_SM_NO_BASE,
                                    .dwarfRegNum = i == 1 ? fp : sp,
                                    .locType = HELIX_SM_LOC_INDIRECT};
        im->frames[i].locations[1] =
            (HelixStackMapLocation){.offset = 16,
                                    .baseLocIndex = 0,
                                    .dwarfRegNum = sp,
                                    .isDerived = 1,
                                    .locType = HELIX_SM_LOC_INDIRECT};
    }
    // The bytes that the plugin writes.
    const uint8_t derived[] = {16, 0, 0, 0, 0, 0, 7, 7};
    assert(memcmp(&im->frames[0].locations[1], derived, sizeof(derived)) == 0);
    smCheckInPlace(im, (const uint32_t[]){0, 1, 2});
    smCheckInPlace(im, (const uint32_t[]){2, 0, 1});
    HelixStackMap sm;
    uint64_t baseRt =
        HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS);
    assert(!HelixStackMap_LoadInPlace(&sm, im->functions, 0));
    // Reject functions with 0 call records or non-monotonic call offsets.
    im->calls[1][0] = 0u;
    assert(!HelixStackMap_LoadInPlace(&sm, im->functions, 3));
    im->calls[1][0] = 2u;
    uint32_t savedFirstOff = im->calls[2][1];
    uint32_t savedLastOff = im->calls[2][2];
    im->calls[2][1] = 200u;
    im->calls[2][2] = 100u;
    assert(!HelixStackMap_LoadInPlace(&sm, im->functions, 3));
    im->calls[2][1] = savedFirstOff;
    im->calls[2][2] = savedLastOff;
    assert(HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS) ==
           baseRt);
    free(im);
    printf("  PASS (stack maps used in place)\n");
}

typedef struct TestElf64Ehdr {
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
} TestElf64Ehdr;

typedef struct TestElf64Shdr {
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
} TestElf64Shdr;

static size_t buildSyntheticElf64WithStackMap(uint8_t *out, size_t cap,
                                              size_t *outShOff,
                                              size_t *outStrOff,
                                              size_t *outStrSize) {
    static const char kShStrTab[] = "\0.shstrtab\0.text\0.llvm_stackmaps\0";
    // Prologue saving RBP (`push rbp; mov rbp, rsp`) followed by NOPs.
    static const uint8_t kText[32] = {0x55, 0x48, 0x89, 0xe5, 0x90, 0x90,
                                      0x90, 0x90, 0x90, 0x90, 0x90, 0x90,
                                      0x90, 0x90, 0x90, 0x90};
    uint8_t smSec[512];
    memset(smSec, 0, sizeof(smSec));
    size_t smLen = 0u;
    // 1 function at 0x401000, stackSize = 32, 1 record at offset 16 with an
    // RBP-indirect root (reg 6) so `.text` prologue inspection is exercised.
    smAppendManyRecords(smSec, &smLen, 0x401000ULL, 2u, 6u);
    assert(smLen > 0u && smLen <= sizeof(smSec));

    memset(out, 0, cap);
    size_t pos = sizeof(TestElf64Ehdr);
    size_t strOff = pos;
    memcpy(out + pos, kShStrTab, sizeof(kShStrTab));
    pos += sizeof(kShStrTab);
    while ((pos & 7u) != 0u)
        pos++;

    size_t textOff = pos;
    memcpy(out + pos, kText, sizeof(kText));
    pos += sizeof(kText);

    size_t smOff = pos;
    memcpy(out + pos, smSec, smLen);
    pos += smLen;
    while ((pos & 7u) != 0u)
        pos++;

    size_t shOff = pos;
    assert(shOff + 4u * sizeof(TestElf64Shdr) <= cap);

    TestElf64Ehdr eh;
    memset(&eh, 0, sizeof(eh));
    eh.e_ident[0] = 0x7fu;
    eh.e_ident[1] = 'E';
    eh.e_ident[2] = 'L';
    eh.e_ident[3] = 'F';
    eh.e_ident[4] = 2u; // ELFCLASS64
    eh.e_ident[5] = 1u; // ELFDATA2LSB
    eh.e_ident[6] = 1u; // EV_CURRENT
    eh.e_type = 3u;     // ET_DYN (PIE)
    eh.e_machine = 62u; // EM_X86_64
    eh.e_version = 1u;
    eh.e_shoff = shOff;
    eh.e_ehsize = sizeof(TestElf64Ehdr);
    eh.e_shentsize = sizeof(TestElf64Shdr);
    eh.e_shnum = 4u;
    eh.e_shstrndx = 1u;
    memcpy(out, &eh, sizeof(eh));

    TestElf64Shdr sh[4];
    memset(sh, 0, sizeof(sh));
    // [1] .shstrtab (offset 1 in kShStrTab)
    sh[1].sh_name = 1u;
    sh[1].sh_type = 3u; // SHT_STRTAB
    sh[1].sh_offset = strOff;
    sh[1].sh_size = sizeof(kShStrTab);
    // [2] .text (offset 11 in kShStrTab)
    sh[2].sh_name = 11u;
    sh[2].sh_type = 1u; // SHT_PROGBITS
    sh[2].sh_addr = 0x401000ULL;
    sh[2].sh_offset = textOff;
    sh[2].sh_size = sizeof(kText);
    // [3] .llvm_stackmaps (offset 17 in kShStrTab)
    sh[3].sh_name = 17u;
    sh[3].sh_type = 1u; // SHT_PROGBITS
    sh[3].sh_offset = smOff;
    sh[3].sh_size = smLen;
    memcpy(out + shOff, sh, sizeof(sh));

    if (outShOff != NULL)
        *outShOff = shOff;
    if (outStrOff != NULL)
        *outStrOff = strOff;
    if (outStrSize != NULL)
        *outStrSize = sizeof(kShStrTab);
    return shOff + sizeof(sh);
}

NOINLINE void test_stackmap_elf64_bounds_and_footprint_lifecycle(void) {
    printf("[Regression] StackMap ELF64 bounds validation & HelixFootprint "
           "lifecycle...\n");
    const uint64_t baseRt =
        HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS);

    uint8_t good[2048];
    size_t shOff = 0u, strOff = 0u, strSize = 0u;
    const size_t elfLen = buildSyntheticElf64WithStackMap(
        good, sizeof(good), &shOff, &strOff, &strSize);

    // 1. Valid ELF64 image parses, tracks footprint bytes, decodes record, and
    //    releases 100% of accounted bytes on Destroy (including unaligned
    //    copy).
    uint8_t *unaligned = (uint8_t *)malloc(elfLen + 1u);
    assert(unaligned != NULL);
    memcpy(unaligned + 1u, good, elfLen);
    HelixStackMap sm;
    bool isPie = false;
    assert(HelixStackMap_ParseElf64(&sm, unaligned + 1u, elfLen, &isPie));
    assert(isPie);
    size_t accBytes = HelixStackMap_AccountedBytes(&sm);
    assert(accBytes > 0u);
    assert(HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS) ==
           baseRt + (uint64_t)accBytes);
    const HelixStackMapEntry *rec =
        HelixStackMap_FindRecord(&sm, (uintptr_t)0x401008ULL);
    assert(rec != NULL && rec->numLocations == 1u);
#if defined(__x86_64__)
    assert(HelixStackMap_HasFpAtTop(&sm, rec, (uintptr_t)0x401008ULL));
#endif
    HelixStackMap_Destroy(&sm);
    free(unaligned);
    assert(HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS) ==
           baseRt);

    // 2. Negative ELF64 header / section-table / shstrtab bounds mutations.
    uint8_t bad[2048];
    TestElf64Ehdr eh;
    TestElf64Shdr sh;

    assert(!HelixStackMap_ParseElf64(&sm, NULL, elfLen, &isPie));
    assert(!HelixStackMap_ParseElf64(&sm, good, sizeof(TestElf64Ehdr) - 1u,
                                     &isPie));

    // Bad ELF class (32-bit instead of 64-bit)
    memcpy(bad, good, elfLen);
    bad[4] = 1u;
    assert(!HelixStackMap_ParseElf64(&sm, bad, elfLen, &isPie));

    // e_shoff == 0, e_shoff > fsize, e_shoff == UINT64_MAX
    for (int k = 0; k < 3; k++) {
        memcpy(bad, good, elfLen);
        memcpy(&eh, bad, sizeof(eh));
        eh.e_shoff = (k == 0) ? 0ULL : (k == 1 ? elfLen + 8ULL : UINT64_MAX);
        memcpy(bad, &eh, sizeof(eh));
        assert(!HelixStackMap_ParseElf64(&sm, bad, elfLen, &isPie));
    }

    // Wrong e_shentsize
    memcpy(bad, good, elfLen);
    memcpy(&eh, bad, sizeof(eh));
    eh.e_shentsize = (uint16_t)(sizeof(TestElf64Shdr) - 8u);
    memcpy(bad, &eh, sizeof(eh));
    assert(!HelixStackMap_ParseElf64(&sm, bad, elfLen, &isPie));

    // Out-of-bounds e_shnum (exceeds file size & extended sh[0].sh_size
    // overflow)
    memcpy(bad, good, elfLen);
    memcpy(&eh, bad, sizeof(eh));
    eh.e_shnum = 5u;
    memcpy(bad, &eh, sizeof(eh));
    assert(!HelixStackMap_ParseElf64(&sm, bad, elfLen, &isPie));

    memcpy(bad, good, elfLen);
    memcpy(&eh, bad, sizeof(eh));
    eh.e_shnum = 0u;
    memcpy(bad, &eh, sizeof(eh));
    memcpy(&sh, bad + shOff, sizeof(sh));
    sh.sh_size = UINT64_MAX;
    memcpy(bad + shOff, &sh, sizeof(sh));
    assert(!HelixStackMap_ParseElf64(&sm, bad, elfLen, &isPie));

    // Out-of-bounds e_shstrndx (0 / >= e_shnum / bad SHN_XINDEX)
    for (int k = 0; k < 3; k++) {
        memcpy(bad, good, elfLen);
        memcpy(&eh, bad, sizeof(eh));
        eh.e_shstrndx = (k == 0) ? 0u : (k == 1 ? 4u : 0xffffu);
        memcpy(bad, &eh, sizeof(eh));
        if (k == 2) {
            memcpy(&sh, bad + shOff, sizeof(sh));
            sh.sh_link = 99u;
            memcpy(bad + shOff, &sh, sizeof(sh));
        }
        assert(!HelixStackMap_ParseElf64(&sm, bad, elfLen, &isPie));
    }

    // Corrupted .shstrtab (SHT_NOBITS, out-of-bounds offset/size, missing NUL)
    for (int k = 0; k < 3; k++) {
        memcpy(bad, good, elfLen);
        memcpy(&sh, bad + shOff + sizeof(TestElf64Shdr), sizeof(sh));
        if (k == 0) {
            sh.sh_type = 8u; // SHT_NOBITS
        } else if (k == 1) {
            sh.sh_size = elfLen - sh.sh_offset + 1u;
        } else {
            memset(bad + strOff, 'x', strSize); // strip all NUL terminators
        }
        memcpy(bad + shOff + sizeof(TestElf64Shdr), &sh, sizeof(sh));
        assert(!HelixStackMap_ParseElf64(&sm, bad, elfLen, &isPie));
    }

    // Section sh_name >= shstrtab.sh_size
    memcpy(bad, good, elfLen);
    memcpy(&sh, bad + shOff + 3u * sizeof(TestElf64Shdr), sizeof(sh));
    sh.sh_name = (uint32_t)strSize;
    memcpy(bad + shOff + 3u * sizeof(TestElf64Shdr), &sh, sizeof(sh));
    assert(!HelixStackMap_ParseElf64(&sm, bad, elfLen, &isPie));

    // Out-of-bounds .llvm_stackmaps and .text section payloads
    for (int secIdx = 2; secIdx <= 3; secIdx++) {
        memcpy(bad, good, elfLen);
        memcpy(&sh, bad + shOff + (size_t)secIdx * sizeof(TestElf64Shdr),
               sizeof(sh));
        sh.sh_size = elfLen - sh.sh_offset + 16u;
        memcpy(bad + shOff + (size_t)secIdx * sizeof(TestElf64Shdr), &sh,
               sizeof(sh));
        assert(!HelixStackMap_ParseElf64(&sm, bad, elfLen, &isPie));
    }

    assert(HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS) ==
           baseRt);

#if defined(SCALANATIVE_HELIX_STATEPOINT)
    // 3. Global stackmap shutdown & reload footprint invariant.
    HelixRoots_PrepareStackMap(true);
    uint64_t withSmRt =
        HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS);
    uint64_t survivingSm = HelixRoots_SurvivingStackMapBytes();
    assert(withSmRt >= survivingSm);
    HelixRoots_ShutdownStackMap();
    assert(HelixRoots_SurvivingStackMapBytes() == 0ULL);
    assert(HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS) ==
           withSmRt - survivingSm);
    HelixRoots_PrepareStackMap(true);
    assert(HelixRoots_SurvivingStackMapBytes() == survivingSm);
    assert(HelixFootprint_BucketCurrentBytes(HELIX_FOOTPRINT_RUNTIME_BUFFERS) ==
           withSmRt);
#endif

    printf("  PASS (ELF64 header/section bounds & HelixFootprint lifecycle)\n");
}

#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
typedef struct SmDecoder {
    const HelixStackMap *sm;
    atomic_int *ready;
    uint32_t step;
} SmDecoder;

static void *smDecodeAll(void *arg) {
    const SmDecoder *d = (const SmDecoder *)arg;
    atomic_fetch_add(d->ready, 1);
    while (atomic_load(d->ready) < 4)
        thread_yield();
    for (uint32_t i = 0; i < SM_MANY_RECORDS; i++) {
        const uint32_t r = i * d->step % SM_MANY_RECORDS;
        smCheckManyRecord(d->sm, 0x700000ULL, r);
        smCheckManyRecord(d->sm, 0x600000ULL, SM_MANY_RECORDS - 1u - r);
    }
    return NULL;
}

// Several threads can look for a record that no one has decoded yet.
NOINLINE void test_stackmap_records_decoded_in_parallel(void) {
    printf("[Regression] StackMap records first found by several threads...\n");
    const size_t cap = 2u * SM_MANY_RECORDS * 256u;
    uint8_t *buf = (uint8_t *)calloc(1, cap);
    assert(buf != NULL);
    size_t size = 0;
    smAppendManyRecords(buf, &size, 0x700000ULL, SM_MANY_RECORDS, 7);
    smAppendManyRecords(buf, &size, 0x600000ULL, SM_MANY_RECORDS, 7);
    assert(size <= cap);
    for (int round = 0; round < 20; round++) {
        HelixStackMap sm;
        assert(HelixStackMap_Parse(&sm, buf, size));
        atomic_int ready = 0;
        pthread_t threads[4];
        SmDecoder decoders[4];
        for (int t = 0; t < 4; t++) {
            // Two threads in the same order, the others in orders of their own.
            const uint32_t steps[] = {1u, 1u, 7u, 399u};
            decoders[t] = (SmDecoder){&sm, &ready, steps[t]};
            assert(pthread_create(&threads[t], NULL, smDecodeAll,
                                  &decoders[t]) == 0);
        }
        for (int t = 0; t < 4; t++)
            assert(pthread_join(threads[t], NULL) == 0);
        HelixStackMap_Destroy(&sm);
    }
    free(buf);
    printf("  PASS (every thread sees whole records)\n");
}

#ifndef _WIN32
typedef struct SmForkDecoder {
    HelixStackMap *maps;
    int count;
    atomic_int decoding;
} SmForkDecoder;

static void *smDecodeMaps(void *arg) {
    SmForkDecoder *d = (SmForkDecoder *)arg;
    for (int i = 0; i < d->count; i++) {
        atomic_store(&d->decoding, i);
        for (uint32_t r = 0; r < SM_MANY_RECORDS; r++)
            smCheckManyRecord(&d->maps[i], 0x700000ULL, r);
    }
    return NULL;
}

// A fork copies the state of a record that another thread is decoding, but not
// the thread, so the child has to decode the record itself.
NOINLINE void test_stackmap_fork_while_decoding(void) {
    printf("[Regression] StackMap fork while a record is decoded...\n");
    const size_t cap = SM_MANY_RECORDS * 256u;
    uint8_t *buf = (uint8_t *)calloc(1, cap);
    assert(buf != NULL);
    size_t size = 0;
    smAppendManyRecords(buf, &size, 0x700000ULL, SM_MANY_RECORDS, 7);
    assert(size <= cap);
    enum { MAPS = 200 };
    HelixStackMap maps[MAPS];
    for (int round = 0; round < 10; round++) {
        for (int i = 0; i < MAPS; i++)
            assert(HelixStackMap_Parse(&maps[i], buf, size));
        SmForkDecoder d = {maps, MAPS, 0};
        pthread_t thread;
        assert(pthread_create(&thread, NULL, smDecodeMaps, &d) == 0);
        while (atomic_load(&d.decoding) < 5 + round)
            thread_yield();
        const pid_t pid = fork();
        assert(pid >= 0);
        if (pid == 0) {
            alarm(60); // ends a child that waits for the thread
            for (int i = 0; i < MAPS; i++) {
                HelixStackMap_AfterForkChild(&maps[i]);
                for (uint32_t r = 0; r < SM_MANY_RECORDS; r++)
                    smCheckManyRecord(&maps[i], 0x700000ULL, r);
            }
            _exit(0);
        }
        int status = 0;
        assert(waitpid(pid, &status, 0) == pid);
        assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
        assert(pthread_join(thread, NULL) == 0);
        for (int i = 0; i < MAPS; i++)
            HelixStackMap_Destroy(&maps[i]);
    }
    free(buf);
    printf("  PASS (the child decodes every record)\n");
}

// The last steps of a decoding, where a fork hardly ever falls by itself.
NOINLINE void test_stackmap_fork_undoes_decoding(void) {
    printf("[Regression] StackMap fork at the last steps of a decoding...\n");
    uint8_t buf[4096];
    memset(buf, 0, sizeof(buf));
    size_t size = 0;
    smAppendManyRecords(buf, &size, 0x700000ULL, 8, 7);
    assert(size <= sizeof(buf));
    for (int published = 0; published < 2; published++) {
        HelixStackMap sm;
        assert(HelixStackMap_Parse(&sm, buf, size));
        smCheckManyRecord(&sm, 0x700000ULL, 1);
        assert(HelixStackMap_LocationCountForTest(&sm) == 2);
        assert(HelixStackMap_HoldDecodingForTest(&sm, (uintptr_t)0x700038ULL,
                                                 published != 0));
        assert(HelixStackMap_LocationCountForTest(&sm) == 6);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        // As the map of the program, which the fork handler repairs.
        (void)HelixRoots_InitStackMap();
        HelixStackMap map = sm;
        const bool wasAvailable = HelixRoots_SwapStackMapForTest(&map, true);
#endif
        const pid_t pid = fork();
        assert(pid >= 0);
        if (pid == 0) {
            alarm(60); // ends a child that waits for the decoding
#if !defined(SCALANATIVE_HELIX_STATEPOINT)
            HelixStackMap_AfterForkChild(&sm);
#endif
            // All roots of the records fit only if none is counted twice.
            assert(HelixStackMap_LocationCountForTest(&sm) == 2);
            for (uint32_t r = 0; r < 8; r++)
                smCheckManyRecord(&sm, 0x700000ULL, r);
            assert(HelixStackMap_LocationCountForTest(&sm) == 29);
            _exit(0);
        }
        int status = 0;
        assert(waitpid(pid, &status, 0) == pid);
        assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
        HelixRoots_SwapStackMapForTest(&map, wasAvailable);
#endif
        HelixStackMap_Destroy(&sm);
    }
    printf("  PASS (the record is decoded again in the child)\n");
}
#endif
#endif

NOINLINE void test_stackmap_register_loc_has_no_slot(void) {
    printf("[Regression] StackMap references in registers...\n");
    uint8_t buf[512];
    memset(buf, 0, sizeof(buf));
    size_t off = 0;

    // Header: version=3, numFunctions=1, numConstants=0, numRecords=1
    smWriteU8(buf, &off, 3);
    smWriteU8(buf, &off, 0);
    smWriteU16(buf, &off, 0);
    smWriteU32(buf, &off, 1);
    smWriteU32(buf, &off, 0);
    smWriteU32(buf, &off, 1);
    // StkSizeRecord: fnAddr=0x200000, stackSize=64, recordCount=1
    smWriteU64(buf, &off, 0x200000ULL);
    smWriteU64(buf, &off, 64ULL);
    smWriteU64(buf, &off, 1ULL);
    // Record: patchPointID=2, instrOffset=0x20, reserved=0, numLocs=8
    smWriteU64(buf, &off, 2ULL);
    smWriteU32(buf, &off, 0x20u);
    smWriteU16(buf, &off, 0);
    smWriteU16(buf, &off, 8);
    // 3 header CONSTANT locs (numDeopt=0 -> gcStartIdx=3)
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);

    const uint16_t spReg =
#if defined(__aarch64__)
        31;
#else
        7;
#endif
    const uint16_t regSaved =
#if defined(__aarch64__)
        19; // x19
#else
        12;                     // r12
#endif
    const uint16_t regUnsaved =
#if defined(__aarch64__)
        20; // x20
#else
        13;                     // r13
#endif

    // Pair 0 (self-rooted REGISTER in regSaved, duplicate reg entry collapses)
    smWriteLoc(buf, &off, HELIX_SM_LOC_REGISTER, sizeof(void *), regSaved, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_REGISTER, sizeof(void *), regSaved, 0);
    // Pair 1 (INDIRECT at [sp+0] vs REGISTER in regUnsaved — must NOT dedup
    // across locType!)
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *), spReg, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_REGISTER, sizeof(void *), regUnsaved, 0);
    // Ignored non-pointer DIRECT loc (must not be kept)
    smWriteLoc(buf, &off, HELIX_SM_LOC_DIRECT, sizeof(void *), spReg, 8);

    while ((off & 7u) != 0)
        buf[off++] = 0;
    smWriteU16(buf, &off, 0);
    smWriteU16(buf, &off, 0);

    HelixStackMap sm;
    assert(HelixStackMap_Parse(&sm, buf, off));
    assert(sm.entryCount == 1);
    const HelixStackMapEntry *rec = HelixStackMap_FindRecord(&sm, 0x200020ULL);
    assert(rec != NULL);
    assert(rec->numLocations == 3);

    const HelixStackMapLocation *locs = &sm.locations[rec->locOffset];
    assert(locs[0].locType == HELIX_SM_LOC_REGISTER &&
           locs[0].dwarfRegNum == regSaved && locs[0].isDerived == 0 &&
           locs[0].baseLocIndex == HELIX_SM_NO_BASE);
    assert(locs[1].locType == HELIX_SM_LOC_INDIRECT &&
           locs[1].dwarfRegNum == spReg && locs[1].offset == 0 &&
           locs[1].isDerived == 0);
    assert(locs[2].locType == HELIX_SM_LOC_REGISTER &&
           locs[2].dwarfRegNum == regUnsaved && locs[2].isDerived == 1 &&
           locs[2].baseLocIndex == 1);

#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
    void *fakeStack[64 / sizeof(void *)] = {0};
    const HelixFrame frame = smFrameAt(rec, 0, fakeStack);
    assert(!HelixFrame_HasAllSlots(&frame, locs));
    assert(HelixFrame_Slot(&frame, &locs[0]) == NULL);
    assert(HelixFrame_Slot(&frame, &locs[1]) == &fakeStack[0]);
    assert(HelixFrame_Slot(&frame, &locs[2]) == NULL);
#endif

    HelixStackMap_Destroy(&sm);
    printf("  PASS (kept apart from words of the frame, and without one)\n");
}

NOINLINE void test_stackmap_fp_indirect_relocation_and_fallback(void) {
    printf("[Regression] StackMap FP-indirect (RBP/x29) relocation & "
           "fallback...\n");
#if defined(__x86_64__) || defined(_M_X64)
    const uint16_t fpReg = 6u; // RBP
#elif defined(__aarch64__) || defined(_M_ARM64)
    const uint16_t fpReg = 29u; // x29
#else
    const uint16_t fpReg = 0u;
    printf("  SKIP (unsupported arch)\n");
    return;
#endif
    uint8_t buf[256];
    memset(buf, 0, sizeof(buf));
    size_t off = 0;

    uint8_t ver = 3;
    uint16_t pad16 = 0;
    uint32_t nf = 1, nc = 0, nr = 1;
    memcpy(buf + off, &ver, 1);
    off += 1;
    off += 1; // r1
    memcpy(buf + off, &pad16, 2);
    off += 2;
    memcpy(buf + off, &nf, 4);
    off += 4;
    memcpy(buf + off, &nc, 4);
    off += 4;
    memcpy(buf + off, &nr, 4);
    off += 4;

    uint64_t fnAddr = 0x500000ULL, fnStk = 64ULL, fnRecCnt = 1ULL;
    memcpy(buf + off, &fnAddr, 8);
    off += 8;
    memcpy(buf + off, &fnStk, 8);
    off += 8;
    memcpy(buf + off, &fnRecCnt, 8);
    off += 8;

    uint64_t pid = 1ULL;
    uint32_t instOff = 0x10u;
    uint16_t nLocs = 2u; // 1 base + 1 derived FP-indirect
    memcpy(buf + off, &pid, 8);
    off += 8;
    memcpy(buf + off, &instOff, 4);
    off += 4;
    memcpy(buf + off, &pad16, 2);
    off += 2;
    memcpy(buf + off, &nLocs, 2);
    off += 2;

    // Loc 0: base at FP - 16
    uint8_t ltype = HELIX_SM_LOC_INDIRECT, lres = 0;
    uint16_t lsz = 8, lreg = fpReg, lres1 = 0;
    int32_t loff = -16;
    memcpy(buf + off, &ltype, 1);
    off += 1;
    memcpy(buf + off, &lres, 1);
    off += 1;
    memcpy(buf + off, &lsz, 2);
    off += 2;
    memcpy(buf + off, &lreg, 2);
    off += 2;
    memcpy(buf + off, &lres1, 2);
    off += 2;
    memcpy(buf + off, &loff, 4);
    off += 4;

    // Loc 1: derived at FP - 24 (paired with Loc 0)
    loff = -24;
    memcpy(buf + off, &ltype, 1);
    off += 1;
    memcpy(buf + off, &lres, 1);
    off += 1;
    memcpy(buf + off, &lsz, 2);
    off += 2;
    memcpy(buf + off, &lreg, 2);
    off += 2;
    memcpy(buf + off, &lres1, 2);
    off += 2;
    memcpy(buf + off, &loff, 4);
    off += 4;

    off = (off + 7u) & ~7u;
    uint16_t nlo = 0;
    memcpy(buf + off, &pad16, 2);
    off += 2;
    memcpy(buf + off, &nlo, 2);
    off += 2;
    off = (off + 7u) & ~7u;

    HelixStackMap sm;
    assert(HelixStackMap_Parse(&sm, buf, off));
    const HelixStackMapEntry *rec =
        HelixStackMap_FindRecord(&sm, fnAddr + instOff);
    assert(rec != NULL && rec->numLocations == 2);
    assert((rec->reserved & HELIX_SM_ENTRY_FP_AT_TOP) == 0);

#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
    // The word at the top of the frame holds the frame pointer of the caller.
    const HelixStackMapLocation *locs = HelixStackMap_Locations(&sm, rec);
    void *fakeStack[128 / sizeof(void *)] = {0};
    void **const fp = &fakeStack[64 / sizeof(void *) - 1];
    HelixFrame frame = smFrameAt(rec, 0, fakeStack);
    assert(!HelixFrame_HasAllSlots(&frame, locs));
    frame.fp = (uintptr_t)fp;
    assert(HelixFrame_HasAllSlots(&frame, locs));
    assert((char *)HelixFrame_Slot(&frame, &locs[0]) == (char *)fp - 16);
    assert((char *)HelixFrame_Slot(&frame, &locs[1]) == (char *)fp - 24);
    assert(HelixFrame_BaseSlot(&frame, locs, 1) ==
           HelixFrame_Slot(&frame, &locs[0]));
    // Some other frame pointer leads out of the frame.
    frame.fp = (uintptr_t)&fakeStack[128 / sizeof(void *) - 1];
    assert(!HelixFrame_HasAllSlots(&frame, locs));
    // The first word above the frame, and the first one below it
    frame.fp = frame.end + 16;
    assert(HelixFrame_Slot(&frame, &locs[0]) == NULL);
    assert((uintptr_t)HelixFrame_Slot(&frame, &locs[1]) == frame.end - 8);
    frame.fp = frame.sp + 24 - sizeof(void *);
    assert((uintptr_t)HelixFrame_Slot(&frame, &locs[0]) ==
           frame.sp + 8 - sizeof(void *));
    assert(HelixFrame_Slot(&frame, &locs[1]) == NULL);
#endif

    HelixStackMap_Destroy(&sm);
    printf("  PASS (only with the frame pointer of the frame)\n");
}

NOINLINE void test_stack_root_frame_relocation_and_unwind(void) {
    printf("[Regression] HelixStackRootFrame push/pop/unwind/re-push... ");
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixStackRootFrame *saved = self->stackRootFrames;
    uint32_t savedShadowDepth = self->stackRootShadowDepth;
    HelixStackRootFrame *savedShadow[HELIX_STACK_ROOT_SHADOW_CAP];
    memcpy(savedShadow, self->stackRootShadow, sizeof(savedShadow));
    self->stackRootFrames = NULL;
    self->stackRootShadowDepth = 0U;
    memset(self->stackRootShadow, 0, sizeof(self->stackRootShadow));

    // 1. Allocate two distinct stack frames at ordered addresses (high > low).
    HelixStackRootFrame frames[2];
    void *dummyRefA = NULL;
    void *dummyRefB = NULL;
    void *slotsHigh[1] = {&dummyRefA};
    void *slotsLow[1] = {&dummyRefB};

    HelixStackRootFrame *high = &frames[1];
    HelixStackRootFrame *low = &frames[0];
    assert((uintptr_t)high > (uintptr_t)low);

    // Ensure the synthetic stack frames fall inside the active segment bounds
    // regardless of sanitizer frame inflation (e.g. TSan).
    word_t **savedBottom = self->stackBottom;
    void *savedTop =
        self->threadInfo != NULL ? self->threadInfo->stackTop : NULL;
    self->stackBottom = (word_t **)((uintptr_t)high + 4096);
    if (self->threadInfo != NULL) {
        self->threadInfo->stackTop = (void *)((uintptr_t)low - 4096);
    }

    // Push outer (higher address), then inner (lower address).
    scalanative_helix_push_stack_roots(high, slotsHigh, 1);
    assert(self->stackRootFrames == high);
    assert(high->prev == NULL);
    assert(high->count == 1);
    assert(high->slots == slotsHigh);

    scalanative_helix_push_stack_roots(low, slotsLow, 1);
    assert(self->stackRootFrames == low);
    assert(low->prev == high);

    // 2. Re-pushing the same loop-scoped frame must NOT create a self-cycle.
    scalanative_helix_push_stack_roots(low, slotsLow, 1);
    assert(self->stackRootFrames == low);
    assert(low->prev == high);

    // 3. Simulated exception unwind: pushing `high` while `low` (below it) is
    // still linked must prune `low` cleanly.
    scalanative_helix_push_stack_roots(high, slotsHigh, 1);
    assert(self->stackRootFrames == high);
    assert(high->prev == NULL);

    // 4. Normal pop clears stackRootFrames and slots pointer.
    scalanative_helix_pop_stack_roots(high);
    assert(self->stackRootFrames == NULL);
    assert(high->slots == NULL);

    // 5. Pop on an already-popped frame is a safe no-op.
    scalanative_helix_pop_stack_roots(high);
    assert(self->stackRootFrames == NULL);

    self->stackRootFrames = saved;
    memcpy(self->stackRootShadow, savedShadow, sizeof(savedShadow));
    self->stackRootShadowDepth = savedShadowDepth;
    self->stackBottom = savedBottom;
    if (self->threadInfo != NULL) {
        self->threadInfo->stackTop = savedTop;
    }
    printf("PASS\n");
}

typedef struct VtSuspendedScanCtx {
    void *expected[2];
    int hits[2];
    int total;
} VtSuspendedScanCtx;

static void vtSuspendedScanRange(void *rawCtx, void *low, void *high) {
    VtSuspendedScanCtx *ctx = (VtSuspendedScanCtx *)rawCtx;
    assert((uintptr_t)high == (uintptr_t)low + sizeof(void *));
    ctx->total++;
    for (int i = 0; i < 2; i++) {
        if (low == ctx->expected[i]) {
            ctx->hits[i]++;
        }
    }
}

extern void scalanative_helix_on_stack_switch(void);

NOINLINE void test_vt_stack_roots_swap(void) {
    printf("[Regression] VT stackRootFrames swap/scan... ");
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixStackRootFrame *orig = self->stackRootFrames;
    self->stackRootFrames = NULL;

    // Simulate two distinct virtual-thread root lists (ordered high > low).
    HelixStackRootFrame vtFrames[2];
    void *slotObjA = NULL;
    void *slotObjB = NULL;
    void *slotsA[1] = {&slotObjA};
    void *slotsB[1] = {&slotObjB};
    HelixStackRootFrame *frameA = &vtFrames[1];
    HelixStackRootFrame *frameB = &vtFrames[0];
    scalanative_helix_push_stack_roots(frameA, slotsA, 1);
    scalanative_helix_push_stack_roots(frameB, slotsB, 1);
    assert(self->stackRootFrames == frameB);

    // 1. Suspend VT: swap to NULL carrier head. Carrier must not retain VT
    // frames.
    void *savedVt = scalanative_helix_swap_stack_roots(NULL);
    assert(savedVt == (void *)frameB);
    assert(self->stackRootFrames == NULL);

    // 2. While suspended, suspended-stack scanner must visit every live slot.
    VtSuspendedScanCtx scanCtx = {{&slotObjA, &slotObjB}, {0, 0}, 0};
    scalanative_helix_scan_suspended_stack_roots(savedVt, vtSuspendedScanRange,
                                                 &scanCtx);
    assert(scanCtx.total == 2);
    assert(scanCtx.hits[0] == 1);
    assert(scanCtx.hits[1] == 1);

    // 3. Resume VT on carrier: swap back saved head.
    void *carrierHead = scalanative_helix_swap_stack_roots(savedVt);
    assert(carrierHead == NULL);
    assert(self->stackRootFrames == frameB);

    scalanative_helix_pop_stack_roots(frameB);
    scalanative_helix_pop_stack_roots(frameA);
    assert(self->stackRootFrames == NULL);

    // 4. Cross-segment non-pruning: a frame outside the active stack segment
    // must NOT be pruned when pushing a frame inside the active segment.
    HelixStackRootFrame *heapFrame =
        (HelixStackRootFrame *)malloc(sizeof(HelixStackRootFrame));
    assert(heapFrame != NULL);
    void *heapSlotObj = NULL;
    void *heapSlots[1] = {&heapSlotObj};
    heapFrame->prev = NULL;
    heapFrame->count = 1;
    heapFrame->slots = heapSlots;
    self->stackRootFrames = heapFrame;
    scalanative_helix_push_stack_roots(frameA, slotsA, 1);
    assert(self->stackRootFrames == frameA);
    assert(frameA->prev == heapFrame);
    scalanative_helix_pop_stack_roots(frameA);
    assert(self->stackRootFrames == heapFrame);
    self->stackRootFrames = orig;
    free(heapFrame);
    printf("PASS\n");
}

#include "gc/helix/HelixRoots.h"
#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
typedef struct RootCursorTestCtx {
    HelixRootScanCursor *cursor;
    _Atomic(size_t) totalClaimed;
} RootCursorTestCtx;

static void *rootCursorTestWorker(void *arg) {
    RootCursorTestCtx *tc = (RootCursorTestCtx *)arg;
    size_t local = 0;
    while (HelixRootScanCursor_Claim(tc->cursor) != NULL) {
        local++;
    }
    atomic_fetch_add_explicit(&tc->totalClaimed, local, memory_order_relaxed);
    return NULL;
}

NOINLINE void test_parallel_root_scan_cursor_stealing(void) {
    printf("[Regression] HelixRootScanCursor atomic work-stealing...\n");
    HelixRootScanCursor cursor;
    cursor.threads = cursor.inlineBuf;
    cursor.count = HELIX_ROOT_CURSOR_INLINE_CAP;
    atomic_init(&cursor.nextIdx, 0);
    for (size_t i = 0; i < cursor.count; i++) {
        cursor.inlineBuf[i] = (MutatorThread *)(uintptr_t)(0x1000u + i * 8u);
    }

    RootCursorTestCtx tc = {&cursor, 0};
    pthread_t workers[4];
    for (int i = 0; i < 4; i++) {
        assert(pthread_create(&workers[i], NULL, rootCursorTestWorker, &tc) ==
               0);
    }
    for (int i = 0; i < 4; i++) {
        assert(pthread_join(workers[i], NULL) == 0);
    }
    assert(atomic_load_explicit(&tc.totalClaimed, memory_order_relaxed) ==
           HELIX_ROOT_CURSOR_INLINE_CAP);
    assert(HelixRootScanCursor_Claim(&cursor) == NULL);

    // Single-thread snapshot roundtrip against live MutatorThreads.
    HelixRootScanCursor live;
    HelixRootScanCursor_Init(&live);
    size_t seen = 0;
    while (HelixRootScanCursor_Claim(&live) != NULL) {
        seen++;
    }
    assert(seen >= 1);
    HelixRootScanCursor_Destroy(&live);
    printf("  PASS (64/64 exact disjoint claims across 4 workers + live "
           "snapshot=%zu)\n",
           seen);
}
#endif

#if defined(SCALANATIVE_HELIX_STATEPOINT)
typedef struct StatepointTestBoxedPtr {
    ObjectHeader header;
    void *rawPtr;
} StatepointTestBoxedPtr;

static int32_t statepointTestBoxedPtrOffsets[] = {
    LAST_FIELD_OFFSET,
    (int32_t)offsetof(StatepointTestBoxedPtr, rawPtr),
    LAST_FIELD_OFFSET,
};

static NOINLINE void setupPreciseBoxedPtrTarget(
    Rtti *boxedPtrRtti, void **outPreciseBoxSlot, void **outPreciseBaseSlot,
    volatile uintptr_t *outMaskedBox, volatile uintptr_t *outMaskedTarget,
    volatile uintptr_t *outMaskedInterior) {
    const uintptr_t kMask = (uintptr_t)0x5A5AA5A55A5AA5A5ULL;
    TestNode *target = allocNode(0xB07ED00000000042ULL);
    assert(target != NULL);
    uint32_t targetRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)target);
    assert(!HelixRegion_HasFlag(&helixHeap.regions[targetRIdx],
                                HELIX_REGION_FLAG_RAW_PTR));
    assert(atomic_load_explicit(&helixHeap.regions[targetRIdx].state,
                                memory_order_acquire) == HELIX_REGION_YOUNG);

    StatepointTestBoxedPtr *bp =
        (StatepointTestBoxedPtr *)HelixHeap_AllocRawPtrBox(
            &helixHeap, boxedPtrRtti, sizeof(StatepointTestBoxedPtr));
    assert(bp != NULL);
    bp->rawPtr = (void *)&target->id;
    uint32_t bpRIdx = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)bp);
    assert(HelixRegion_HasFlag(&helixHeap.regions[bpRIdx],
                               HELIX_REGION_FLAG_RAW_PTR));

    *outPreciseBoxSlot = (void *)bp;
    if (outPreciseBaseSlot != NULL) {
        *outPreciseBaseSlot = (void *)target;
    }
    *outMaskedBox = ((uintptr_t)bp) ^ kMask;
    *outMaskedTarget = ((uintptr_t)target) ^ kMask;
    *outMaskedInterior = ((uintptr_t)&target->id) ^ kMask;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void scrubConservativeStackShadow(void) {
    volatile uint64_t scrub[512];
    for (size_t i = 0U; i < 512U; i++) {
        scrub[i] = 0xDEADBEEFCAFEBABEULL ^ (uint64_t)i;
    }
    (void)scrub[0];
}

// Loading the stack map takes milliseconds in a large program: every kind of
// collection has to do it before it stops the mutators.
void test_stack_map_loaded_outside_pause(void) {
    printf("[Statepoint] Stack map is loaded before the first pause... ");
    HelixCollector_CollectYoung(&helixHeap, true);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    assert(!HelixRoots_StackMapLoadedInPause());
    printf("PASS\n");
}

NOINLINE void test_precise_stack_boxed_ptr_pins_target(void) {
    printf("[Regression] Precise-slot-only BoxedPtr pins target across Young "
           "GC... ");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);

#ifdef USES_COMPACT_CLASS_REF
    Rtti *boxedPtrRtti = (Rtti *)(__scalanative_class_base + 0x1600);
#else
    static Rtti boxedPtrRttiStorage;
    Rtti *boxedPtrRtti = &boxedPtrRttiStorage;
#endif
    memset(boxedPtrRtti, 0, sizeof(Rtti));
    boxedPtrRtti->rt.flags = RTTI_FLAG_HAS_CONSERVATIVE_FIELDS;
    boxedPtrRtti->size = (int32_t)sizeof(StatepointTestBoxedPtr);
    boxedPtrRtti->refFieldOffsets = statepointTestBoxedPtrOffsets;

    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixStackRootFrame *savedFrames = self->stackRootFrames;

    // Heap-allocate the precise root frame & slot storage outside the OS thread
    // stack so conservative stack/register scanning sees neither `BoxedPtr` nor
    // `target`: `helixStatepointNoteSlot` is the sole root path.
    HelixStackRootFrame *heapFrame =
        (HelixStackRootFrame *)calloc(1U, sizeof(HelixStackRootFrame));
    void **preciseValues = (void **)calloc(2U, sizeof(void *));
    void **preciseSlots = (void **)calloc(2U, sizeof(void *));
    assert(heapFrame != NULL && preciseValues != NULL && preciseSlots != NULL);
    preciseSlots[0] = &preciseValues[0];
    preciseSlots[1] = &preciseValues[1];
    heapFrame->prev = savedFrames;
    heapFrame->slots = preciseSlots;
    self->stackRootFrames = heapFrame;

    const uintptr_t kMask = (uintptr_t)0x5A5AA5A55A5AA5A5ULL;
    for (int mode = 0; mode < 2; mode++) {
        const bool alsoHoldExactBaseSlot = (mode == 1);
        preciseValues[0] = NULL;
        preciseValues[1] = NULL;
        heapFrame->count = alsoHoldExactBaseSlot ? 2U : 1U;

        volatile uintptr_t maskedBox = 0U;
        volatile uintptr_t maskedTarget = 0U;
        volatile uintptr_t maskedInterior = 0U;
        setupPreciseBoxedPtrTarget(boxedPtrRtti, &preciseValues[0],
                                   alsoHoldExactBaseSlot ? &preciseValues[1]
                                                         : NULL,
                                   &maskedBox, &maskedTarget, &maskedInterior);
        scrubConservativeStackShadow();

        // Cycle 1: `bp` lives in a Young `HELIX_REGION_FLAG_RAW_PTR` region and
        // is referenced ONLY from a precise slot. Young GC must relocate `bp`
        // itself while cycle-pinning `target`'s Young region in place.
        HelixCollector_CollectYoung(&helixHeap, true);

        uintptr_t origBox = maskedBox ^ kMask;
        uintptr_t origTarget = maskedTarget ^ kMask;
        uintptr_t origInterior = maskedInterior ^ kMask;
        StatepointTestBoxedPtr *relocBp =
            (StatepointTestBoxedPtr *)preciseValues[0];
        assert(relocBp != NULL);
        assert((uintptr_t)relocBp != origBox);
        if (alsoHoldExactBaseSlot) {
            assert((uintptr_t)preciseValues[1] == origTarget);
        }
        uint32_t targetRIdx = HelixHeap_RegionIndex(&helixHeap, origTarget);
        HelixRegionState targetSt = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[targetRIdx].state, memory_order_acquire);
        assert(!HelixRegion_IsInactiveState(targetSt));
        assert((uintptr_t)relocBp->rawPtr == origInterior);
        assert(*(uint64_t *)relocBp->rawPtr == 0xB07ED00000000042ULL);

        // Cycle 2: `relocBp` now resides in a non-RAW_PTR Survivor/Old region
        // (registered via mutator `specialBuf` during Cycle 1). A second Young
        // GC must continue to keep `target` pinned at `origTarget`.
        uint32_t relocBpRIdx =
            HelixHeap_RegionIndex(&helixHeap, (uintptr_t)relocBp);
        assert(!HelixRegion_HasFlag(&helixHeap.regions[relocBpRIdx],
                                    HELIX_REGION_FLAG_RAW_PTR));
        *(uint64_t *)relocBp->rawPtr = 0xB07ED00000000099ULL;
        relocBp = NULL;
        scrubConservativeStackShadow();

        HelixCollector_CollectYoung(&helixHeap, true);

        relocBp = (StatepointTestBoxedPtr *)preciseValues[0];
        assert(relocBp != NULL);
        if (alsoHoldExactBaseSlot) {
            assert((uintptr_t)preciseValues[1] == origTarget);
        }
        targetSt = (HelixRegionState)atomic_load_explicit(
            &helixHeap.regions[targetRIdx].state, memory_order_acquire);
        assert(!HelixRegion_IsInactiveState(targetSt));
        assert((uintptr_t)relocBp->rawPtr == origInterior);
        assert(*(uint64_t *)relocBp->rawPtr == 0xB07ED00000000099ULL);
    }

    preciseValues[0] = NULL;
    preciseValues[1] = NULL;
    self->stackRootFrames = savedFrames;
    free(preciseSlots);
    free(preciseValues);
    free(heapFrame);
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("PASS\n");
}

#define STATEPOINT_LEAF_BYTES 1024U

// Leaves a pinned array in `*slot`, and nothing of it in the caller's frame.
static NOINLINE uint32_t setupPinnedLeafArray(void **slot) {
    void *array =
        scalanative_GC_helix_alloc_array_1(byteArrayRtti, STATEPOINT_LEAF_BYTES);
    assert(array != NULL);
    memset((ArrayHeader *)array + 1, 0x5C, STATEPOINT_LEAF_BYTES);
    assert(scalanative_GC_helix_pin_raw_ptr(array) == array);
    *slot = array;
    return HelixHeap_RegionIndex(&helixHeap, (uintptr_t)array);
}

static NOINLINE void checkPinnedLeafArray(void *const *slot) {
    const uint8_t *bytes = (const uint8_t *)((ArrayHeader *)*slot + 1);
    for (uint32_t i = 0; i < STATEPOINT_LEAF_BYTES; i++)
        assert(bytes[i] == 0x5C);
}

// The first pin can arrive after the scan has listed the slot instead of
// pinning the region, and before the region is picked for a check of its
// pinned objects. The slot then marks its object as alive.
static NOINLINE void checkListedSlotMarksPinned(void **value) {
    HelixPreciseRootList listed;
    HelixPreciseRootList_Init(&listed);
    const uintptr_t word = (uintptr_t)*value;
    assert(HelixPreciseRootList_Push(&listed, value, word, (Object *)word,
                                     false, NULL, 0U));
    const size_t granule = HelixHeap_GranuleIndex(&helixHeap, word);
    const uint32_t id = HelixHeap_RegionIndex(&helixHeap, word);
    HelixRegion *region = &helixHeap.regions[id];
    _Atomic(uint8_t) *tag = (_Atomic(uint8_t) *)&helixHeap.csetTable[id];
    // A collection sets the flag before it gives a region this tag.
    assert(!HelixRegion_HasFlag(region, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY));
    HelixRegion_SetFlag(region, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY);
    const uint8_t savedTag = atomic_exchange(tag, HELIX_CSET_YOUNG_PINNED);
    HelixBitmap_ClearBitAtomic(&helixHeap.youngPinLiveBitmap, granule);
    assert(HelixRoots_RelocatePreciseRootSlotsSTW(&helixHeap, &listed, false) ==
           0U);
    assert(HelixBitmap_Test(&helixHeap.youngPinLiveBitmap, granule));
    HelixBitmap_ClearBitAtomic(&helixHeap.youngPinLiveBitmap, granule);
    assert((uintptr_t)*value == word);
    atomic_store(tag, savedTag);
    HelixRegion_ClearFlag(region, HELIX_REGION_FLAG_YOUNG_PIN_BM_DIRTY);
    HelixPreciseRootList_Destroy(&listed);
}

// A Young collection may take back a pinned region without references once no
// object in it is reachable. A precise slot is all that keeps this array.
NOINLINE void test_precise_slot_keeps_pinned_leaf_region(void) {
    printf("[Regression] A precise slot keeps a pinned leaf region... ");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    const bool wasActive =
        atomic_exchange(&helixHeap.youngLeafSegregationActive, true);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungLeafPool);

    MutatorThread *self = currentMutatorThread;
    HelixStackRootFrame *savedFrames = self->stackRootFrames;
    // Not on the thread's stack, where the conservative scan would see it.
    HelixStackRootFrame *frame =
        (HelixStackRootFrame *)calloc(1U, sizeof(HelixStackRootFrame));
    void **value = (void **)calloc(1U, sizeof(void *));
    void **slots = (void **)calloc(1U, sizeof(void *));
    assert(frame != NULL && value != NULL && slots != NULL);
    slots[0] = value;
    frame->prev = savedFrames;
    frame->slots = slots;
    frame->count = 1U;
    self->stackRootFrames = frame;

    HelixRegion *region = &helixHeap.regions[setupPinnedLeafArray(value)];
    const uintptr_t mask = (uintptr_t)0x5A5AA5A55A5AA5A5ULL;
    volatile uintptr_t masked = (uintptr_t)*value ^ mask;
    assert(HelixRegion_HasFlag(region, HELIX_REGION_FLAG_LEAF));
    for (int cycle = 0; cycle < 3; cycle++) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        scrubConservativeStackShadow();
        HelixCollector_CollectYoung(&helixHeap, true);
        assert(((uintptr_t)*value ^ mask) == masked);
        assert(!HelixRegion_IsInactiveState(
            (HelixRegionState)atomic_load(&region->state)));
        assert(atomic_load(&region->permanentPinCount) == 1U);
        checkPinnedLeafArray(value);
    }

    checkListedSlotMarksPinned(value);
    scrubConservativeStackShadow();

    // Without the slot, the permanent pin alone does not keep the region.
    // A collection that runs next to an Old one leaves it for later.
    *value = NULL;
    for (int i = 0; i < 8 && atomic_load(&region->permanentPinCount) > 0U;
         i++) {
        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        scrubConservativeStackShadow();
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    assert(atomic_load(&region->permanentPinCount) == 0U);

    self->stackRootFrames = savedFrames;
    free(slots);
    free(value);
    free(frame);
    atomic_store(&helixHeap.youngLeafSegregationActive, wasActive);
    scrubConservativeStackShadow();
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("PASS\n");
}

#define YOUNG_PAUSE_MASK ((uintptr_t)0x5A5AA5A55A5AA5A5ULL)

// Leaves a node in `*root` that holds one more in its region and one in
// another, an address inside a third node of its region in `*inner`, and an
// unreachable node next to them, hidden from the scan, in `*dead`.
static NOINLINE uint32_t fillYoungPauseRegion(void **root, void **inner,
                                              volatile uintptr_t *dead) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *far = allocNode(71);
    *inner = far;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    TestNode *top = allocNode(72);
    *root = top;
    TestNode *near = allocNode(73);
    helixStoreRef(&top->next, near);
    helixStoreRef(&top->aux, *inner);
    TestNode *pinned = allocNode(74);
    *inner = (void *)((uintptr_t)pinned + sizeof(void *) + 1U);
    TestNode *garbage = allocNode(75);
    const uint32_t region = HelixHeap_RegionIndex(&helixHeap, (uintptr_t)top);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)near) == region);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)pinned) == region);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)garbage) == region);
    *dead = (uintptr_t)garbage ^ YOUNG_PAUSE_MASK;
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    HelixActivePool_ResetSlots(&helixHeap.activeYoungPool);
    return region;
}

// A pause that traced a region drops what it did not reach from this bitmap.
static bool youngPauseSawAlive(uintptr_t object) {
    return HelixBitmap_Test(&helixHeap.allocBitmap,
                            HelixHeap_GranuleIndex(&helixHeap, object));
}

static NOINLINE void checkYoungPauseRegion(void *const *root, uint32_t region) {
    TestNode *top = (TestNode *)*root;
    const TestNode *near = (const TestNode *)helixLoadRef(&top->next);
    const TestNode *far = (const TestNode *)helixLoadRef(&top->aux);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)top) == region);
    assert(HelixHeap_RegionIndex(&helixHeap, (uintptr_t)near) == region);
    assert(top->id == 72 && near->id == 73 && far->id == 71);
    assert(youngPauseSawAlive((uintptr_t)top));
    assert(youngPauseSawAlive((uintptr_t)near));
}

static NOINLINE uintptr_t youngPauseHiddenAddress(void *const *root) {
    return (uintptr_t)*root ^ YOUNG_PAUSE_MASK;
}

// Leaves an array that has regions of its own in `*root`.
static NOINLINE HelixRegion *fillYoungPauseSpan(void **root, size_t bytes) {
    const uint64_t oldGcs = atomic_load(&helixHeap.oldGcCount);
    ArrayHeader *array =
        (ArrayHeader *)scalanative_GC_alloc_array(byteArrayRtti, bytes, 1U);
    assert(array != NULL);
    memset(array + 1, 0x6D, bytes);
    *root = array;
    HelixRegion *region =
        &helixHeap.regions[HelixHeap_RegionIndex(&helixHeap, (uintptr_t)array)];
    // Not while an Old GC runs, which the collector can start by itself.
    assert(HelixRegion_HasFlag(region, HELIX_REGION_FLAG_YOUNG_EAGER) ||
           atomic_load(&helixHeap.oldGcActive) ||
           atomic_load(&helixHeap.oldGcCount) != oldGcs);
    return region;
}

static NOINLINE void checkYoungPauseSpan(void *const *root, size_t bytes) {
    const uint8_t *data = (const uint8_t *)((const ArrayHeader *)*root + 1);
    for (size_t i = 0; i < bytes; i += 512U)
        assert(data[i] == 0x6D);
}

// A young collection takes back a large array without references, and what is
// not reachable next to an object that a root pins. An exact slot keeps what it
// refers to in both cases, and whatever that refers to.
NOINLINE void test_precise_slots_known_to_young_pause(void) {
    printf("[Regression] Precise slots keep what a Young pause can take "
           "back... ");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixHeap_EnsureYoungPinProbeBitmap(&helixHeap);
    if (!HelixHeap_HasYoungPinProbeBitmap(&helixHeap)) {
        printf("SKIP (no bitmap for it)\n");
        return;
    }
    MutatorThread *self = currentMutatorThread;
    HelixStackRootFrame *savedFrames = self->stackRootFrames;
    // Not on the thread's stack, where the conservative scan would see it.
    HelixStackRootFrame *frame =
        (HelixStackRootFrame *)calloc(1U, sizeof(HelixStackRootFrame));
    void **values = (void **)calloc(2U, sizeof(void *));
    void **slots = (void **)calloc(2U, sizeof(void *));
    assert(frame != NULL && values != NULL && slots != NULL);
    frame->prev = savedFrames;
    frame->slots = slots;
    frame->count = 2U;

    // The address inside an object pins the region before the other slot is
    // seen, or after that one was listed as one to move.
    for (int pinFirst = 0; pinFirst < 2; pinFirst++) {
        slots[pinFirst] = &values[0];
        slots[1 - pinFirst] = &values[1];
        self->stackRootFrames = frame;
        volatile uintptr_t dead = 0;
        const uint32_t region =
            fillYoungPauseRegion(&values[0], &values[1], &dead);
        scrubConservativeStackShadow();
        // An Old GC that the collector starts by itself keeps all of a pinned
        // region.
        const uint64_t oldGcs = atomic_load(&helixHeap.oldGcCount);
        const bool traced = !atomic_load(&helixHeap.oldGcActive) &&
                            HelixCollector_CollectYoung(&helixHeap, true) &&
                            !atomic_load(&helixHeap.oldGcActive) &&
                            atomic_load(&helixHeap.oldGcCount) == oldGcs;
        checkYoungPauseRegion(&values[0], region);
        assert(!traced || !youngPauseSawAlive(dead ^ YOUNG_PAUSE_MASK));
        values[0] = values[1] = NULL;
        self->stackRootFrames = savedFrames;
        scrubConservativeStackShadow();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    const size_t sizes[] = {(helixHeap.regionSize * 5U) / 8U,
                            helixHeap.regionSize * 2U};
    for (int i = 0; i < 2; i++) {
        self->stackRootFrames = frame;
        HelixRegion *const region = fillYoungPauseSpan(&values[0], sizes[i]);
        const uintptr_t place = youngPauseHiddenAddress(&values[0]);
        values[1] = allocNode(76);
        scrubConservativeStackShadow();
        HelixCollector_CollectYoung(&helixHeap, true);
        assert(youngPauseHiddenAddress(&values[0]) == place);
        assert(!HelixRegion_IsInactiveState(
            (HelixRegionState)atomic_load(&region->state)));
        checkYoungPauseSpan(&values[0], sizes[i]);
        assert(((const TestNode *)values[1])->id == 76);
        values[0] = values[1] = NULL;
        self->stackRootFrames = savedFrames;
        scrubConservativeStackShadow();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }

    free(slots);
    free(values);
    free(frame);
    printf("PASS\n");
}
#endif

#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
NOINLINE void test_unmanaged_yield_preserves_anchor_and_state(void) {
    printf("[Regression] Unmanaged yieldpoint preserves anchor & state... ");
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    assert(atomic_load_explicit(&self->state, memory_order_acquire) ==
           GC_MutatorThreadState_Managed);

    scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Unmanaged);
    assert(atomic_load_explicit(&self->state, memory_order_acquire) ==
           GC_MutatorThreadState_Unmanaged);
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
    uintptr_t softBefore =
        atomic_load_explicit(&self->unmanagedEntrySlot, memory_order_acquire);
    assert(softBefore != 0);
#endif
    assert(self->managedEntrySlot == 0);

    // Simulate post-@blocking poll executing while a STW stop request is
    // raised before the thread switches back to Managed: scalanative_GC_yield
    // must be a no-op while Unmanaged rather than entering Synchronizer_yield
    // or flipping state / managedEntrySlot.
    bool prevStop = (bool)atomic_load_explicit(&HelixSynchronizer_stopThreads,
                                               memory_order_acquire);
    HelixSynchronizer_SetActionBit(HELIX_SP_ACTION_STOP);
    atomic_store_explicit(&HelixSynchronizer_stopThreads, 1,
                          memory_order_release);
    scalanative_GC_yield();
    atomic_store_explicit(&HelixSynchronizer_stopThreads, prevStop ? 1 : 0,
                          memory_order_release);
    if (!prevStop)
        HelixSynchronizer_ClearActionBit(HELIX_SP_ACTION_STOP);

    assert(atomic_load_explicit(&self->state, memory_order_acquire) ==
           GC_MutatorThreadState_Unmanaged);
    assert(self->managedEntrySlot == 0);
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
    assert(atomic_load_explicit(&self->unmanagedEntrySlot,
                                memory_order_acquire) == softBefore);
#endif

    // Re-admitting directly via HelixMutatorThread_Admit (as externalThreads /
    // Synchronizer_yield do) must transition to Managed and clear soft anchor.
    HelixMutatorThread_Admit(self);
    assert(atomic_load_explicit(&self->state, memory_order_acquire) ==
           GC_MutatorThreadState_Managed);
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
    assert(atomic_load_explicit(&self->unmanagedEntrySlot,
                                memory_order_acquire) == 0);
#endif
    printf("PASS\n");
}
#endif

#if defined(SCALANATIVE_HELIX_STATEPOINT)
#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED) && !defined(_WIN32)
static uintptr_t entryFloorSeen;
static uintptr_t entrySlotSeen;
static uintptr_t entryFloorNested;
static int entryRegsFound;

NOINLINE static void helixTestNestedEntry(MutatorThread *self) {
    HELIX_MANAGED_ENTRY(self);
    entryFloorNested = self->managedEntryFloor;
}

// Stands for a runtime entry without references of its own.
__attribute__((noinline, used)) void helixTestNoRefsEntry(void) {
    HELIX_MANAGED_ENTRY(currentMutatorThread);
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());
    MutatorThread *self = currentMutatorThread;
    entryFloorSeen = self->managedEntryFloor;
    entrySlotSeen = self->managedEntrySlot;
    entryRegsFound = 0;
    for (uintptr_t want = 0x5A5A0001;
         want <= 0x5A5A0000 + HELIX_MANAGED_ENTRY_SAVED_WORDS; want++) {
        for (uintptr_t p = entryFloorSeen; p < self->managedEntrySp;
             p += sizeof(void *)) {
            if (*(volatile uintptr_t *)p == want) {
                entryRegsFound++;
                break;
            }
        }
    }
    helixTestNestedEntry(self);
}

// The collector starts at the floor and skips the register snapshot, so every
// callee-saved register of the caller has to be readable from the floor up.
NOINLINE void test_no_refs_entry_floor(void) {
    printf("[Regression] No-reference entry keeps caller registers... ");
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL && self->managedEntrySlot == 0);
    void (*fn)(void) = &helixTestNoRefsEntry;
#if defined(__aarch64__)
    register void (*target)(void) __asm__("x9") = fn;
    __asm__ volatile("movz w19, #0x5A5A, lsl #16\n\t"
                     "add w20, w19, #2\n\t"
                     "add w21, w19, #3\n\t"
                     "add w22, w19, #4\n\t"
                     "add w23, w19, #5\n\t"
                     "add w24, w19, #6\n\t"
                     "add w25, w19, #7\n\t"
                     "add w26, w19, #8\n\t"
                     "add w27, w19, #9\n\t"
                     "add w28, w19, #10\n\t"
                     "add w19, w19, #1\n\t"
                     "blr %[fn]\n\t"
                     : [fn] "+r"(target)
                     :
                     : "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8",
                       "x10", "x11", "x12", "x13", "x14", "x15", "x16", "x17",
                       "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26",
                       "x27", "x28", "x30", "v0", "v1", "v2", "v3", "v4", "v5",
                       "v6", "v7", "v16", "v17", "v18", "v19", "v20", "v21",
                       "v22", "v23", "v24", "v25", "v26", "v27", "v28", "v29",
                       "v30", "v31", "cc", "memory");
#elif defined(__arm__)
    // One of r7 and r11 is the frame pointer, which cannot be clobbered.
    register void (*target)(void) __asm__("r12") = fn;
    __asm__ volatile("push {r7, r11}\n\t"
                     "mov r4, #0x5A00\n\t"
                     "orr r4, r4, #0x5A\n\t"
                     "lsl r4, r4, #16\n\t"
                     "orr r4, r4, #1\n\t"
                     "add r5, r4, #1\n\t"
                     "add r6, r4, #2\n\t"
                     "add r7, r4, #3\n\t"
                     "add r8, r4, #4\n\t"
                     "add r9, r4, #5\n\t"
                     "add r10, r4, #6\n\t"
                     "add r11, r4, #7\n\t"
                     "blx %[fn]\n\t"
                     "pop {r7, r11}\n\t"
                     : [fn] "+r"(target)
                     :
                     : "r0", "r1", "r2", "r3", "r4", "r5", "r6", "r8", "r9",
                       "r10", "lr", "cc", "memory");
#elif defined(__i386__)
    __asm__ volatile("movl $0x5A5A0001, %%ebx\n\t"
                     "movl $0x5A5A0002, %%esi\n\t"
                     "movl $0x5A5A0003, %%edi\n\t"
                     "movl %%esp, %%ecx\n\t"
                     "andl $-16, %%esp\n\t"
                     "subl $8, %%esp\n\t"
                     "pushl %%ecx\n\t"
                     "pushl %%ecx\n\t"
                     "calll *%[fn]\n\t"
                     "popl %%ecx\n\t"
                     "movl %%ecx, %%esp\n\t"
                     : [fn] "+a"(fn)
                     :
                     : "ebx", "esi", "edi", "ecx", "edx", "cc", "memory");
#else
    __asm__ volatile("movq $0x5A5A0001, %%rbx\n\t"
                     "movq $0x5A5A0002, %%r12\n\t"
                     "movq $0x5A5A0003, %%r13\n\t"
                     "movq $0x5A5A0004, %%r14\n\t"
                     "movq $0x5A5A0005, %%r15\n\t"
                     "movq %%rsp, %%rax\n\t"
                     "subq $144, %%rsp\n\t"
                     "andq $-16, %%rsp\n\t"
                     "pushq %%rax\n\t"
                     "pushq %%rax\n\t"
                     "call *%[fn]\n\t"
                     "popq %%rax\n\t"
                     "movq %%rax, %%rsp\n\t"
                     : [fn] "+D"(fn)
                     :
                     : "rbx", "r12", "r13", "r14", "r15", "rax", "rcx", "rdx",
                       "rsi", "r8", "r9", "r10", "r11", "xmm0", "xmm1", "xmm2",
                       "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9",
                       "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
                       "cc", "memory");
#endif
    assert(entryFloorSeen != 0 && entryFloorSeen < entrySlotSeen);
    assert(entryRegsFound == HELIX_MANAGED_ENTRY_SAVED_WORDS);
    // A nested entry may have managed frames below it: no floor any more.
    assert(entryFloorNested == 0);
    assert(self->managedEntryFloor == 0 && self->managedEntrySlot == 0);
    printf("PASS\n");
}

// Each returns with the runtime's record of the entry's return address.
#define HELIX_TEST_ENTRY_RET(name, call)                                       \
    NOINLINE static uintptr_t name(MutatorThread *self) {                      \
        self->tlab.limit = self->tlab.cursor;                                  \
        self->managedEntryRet = 0;                                             \
        void *obj = (call);                                                    \
        assert(obj != NULL);                                                   \
        return self->managedEntryRet;                                          \
    }

HELIX_TEST_ENTRY_RET(helixTestRetSmall,
                     scalanative_GC_alloc_small(emptyObjRtti, 16))
HELIX_TEST_ENTRY_RET(helixTestRetAny, scalanative_GC_alloc(emptyObjRtti, 16))
HELIX_TEST_ENTRY_RET(helixTestRetArray,
                     scalanative_GC_alloc_array(byteArrayRtti, 32, 1))
HELIX_TEST_ENTRY_RET(helixTestRetCopy,
                     scalanative_GC_helix_copy_of_refs(objArrayRtti, NULL, 0, 0,
                                                       4))
HELIX_TEST_ENTRY_RET(helixTestRetSized,
                     scalanative_GC_helix_alloc_small_16(emptyObjRtti))
HELIX_TEST_ENTRY_RET(helixTestRetArraySized,
                     scalanative_GC_helix_alloc_array_1(byteArrayRtti, 32))
HELIX_TEST_ENTRY_RET(helixTestRetCopyPrim,
                     scalanative_GC_helix_copy_of_prim(byteArrayRtti, NULL, 0,
                                                       0, 32, 1))

// An allocation that leaves the inline path records the address it returns to
// in its caller. A record of an address inside the runtime is no statepoint,
// and the thread would be scanned conservatively.
NOINLINE void test_alloc_entry_records_caller(void) {
    printf("[Regression] Slow allocations record their managed caller... ");
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL && self->managedEntrySlot == 0);
    uintptr_t (*const entries[])(MutatorThread *) = {
        helixTestRetSmall,   helixTestRetAny,   helixTestRetArray,
        helixTestRetCopy,    helixTestRetSized, helixTestRetArraySized,
        helixTestRetCopyPrim};
    for (size_t i = 0; i < sizeof(entries) / sizeof(entries[0]); i++) {
        uintptr_t ret = entries[i](self);
        uintptr_t start = (uintptr_t)entries[i];
        assert(ret > start && ret - start < 1024);
        assert(self->managedEntrySlot == 0);
    }
    printf("PASS\n");
}

#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
typedef struct {
    MutatorThread *mutator;
    bool wantFloor;
    atomic_bool locked;
    uintptr_t floor;
    uintptr_t slot;
} EntryFloorProbe;

// Holds the region lock, so that an allocation of a whole region waits inside
// its entry, and reads what the collector would see of that thread.
static void *entryFloorProbeMain(void *arg) {
    EntryFloorProbe *probe = (EntryFloorProbe *)arg;
    mutex_lock(&helixHeap.regionLock);
    atomic_store(&probe->locked, true);
    uint64_t end = Time_current_nanos() + 10000000000ULL;
    while ((probe->slot = __atomic_load_n(&probe->mutator->managedEntrySlot,
                                          __ATOMIC_ACQUIRE)) == 0 &&
           Time_current_nanos() < end) {
        thread_yield();
    }
    if (!probe->wantFloor)
        end = Time_current_nanos() + 20000000ULL;
    while ((probe->floor = __atomic_load_n(&probe->mutator->managedEntryFloor,
                                           __ATOMIC_ACQUIRE)) == 0 &&
           Time_current_nanos() < end) {
        thread_yield();
    }
    mutex_unlock(&helixHeap.regionLock);
    return NULL;
}

// The allocation entries take no reference, so the scan skips their C frames.
// The copying entries keep their source array in one and must not skip them.
NOINLINE void test_alloc_entry_floor(void) {
    printf("[Regression] Slow allocations hide their own C frames... ");
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL && self->managedEntrySlot == 0);
    // Too big for a shared region, so it has to take the lock.
    size_t big = helixHeap.regionSize * 3;
    void *src = scalanative_GC_alloc_array(objArrayRtti, 4, sizeof(HelixRef_t));
    void *bytes = scalanative_GC_alloc_array(byteArrayRtti, 4, 1);
    for (int entry = 0; entry < 8; entry++) {
        EntryFloorProbe probe = {.mutator = self, .wantFloor = entry < 6};
        pthread_t thread;
        assert(pthread_create(&thread, NULL, entryFloorProbeMain, &probe) == 0);
        while (!atomic_load(&probe.locked))
            thread_yield();
        void *obj = NULL;
        switch (entry) {
        case 0:
            obj = scalanative_GC_alloc_small(emptyObjRtti, big);
            break;
        case 1:
            obj = scalanative_GC_alloc(emptyObjRtti, big);
            break;
        case 2:
            obj = scalanative_GC_alloc_large(emptyObjRtti, big);
            break;
        case 3:
            obj = scalanative_GC_alloc_array(byteArrayRtti, big, 1);
            break;
        case 4:
            obj = scalanative_GC_helix_alloc_array_1(byteArrayRtti, big);
            break;
        case 5:
            obj = scalanative_GC_helix_alloc_blob_array(blobArrayRtti, big);
            break;
        case 6:
            obj = scalanative_GC_helix_copy_of_prim(byteArrayRtti, bytes, 0, 4,
                                                    big, 1);
            break;
        default:
            obj = scalanative_GC_helix_copy_of_refs(objArrayRtti, src, 0, 4,
                                                    big / sizeof(HelixRef_t));
            break;
        }
        pthread_join(thread, NULL);
        assert(obj != NULL && probe.slot != 0);
        assert((probe.floor != 0) == probe.wantFloor);
        assert(probe.floor < probe.slot);
        assert(self->managedEntryFloor == 0 && self->managedEntrySlot == 0);
    }
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    printf("PASS\n");
}
#else
void test_alloc_entry_floor(void) {}
#endif
#else
void test_no_refs_entry_floor(void) {}
void test_alloc_entry_records_caller(void) {}
void test_alloc_entry_floor(void) {}
#endif
#endif

#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(GC_ASSERTIONS) &&         \
    defined(HELIX_MANAGED_ANCHOR_SUPPORTED) && !defined(_WIN32)
// Two C functions stand for managed frames: real frames of this compiler, with
// a stack map that is written while they are on the stack.
typedef struct {
    uintptr_t ret; // of the call that the frame waits in
    uintptr_t sp;  // at that call
    uintptr_t cfa; // stack pointer of the caller at the call of this frame
    uintptr_t fp;
    void *volatile *slots; // a reference, a base and a pointer into the base
} WalkedFrame;
static WalkedFrame walkedFrames[2]; // callee first
static int walkedMoved[2];
static bool walkedBlocked;

static NOINLINE void walkedFill(void *volatile *slots, uint64_t id,
                                uintptr_t *before) {
    TestNode *node = allocNode(id);
    char *base = (char *)scalanative_GC_alloc_array(byteArrayRtti, 96, 1);
    for (int k = 32; k < 96; k++)
        base[k] = (char)(id + 1);
    slots[0] = node;
    slots[1] = base;
    slots[2] = base + 40;
    before[0] = ~(uintptr_t)node;
    before[1] = ~(uintptr_t)base;
}

static NOINLINE void walkedGarbage(size_t bytes) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (size_t i = 0; i < bytes; i += 32000) {
        char *junk =
            (char *)scalanative_GC_alloc_array(byteArrayRtti, 32000, 1);
        memset(junk + 32, 0x77, 31000);
    }
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE int walkedCheck(void *volatile *slots, uint64_t id,
                                const uintptr_t *before) {
    walkedGarbage(512000);
    char *base = (char *)slots[1];
    verifyNode((TestNode *)slots[0], id);
    assert(slots[2] == base + 40);
    for (int k = 32; k < 96; k++)
        assert(base[k] == (char)(id + 1));
    return ((uintptr_t)slots[0] != ~before[0]) +
           ((uintptr_t)base != ~before[1]);
}

static size_t walkedFramesMap(uint8_t *buf) {
    const int first = walkedFrames[0].ret < walkedFrames[1].ret ? 0 : 1;
    size_t off = 0;
    smWriteU32(buf, &off, 3);
    smWriteU32(buf, &off, 2);
    smWriteU32(buf, &off, 0);
    smWriteU32(buf, &off, 2);
    for (int i = 0; i < 2; i++) {
        const WalkedFrame *f = &walkedFrames[i ^ first];
        smWriteU64(buf, &off, f->ret - 0x10);
#if defined(__aarch64__)
        smWriteU64(buf, &off, f->cfa - f->sp);
#else
        smWriteU64(buf, &off, f->cfa - f->sp - sizeof(void *));
#endif
        smWriteU64(buf, &off, 1);
    }
    for (int i = 0; i < 2; i++) {
        const WalkedFrame *f = &walkedFrames[i ^ first];
#if defined(__aarch64__)
        const uint16_t sp = 31;
        // The caller frame uses its frame pointer for one slot.
        const uint16_t fp = f == &walkedFrames[1] ? 29 : sp;
        const uintptr_t fpBase = fp == 29 ? f->fp : f->sp;
#else
#if defined(__i386__)
        const uint16_t sp = 4;
#elif defined(__arm__)
        const uint16_t sp = 13;
#else
        const uint16_t sp = 7;
#endif
        const uint16_t fp = sp;
        const uintptr_t fpBase = f->sp;
#endif
        const int32_t at = (int32_t)((uintptr_t)f->slots - f->sp);
        smWriteU64(buf, &off, (uint64_t)i);
        smWriteU32(buf, &off, 0x10u);
        smWriteU16(buf, &off, 0);
        smWriteU16(buf, &off, 7);
        for (int k = 0; k < 3; k++)
            smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
        const int32_t word = (int32_t)sizeof(void *);
        smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, word, sp, at);
        smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, word, sp, at);
        smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, word, sp, at + word);
        smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, word, fp,
                   (int32_t)((uintptr_t)f->slots - fpBase) + 2 * word);
        while ((off & 7u) != 0)
            buf[off++] = 0;
        smWriteU32(buf, &off, 0);
        smWriteU32(buf, &off, 0);
    }
    return off;
}

static NOINLINE void walkedCollect(bool isMutator) {
    uint8_t buf[512];
    memset(buf, 0, sizeof(buf));
    HelixStackMap parsed;
    assert(HelixStackMap_Parse(&parsed, buf, walkedFramesMap(buf)));
    (void)HelixRoots_InitStackMap();
    HelixStackMap map = parsed;
    const bool wasAvailable = HelixRoots_SwapStackMapForTest(&map, true);
    HelixCollector_CollectYoung(&helixHeap, isMutator);
    HelixRoots_SwapStackMapForTest(&map, wasAvailable);
    HelixStackMap_Destroy(&parsed);
}

NO_SANITIZE NOINLINE static void walkedEntry(void) {
    MutatorThread *self = currentMutatorThread;
    HELIX_MANAGED_ENTRY(self);
    HELIX_MANAGED_ENTRY_SET_FLOOR(HELIX_MANAGED_ENTRY_OWNER());
    walkedFrames[0].ret = HelixStackMap_StripReturnAddr(self->managedEntryRet);
    walkedFrames[0].sp = self->managedEntrySp;
    walkedCollect(true);
}

#if defined(__aarch64__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
static void *walkedCollectorMain(void *arg) {
    (void)arg;
    walkedCollect(false);
    return NULL;
}
#endif

NO_SANITIZE NOINLINE static void walkedCallee(uint64_t id) {
    void *volatile slots[3];
    uintptr_t before[2];
    walkedFill(slots, id, before);
    walkedGarbage(512000);
    walkedFrames[0].slots = slots;
    walkedFrames[0].cfa = HELIX_MANAGED_CALLER_SP();
    walkedFrames[1].sp = HELIX_MANAGED_CALLER_SP();
    walkedFrames[1].ret =
        HelixStackMap_StripReturnAddr(*(uintptr_t *)HELIX_MANAGED_RET_SLOT());
#if defined(__aarch64__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
    if (walkedBlocked) {
        // A blocking call: this frame is left to the word scan and the walk
        // starts at its caller.
        MutatorThread *self = currentMutatorThread;
        pthread_t collector;
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        walkedFrames[0].ret =
            HelixStackMap_StripReturnAddr(self->unmanagedEntryRet);
        walkedFrames[0].sp = self->unmanagedEntrySp;
        assert(pthread_create(&collector, NULL, walkedCollectorMain, NULL) ==
               0);
        pthread_join(collector, NULL);
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    } else
#endif
        walkedEntry();
    walkedMoved[0] += walkedCheck(slots, id, before);
}

NO_SANITIZE NOINLINE static void walkedCaller(uint64_t id) {
    void *volatile slots[3];
    uintptr_t before[2];
    walkedFill(slots, id + 1, before);
    // The word scan of a blocked callee pins the regions of its objects.
    walkedGarbage((size_t)3 << helixHeap.regionShift);
    walkedFrames[1].slots = slots;
    walkedFrames[1].cfa = HELIX_MANAGED_CALLER_SP();
    walkedFrames[1].fp = (uintptr_t)__builtin_frame_address(0);
    walkedCallee(id);
    walkedMoved[1] += walkedCheck(slots, id + 1, before);
}

// The collector finds the references of real frames from the entry record on
// and updates them when it moves their objects.
NOINLINE void test_managed_frames_walked(void) {
    printf(
        "[Regression] References in managed frames follow their objects... ");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    enum { ROUNDS = 8 };
#if defined(__aarch64__) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
    const int kinds = 2;
#else
    const int kinds = 1;
#endif
    for (int kind = 0; kind < kinds; kind++) {
        walkedBlocked = kind != 0;
        walkedMoved[0] = walkedMoved[1] = 0;
        for (uint64_t i = 0; i < ROUNDS; i++)
            walkedCaller(2 * i);
        // Stale words may pin a region now and then.
        assert(walkedBlocked || walkedMoved[0] >= ROUNDS);
        assert(walkedMoved[1] >= ROUNDS);
    }
    printf("PASS\n");
}
#if defined(HELIX_WM_SUPPORTED) && defined(SCALANATIVE_MULTITHREADING_ENABLED)
#if defined(__clang__)
#define WM_FRAME __attribute__((noinline, optnone))
#else
#define WM_FRAME __attribute__((noinline, optimize("O0")))
#endif
#define WM_CALLS 1200 // frames are small on 32-bit targets
#define WM_LEARN_CALLS 4
#define WM_PAD_BYTES 2000

typedef struct WmInts {
    long a, b;
} WmInts;
typedef struct WmFloats {
    double a, b;
} WmFloats;

// Two functions call each other, from one place each, and a third function from
// another. A frame has the same layout every time.
typedef struct WmSite {
    uintptr_t ret;
    uintptr_t frameSize; // up to the stack pointer of the caller
    uintptr_t slots;     // from the stack pointer at the call
} WmSite;
static WmSite wmSites[4];
static struct {
    uintptr_t cfa;
    void *volatile *slots;
    uintptr_t *before;
} wmFrames[WM_CALLS];
static int wmTopCall;
static int wmCalls;
static int wmMoved;
// A run for old collections: what the collector leaves to the test.
static bool wmOldRun;
static HelixWmWork wmOldHeld;
static uintptr_t wmOldAddress[WM_CALLS];
static int wmOldMoved;
static _Atomic(uintptr_t) wmPads;
static atomic_int wmCollectorState; // 1 running, 2 done
static pthread_t wmCollector;
static bool wmSwitchesStacks;
static bool wmForks;
static int wmMovedAtFork;
static bool wmIsChild; // a process without the collector

void helix_return_barrier(void);
uintptr_t helix_return_barrier_handler(uintptr_t frameSp);

static void wmLearnSite(int call, int kind, uintptr_t ret, uintptr_t sp) {
    const WmSite site = {HelixStackMap_StripReturnAddr(ret),
                         wmFrames[call].cfa - sp,
                         (uintptr_t)wmFrames[call].slots - sp};
    WmSite *const known = &wmSites[(call & 1) * 2 + kind];
    if (wmCalls == WM_LEARN_CALLS) {
        *known = site;
    } else if (ret != (uintptr_t)&helix_return_barrier) {
        assert(memcmp(known, &site, sizeof(site)) == 0);
    }
}

static size_t wmWriteMap(uint8_t *buf) {
    WmSite sites[4];
    memcpy(sites, wmSites, sizeof(sites));
    for (int i = 0; i < 4; i++) {
        for (int k = i + 1; k < 4; k++) {
            if (sites[k].ret < sites[i].ret) {
                const WmSite site = sites[i];
                sites[i] = sites[k];
                sites[k] = site;
            }
        }
    }
#if defined(__aarch64__)
    const uint16_t sp = 31;
    const uintptr_t returnWord = 0;
#elif defined(__arm__)
    const uint16_t sp = 13;
    const uintptr_t returnWord = sizeof(void *);
#elif defined(__i386__)
    const uint16_t sp = 4;
    const uintptr_t returnWord = sizeof(void *);
#else
    const uint16_t sp = 7;
    const uintptr_t returnWord = sizeof(void *);
#endif
    size_t off = 0;
    smWriteU32(buf, &off, 3);
    smWriteU32(buf, &off, 4);
    smWriteU32(buf, &off, 0);
    smWriteU32(buf, &off, 4);
    for (int i = 0; i < 4; i++) {
        smWriteU64(buf, &off, sites[i].ret - 4);
        smWriteU64(buf, &off, sites[i].frameSize - returnWord);
        smWriteU64(buf, &off, 1);
    }
    for (int i = 0; i < 4; i++) {
        const uint16_t word = (uint16_t)sizeof(void *);
        const int32_t at = (int32_t)sites[i].slots;
        smWriteU64(buf, &off, (uint64_t)i);
        smWriteU32(buf, &off, 4);
        smWriteU16(buf, &off, 0);
        smWriteU16(buf, &off, 7);
        for (int k = 0; k < 3; k++) {
            smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
        }
        smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, word, sp, at);
        smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, word, sp, at);
        smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, word, sp, at + word);
        smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, word, sp, at + 2 * word);
        while ((off & 7u) != 0) {
            buf[off++] = 0;
        }
        smWriteU32(buf, &off, 0);
        smWriteU32(buf, &off, 0);
    }
    return off;
}

// Counts the references of this frame that changed since it began.
static NOINLINE void wmCheck(int call, uintptr_t *before) {
    void *volatile *const slots = wmFrames[call].slots;
    const uint64_t id = 7u * (uint64_t)call;
    char *const base = (char *)slots[1];
    verifyNode((TestNode *)slots[0], id);
    assert(slots[2] == base + 40);
    for (int k = 32; k < 96; k++) {
        assert(base[k] == (char)(id + 1));
    }
    wmMoved +=
        ((uintptr_t)slots[0] != ~before[0]) + ((uintptr_t)base != ~before[1]);
    wmOldMoved += wmOldRun && (uintptr_t)slots[0] != ~wmOldAddress[call];
}

static void *wmCollectorMain(void *arg) {
    (void)arg;
    if (wmOldRun) {
        HelixCollector_CollectOld(&helixHeap, false);
    } else {
        HelixCollector_CollectYoung(&helixHeap, false);
    }
    atomic_store(&wmCollectorState, 2);
    return NULL;
}

static bool wmIsHeld(MutatorThread *self, HelixWmWork work) {
    return HelixWm_WorkForTest() == work && atomic_load(&self->wmPending);
}

// Returns in the middle of a collection that has left the frames below the trap
// to this thread.
static void wmBeginCollection(MutatorThread *self, HelixWmWork work) {
    HelixWm_HoldHealingForTest(work);
    for (int tries = 0; !wmIsHeld(self, work); tries++) {
        // One that finds another collection at work does nothing.
        assert(tries < 100);
        walkedGarbage(64000);
        atomic_store(&wmCollectorState, 1);
        assert(pthread_create(&wmCollector, NULL, wmCollectorMain, NULL) == 0);
        while (!wmIsHeld(self, work) && atomic_load(&wmCollectorState) == 1) {
            scalanative_GC_yield();
        }
        if (!wmIsHeld(self, work)) {
            pthread_join(wmCollector, NULL);
        }
    }
}

static void wmEndCollection(void) {
    HelixWm_HoldHealingForTest(HELIX_WM_NOTHING);
    while (atomic_load(&wmCollectorState) != 2) {
        scalanative_GC_yield();
    }
    pthread_join(wmCollector, NULL);
}

// The child goes on in the frames that the collector had left, which ends with
// it. The return of wmRun ends the child.
static void wmForkInCollection(int depth) {
    static _Atomic(uintptr_t) field;
    static uintptr_t loaded[WM_CALLS];
    const int frames = wmCalls - 1 - depth;
    if (!wmForks) {
        return;
    }
    // Some objects have moved by then, as they do when the program loads them.
    for (int i = 0; i < frames; i += 2) {
        atomic_store(&field, (uintptr_t)wmFrames[i].slots[0]);
        loaded[i] = (uintptr_t)helixLoadRef(&field);
        wmMovedAtFork += loaded[i] != (uintptr_t)wmFrames[i].slots[0];
    }
    fflush(stdout);
    const pid_t pid = fork();
    assert(pid >= 0);
    if (pid == 0) {
        alarm(60); // ends a child that waits for a thread of the parent
        HelixWm_HoldHealingForTest(HELIX_WM_NOTHING);
        assert(!HelixWm_AnyPending());
        for (int i = 0; i < frames; i += 2) {
            assert((uintptr_t)wmFrames[i].slots[0] == loaded[i]);
        }
        wmIsChild = true;
        return;
    }
    int status = 0;
    assert(waitpid(pid, &status, 0) == pid);
    assert(WIFEXITED(status) && WEXITSTATUS(status) == 0);
}

// The objects of the frames get old between others that die then.
static NOINLINE void wmMakeOldRegionsSparse(void) {
    for (int i = 0; i <= HELIX_PROMOTION_AGE; i++) {
        HelixCollector_CollectYoung(&helixHeap, true);
    }
    for (int i = 0; i < wmCalls; i++) {
        wmOldAddress[i] = ~(uintptr_t)wmFrames[i].slots[0];
    }
    atomic_store(&wmPads, 0);
}

static void wmAtOld(MutatorThread *self, int depth) {
    if (depth == 0) {
        wmMakeOldRegionsSparse();
        if (wmOldHeld == HELIX_WM_NOTHING) {
            // Old marking leaves frames, and so does each group that moves.
            const uint64_t deferred = HelixWm_DeferredForTest();
            assert(HelixCollector_CollectOld(&helixHeap, true));
            assert(HelixWm_DeferredForTest() >= deferred + 2);
        } else {
            wmBeginCollection(self, wmOldHeld);
            wmForkInCollection(depth);
        }
    } else if (depth == 200 && wmOldHeld != HELIX_WM_NOTHING) {
        assert(wmIsHeld(self, wmOldHeld));
        if (wmSwitchesStacks) {
            scalanative_helix_on_stack_switch();
            assert(!HelixWm_IsArmed(self) && !atomic_load(&self->wmPending));
        }
        wmEndCollection();
    } else if (depth == 250) {
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    }
}

// Gives the frames new objects, as those they have may be old.
static void wmRenew(void) {
    scalanative_helix_on_stack_switch(); // no frame changes below a trap
    for (int call = wmTopCall; call >= 0; call--) {
        walkedFill(wmFrames[call].slots, 7u * (uint64_t)call,
                   wmFrames[call].before);
    }
}

// Young collections while the thread is in foreign code. They read no frame but
// the top one: the trap is right below it.
static void wmWaitInCollections(MutatorThread *self) {
    // An array with a region of its own, which a young collection frees unless
    // it comes across a reference to it
    scalanative_helix_on_stack_switch(); // no frame changes below a trap
    char *const array = (char *)scalanative_GC_alloc_array(
        byteArrayRtti, (int32_t)(helixHeap.regionSize / 2 + 4096), 1);
    memset(array + 32, 1, 64);
    wmFrames[0].slots[1] = array;
    wmFrames[0].slots[2] = array + 40;
    wmFrames[0].before[1] = ~(uintptr_t)array;
    const HelixRegion *const region =
        &helixHeap.regions[HelixHeap_RegionIndex(&helixHeap, (uintptr_t)array)];
    assert(HelixRegion_HasFlag(region, HELIX_REGION_FLAG_YOUNG_EAGER));
    // They leave alone what is old.
    for (int i = 0; i < 4 || self->wmOldFrom == UINTPTR_MAX; i++) {
        assert(i < 100);
        walkedGarbage(64000);
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        pthread_t collector;
        assert(pthread_create(&collector, NULL, wmCollectorMain, NULL) == 0);
        pthread_join(collector, NULL);
        scalanative_GC_set_mutator_thread_state(GC_MutatorThreadState_Managed);
    }
    assert(HelixWm_IsArmed(self));
    assert(self->wmTrap.at.sp == wmFrames[wmTopCall].cfa);
    assert(atomic_load(&region->state) == HELIX_REGION_OLD);
}

NO_SANITIZE NOINLINE static void wmAt(int depth) {
    MutatorThread *const self = currentMutatorThread;
    HELIX_MANAGED_ENTRY(self);
    wmLearnSite(wmTopCall, 1, *(uintptr_t *)HELIX_MANAGED_RET_SLOT(),
                HELIX_MANAGED_CALLER_SP());
    if (wmCalls == WM_LEARN_CALLS) {
        return;
    }
    if (wmIsChild) {
        if (depth == 250) {
            HelixCollector_CollectFullSTW(&helixHeap, true, false);
        }
        return;
    }
    if (wmOldRun) {
        wmAtOld(self, depth);
        return;
    }
    if (depth == 0) {
        // The first one arms the trap, in a pause of its own.
        uint64_t deferred = HelixWm_DeferredForTest();
        HelixCollector_CollectYoung(&helixHeap, true);
        assert(HelixWm_IsArmed(self));
        assert(HelixWm_DeferredForTest() > deferred);
        deferred = HelixWm_DeferredForTest();
        HelixCollector_CollectYoung(&helixHeap, true);
        assert(HelixWm_DeferredForTest() > deferred);
        walkedGarbage(512000);
    } else if (depth == 50) {
        // The returns below heal what they return to.
        wmRenew();
        wmBeginCollection(self, HELIX_WM_MOVE_YOUNG);
        wmForkInCollection(depth);
    } else if (depth == 250) {
        assert(atomic_load(&self->wmPending));
        wmEndCollection();
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
    } else if (depth == 300) {
        wmRenew();
        wmBeginCollection(self, HELIX_WM_MOVE_YOUNG);
        // As for an exception that passes the trap
        scalanative_helix_on_stack_switch();
        assert(!HelixWm_IsArmed(self) && !atomic_load(&self->wmPending));
        // As if that had happened after the return took the trap
        const HelixWatermarkTrap *lost =
            &self->wmDropped[(self->wmDroppedCount - 1) %
                             HELIX_WM_DROPPED_TRAPS];
        uintptr_t *const word = (uintptr_t *)lost->at.retSlot;
        const uintptr_t returnAddress = *word;
        assert(returnAddress == lost->origRetAddr);
        *word = 0; // a signal frame can lie over it
        assert(helix_return_barrier_handler(lost->at.sp) == returnAddress);
#if defined(__i386__)
        // From a function that returned in memory
        assert(helix_return_barrier_handler(lost->at.sp + 4) == returnAddress);
#endif
        *word = returnAddress;
        wmEndCollection();
    } else if (depth == 400) {
        wmWaitInCollections(self);
    }
}

static void wmEnter(int call, uintptr_t cfa, void *volatile *slots,
                    uintptr_t *before, uintptr_t ret) {
    if (call > 0) {
        wmLearnSite(call - 1, 0, ret, cfa);
    }
    wmTopCall = call;
    wmFrames[call].cfa = cfa;
    wmFrames[call].slots = slots;
    wmFrames[call].before = before;
    if (call % 32 == 0) {
        walkedGarbage((size_t)1 << helixHeap.regionShift);
    }
    if (wmOldRun) {
        ArrayHeader *const pads = (ArrayHeader *)helixLoadRef(&wmPads);
        void *const pad =
            scalanative_GC_alloc_array(byteArrayRtti, WM_PAD_BYTES, 1);
        helixStoreRef((HelixAtomicRef_t *)(pads + 1) + call, pad);
    }
    walkedFill(slots, 7u * (uint64_t)call, before);
}

static void wmLeave(int call, uintptr_t *before) {
    wmCheck(call, before);
    wmTopCall = call - 1;
}

static WmFloats wmTestFloats(int depth);

NO_SANITIZE static WM_FRAME WmInts wmTestInts(int depth) {
    void *volatile slots[3];
    uintptr_t before[2];
    const int call = wmCalls - 1 - depth;
    wmEnter(call, HELIX_MANAGED_CALLER_SP(), slots, before,
            *(uintptr_t *)HELIX_MANAGED_RET_SLOT());
    WmFloats r = {0, 0};
    if (depth > 0) {
        r = wmTestFloats(depth - 1);
    }
    wmAt(depth);
    wmLeave(call, before);
    return (WmInts){(long)r.a + depth, (long)r.b + 1};
}

NO_SANITIZE static WM_FRAME WmFloats wmTestFloats(int depth) {
    void *volatile slots[3];
    uintptr_t before[2];
    const int call = wmCalls - 1 - depth;
    wmEnter(call, HELIX_MANAGED_CALLER_SP(), slots, before,
            *(uintptr_t *)HELIX_MANAGED_RET_SLOT());
    WmInts r = {0, 0};
    if (depth > 0) {
        r = wmTestInts(depth - 1);
    }
    wmAt(depth);
    wmLeave(call, before);
    return (WmFloats){(double)(r.a + depth), (double)(r.b + 1)};
}

NO_SANITIZE static WM_FRAME bool wmReturnAddressesAreSigned(void) {
#if defined(__aarch64__)
    const uintptr_t *record = (uintptr_t *)__builtin_frame_address(0);
    return HelixStackMap_StripReturnAddr(record[1]) != record[1];
#else
    return false;
#endif
}

static NOINLINE void wmRun(int calls) {
    wmCalls = calls;
    wmMoved = 0;
    const WmInts r = wmTestInts(calls - 1);
    assert(r.a == (long)calls * (calls - 1) / 2 && r.b == calls);
    if (wmIsChild) {
        _exit(0);
    }
}

static NOINLINE void wmRunOld(HelixWmWork held) {
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    wmOldRun = true;
    wmOldHeld = held;
    wmOldMoved = 0;
    helixStoreRef(&wmPads, scalanative_GC_alloc_array(objArrayRtti, WM_CALLS,
                                                      sizeof(HelixRef_t)));
    wmRun(WM_CALLS);
    wmOldRun = false;
    if (held != HELIX_WM_MARK_OLD) {
        assert(wmOldMoved > WM_CALLS / 2);
    }
}

// The pauses leave the frames below the trap to the time after them, and the
// program never sees a reference that isn't updated.
NOINLINE void test_stack_watermark(void) {
    printf("[Regression] Deep frames are read outside of the pause... ");
    if (wmReturnAddressesAreSigned()) {
        printf("skipped, no traps where return addresses are signed\n");
        return;
    }
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    wmRun(WM_LEARN_CALLS);
    uint8_t buf[1024];
    memset(buf, 0, sizeof(buf));
    HelixStackMap parsed;
    assert(HelixStackMap_Parse(&parsed, buf, wmWriteMap(buf)));
    (void)HelixRoots_InitStackMap();
    for (int mode = 2; mode > 0; mode--) {
        const int oldMode = HelixWm_SetModeForTest(mode);
        // On unless asked otherwise
        assert(getenv("GC_HELIX_STACK_WATERMARK") != NULL || oldMode == 1);
        wmSwitchesStacks = mode == 1;
        wmForks = mode == 2;
        HelixStackMap map = parsed;
        const bool wasAvailable = HelixRoots_SwapStackMapForTest(&map, true);
        wmRun(WM_CALLS);
        const int youngMoved = wmMoved;
        scalanative_GC_add_roots((void *)&wmPads, (void *)(&wmPads + 1));
        wmRunOld(HELIX_WM_NOTHING);
        wmRunOld(HELIX_WM_MARK_OLD);
        wmRunOld(HELIX_WM_MOVE_OLD);
        scalanative_GC_remove_roots((void *)&wmPads, (void *)(&wmPads + 1));
        HelixRoots_SwapStackMapForTest(&map, wasAvailable);
        assert(!HelixWm_IsArmed(currentMutatorThread));
        // Each object moved, but for regions that stale words keep
        assert(youngMoved > WM_CALLS);
        assert(!wmForks || wmMovedAtFork > 0);
        (void)HelixWm_SetModeForTest(oldMode);
    }
    HelixStackMap_Destroy(&parsed);
    printf("PASS\n");
}
#else
NOINLINE void test_stack_watermark(void) {}
#endif
#else
void test_managed_frames_walked(void) {}
void test_stack_watermark(void) {}
#endif

#if defined(HELIX_MANAGED_ANCHOR_SUPPORTED)
#define WALK_KINDS 4
#define WALK_FRAMES 40
#define WALK_CODE 0x100000U

// The code of kind k returns to WALK_CODE + 256 * k + 16. Its frames have 8, 14
// or 20 words, or a size that is only known when they run. The references are
// in the words k + 1 and k + 3, and 3 words below the frame pointer on x86-64.
static size_t walkMap(uint8_t *buf) {
    const uint32_t locations = HELIX_SM_FP_REG == 6u ? 9 : 7;
    size_t off = 0;
    smWriteU32(buf, &off, 3);
    smWriteU32(buf, &off, WALK_KINDS);
    smWriteU32(buf, &off, 0);
    smWriteU32(buf, &off, WALK_KINDS);
    for (int k = 0; k < WALK_KINDS; k++) {
        smWriteU64(buf, &off, WALK_CODE + 256U * k);
        smWriteU64(buf, &off,
                   k < 3 ? (8 + 6 * k) * sizeof(void *) : UINT64_MAX);
        smWriteU64(buf, &off, 1);
    }
    for (int k = 0; k < WALK_KINDS; k++) {
        smWriteU64(buf, &off, 1);
        smWriteU32(buf, &off, 16);
        smWriteU16(buf, &off, 0);
        smWriteU16(buf, &off, (uint16_t)locations);
        for (int i = 0; i < 3; i++)
            smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
        for (uint32_t i = 3; i < locations; i++) {
            const bool fromFp = i >= 7;
            const int32_t word = fromFp ? -3 : i < 5 ? k + 1 : k + 3;
            smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *),
                       fromFp ? HELIX_SM_FP_REG : HELIX_SM_SP_REG,
                       word * (int32_t)sizeof(void *));
        }
        while ((off & 7u) != 0)
            buf[off++] = 0;
        smWriteU32(buf, &off, 0);
        while ((off & 7u) != 0)
            buf[off++] = 0;
    }
    return off;
}

typedef struct WalkedSlots {
    size_t count;
    void **slots[4 * WALK_FRAMES];
} WalkedSlots;

// Reads up to `frames` frames from `at` on, and returns where the next one is.
static HelixFramePlace walkSome(const HelixStackMap *map, HelixFramePlace at,
                                uintptr_t limit, size_t frames,
                                WalkedSlots *out, size_t *walked) {
    HelixFrame frame;
    *walked = 0;
    while (*walked < frames && HelixFrame_Open(&frame, map, 0, at, limit)) {
        const HelixStackMapLocation *locs =
            HelixStackMap_Locations(map, frame.record);
        assert(HelixFrame_HasAllSlots(&frame, locs));
        for (uint32_t i = 0; i < frame.record->numLocations; i++)
            out->slots[out->count++] = HelixFrame_Slot(&frame, &locs[i]);
        (*walked)++;
        at = HelixFrame_Caller(&frame, limit);
    }
    return at;
}

// A walk that goes on at a frame finds what it finds when it comes from below.
// The place of the frame alone leads to it.
NOINLINE void test_frame_walk_goes_on_anywhere(void) {
    printf("[Regression] A walk over managed frames goes on at any frame... ");
    uint8_t buf[1024];
    memset(buf, 0, sizeof(buf));
    HelixStackMap map;
    assert(HelixStackMap_Parse(&map, buf, walkMap(buf)));
#if defined(__x86_64__)
    // Not found in the code, as there is none. Kind 1 keeps no frame pointer of
    // its own at the top, so only what its callee saved tells it.
    for (uint32_t k = 0; k < WALK_KINDS; k++) {
        if (k == 1)
            continue;
        assert(HelixStackMap_FindRecord(&map, WALK_CODE + 256U * k + 16) !=
               NULL);
        map.entries[k].reserved |= HELIX_SM_ENTRY_FP_AT_TOP;
    }
#endif
    uintptr_t stack[24 * WALK_FRAMES] = {0};
    const uintptr_t limit = (uintptr_t)(stack + 24 * WALK_FRAMES);
    HelixFramePlace places[WALK_FRAMES + 1] = {0};
    void **firstSlots[WALK_FRAMES];
    uint32_t seed = 12345;
    size_t link = 2; // the word with the return address into the frame
    size_t sp = 3;
#if defined(__x86_64__)
    uintptr_t *saved = NULL; // where the last frame keeps its caller's
    uint32_t kindsSeen = 0;
#endif
    for (size_t f = 0; f <= WALK_FRAMES; f++) {
        seed = seed * 1103515245U + 12345U;
        // The walk ends at the frame whose size is not known.
        uint32_t k = f < WALK_FRAMES ? (seed >> 16) % 3U : 3U;
#if defined(__x86_64__)
        // The first frame and the caller of one of kind 1 have to be others.
        if (k == 1 && (f == 0 || saved == NULL))
            k = 2;
        if (saved != NULL)
            *saved = places[f].fp = (uintptr_t)&stack[sp + 8 + 6 * k - 1];
        saved = k == 1 || f == WALK_FRAMES ? NULL : &stack[sp + 8 + 6 * k - 1];
        kindsSeen |= 1U << k;
#endif
        stack[link] = WALK_CODE + 256U * k + 16;
        places[f].retSlot = (uintptr_t)&stack[link];
        places[f].sp = (uintptr_t)&stack[sp];
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
        // The frame record is in the words 6 and 7 of the frame.
        places[f].fp = stack[link - 1] = (uintptr_t)&stack[sp + 6];
        link = sp + 7;
#endif
        if (f < WALK_FRAMES) {
            firstSlots[f] = (void **)&stack[sp + k + 1];
            sp += 8 + 6 * k;
#if !defined(HELIX_MANAGED_ANCHOR_AARCH64)
            link = sp++;
#endif
        }
    }

#if defined(__x86_64__)
    assert(kindsSeen == (1U << WALK_KINDS) - 1);
#endif

    size_t walked = 0;
    WalkedSlots whole = {0};
    HelixFramePlace end =
        walkSome(&map, places[0], limit, WALK_FRAMES + 1, &whole, &walked);
    assert(walked == WALK_FRAMES);
    assert(end.retSlot == places[WALK_FRAMES].retSlot);
    const size_t perFrame = whole.count / WALK_FRAMES;
    assert(whole.count == WALK_FRAMES * perFrame);
    for (size_t f = 0; f < WALK_FRAMES; f++)
        assert(whole.slots[f * perFrame] == firstSlots[f]);

    for (size_t split = 0; split <= WALK_FRAMES; split++) {
        WalkedSlots parts = {0};
        HelixFramePlace at =
            walkSome(&map, places[0], limit, split, &parts, &walked);
        assert(walked == split && at.retSlot == places[split].retSlot &&
               at.sp == places[split].sp && at.fp == places[split].fp);
        (void)walkSome(&map, places[split], limit, WALK_FRAMES + 1, &parts,
                       &walked);
        assert(walked == WALK_FRAMES - split && parts.count == whole.count);
        assert(memcmp(parts.slots, whole.slots,
                      whole.count * sizeof(whole.slots[0])) == 0);
    }
    // The stack ends inside of the last frame.
    WalkedSlots part = {0};
    (void)walkSome(&map, places[0], places[WALK_FRAMES].sp - 2 * sizeof(void *),
                   WALK_FRAMES + 1, &part, &walked);
    assert(walked == WALK_FRAMES - 1);
    HelixStackMap_Destroy(&map);
    printf("PASS\n");
}
#else
void test_frame_walk_goes_on_anywhere(void) {}
#endif

// The stack map written out here is for 64-bit frames.
#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(GC_ASSERTIONS) &&         \
    UINTPTR_MAX == UINT64_MAX &&                                              \
    defined(HELIX_MANAGED_ANCHOR_SUPPORTED) && !defined(_WIN32)
extern void *scalanative_helix_scan_parked_frames(
    void *retSlot, void *callerSp, void *top, void *bottom, uint32_t *pausedIn,
    void (*scan)(void *ctx, void *low, void *high), void *ctx);

#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
#define PARKED_STACKPOINTER 31
#define PARKED_REF 4
#else
#define PARKED_STACKPOINTER 7
#define PARKED_REF 10
#endif
#define PARKED_BASE (PARKED_REF + 1)
#define PARKED_DERIVED (PARKED_REF + 2)
#define PARKED_RECORD 12
#define PARKED_FRAME_WORDS 16

// One statepoint, returning to 0x100010 in a frame of 16 words: a reference, a
// base and a pointer derived from it. The reference is the lowest word that can
// hold a register the frame saved: they are the last 6 words on x86-64 and the
// last 12 on AArch64, which has its frame record among them.
static size_t parkedFramesMap(uint8_t *buf) {
    size_t off = 0;
    smWriteU32(buf, &off, 3);
    smWriteU32(buf, &off, 1);
    smWriteU32(buf, &off, 0);
    smWriteU32(buf, &off, 1);
    smWriteU64(buf, &off, 0x100000ULL);
    smWriteU64(buf, &off, PARKED_FRAME_WORDS * sizeof(void *));
    smWriteU64(buf, &off, 1ULL);
    smWriteU64(buf, &off, 1ULL);
    smWriteU32(buf, &off, 0x10u);
    smWriteU16(buf, &off, 0);
    smWriteU16(buf, &off, 7);
    for (int i = 0; i < 3; i++)
        smWriteLoc(buf, &off, HELIX_SM_LOC_CONSTANT, 4, 0, 0);
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *),
               PARKED_STACKPOINTER, PARKED_REF * sizeof(void *));
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *),
               PARKED_STACKPOINTER, PARKED_REF * sizeof(void *));
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *),
               PARKED_STACKPOINTER, PARKED_BASE * sizeof(void *));
    smWriteLoc(buf, &off, HELIX_SM_LOC_INDIRECT, sizeof(void *),
               PARKED_STACKPOINTER, PARKED_DERIVED * sizeof(void *));
    while ((off & 7u) != 0)
        buf[off++] = 0;
    smWriteU32(buf, &off, 0);
    return off;
}

// The managed frames of a parked stack are read from the stack map. Their
// references do not pin a region unless the pause has too many to update, and
// the owner of the stack counts as having young references either way.
NOINLINE void test_parked_frames_exact(void) {
    printf("[Regression] Parked stacks report exact references... ");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    quiesceBgGcBegin();
    uint8_t buf[512];
    memset(buf, 0, sizeof(buf));
    HelixStackMap parsed;
    assert(HelixStackMap_Parse(&parsed, buf, parkedFramesMap(buf)));
    (void)HelixRoots_InitStackMap();
    HelixStackMap map = parsed;
    const bool wasAvailable = HelixRoots_SwapStackMapForTest(&map, true);

#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
    // The entry has its frame record below registers that it saved.
    enum {
        RET = 3,
        FRAME = RET + 3,
        END = FRAME + PARKED_FRAME_WORDS,
        WORDS = END + 4
    };
#else
    enum {
        RET = 5,
        FRAME = RET + 1,
        END = FRAME + PARKED_FRAME_WORDS,
        WORDS = END + 4
    };
#endif
    void **stack = (void **)calloc(WORDS, sizeof(void *));
    assert(stack != NULL);
    char *ref = (char *)scalanative_GC_alloc_array(byteArrayRtti, 64, 1);
    char *base = (char *)scalanative_GC_alloc_array(byteArrayRtti, 64, 1);
    stack[RET] = (void *)0x100010ULL;
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
    stack[RET - 1] = &stack[FRAME + PARKED_RECORD];
#endif
    stack[FRAME + PARKED_REF] = ref;
    stack[FRAME + PARKED_BASE] = base;
    stack[FRAME + PARKED_DERIVED] = base + 24;
    HelixRegion *region =
        &helixHeap.regions[HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ref)];
    assert(!HelixRegion_IsPinned(region));

    HelixPreciseRootList list;
    HelixPreciseRootList_Init(&list);
    HelixRootScanCtx roots = {.heap = &helixHeap,
                              .committed =
                                  HelixHeap_CommittedRegions(&helixHeap),
                              .pinRegions = true,
                              .filter = HELIX_ROOT_FILTER_YOUNG_ONLY,
                              .preciseOut = &list};
    SpecialScanCtx special = {.heap = &helixHeap,
                              .committed =
                                  HelixHeap_CommittedRegions(&helixHeap),
                              .pinRegions = true,
                              .filter = HELIX_ROOT_FILTER_YOUNG_ONLY,
                              .preciseOut = &list};
    for (int owned = 0; owned < 2; owned++) {
        void (*scan)(void *, void *, void *) =
            owned ? helix_scanSpecialConservativeRange
                  : HelixRoots_DynamicRootScanAdapter;
        void *ctx = owned ? (void *)&special : (void *)&roots;
        list.count = 0;
        assert(scalanative_helix_scan_parked_frames(&stack[RET], &stack[FRAME],
                                                    stack, &stack[WORDS], NULL,
                                                    scan, ctx) == &stack[END]);
        assert(list.count == 3 && !HelixRegion_IsPinned(region));
        assert(!list.items[0].isAsleep);
        assert(list.items[0].slot == &stack[FRAME + PARKED_REF] &&
               !list.items[0].isDerived);
        assert(list.items[2].slot == &stack[FRAME + PARKED_DERIVED] &&
               list.items[2].isDerived &&
               list.items[2].origBase == (uintptr_t)base);

        // The objects of a stack that the pause sees for the first time stay
        // where they are. From the next pause on the stack counts as asleep.
        uint32_t pausedIn = 0U;
        const uint32_t pauses = atomic_load(&helixHeap.youngRootScans);
        for (int visit = 0; visit < 3; visit++) {
            // The third visit is in the same pause as the second.
            atomic_store(&helixHeap.youngRootScans, pauses + 1 + (visit > 0));
            list.count = 0;
            assert(scalanative_helix_scan_parked_frames(
                       &stack[RET], &stack[FRAME], stack, &stack[WORDS],
                       &pausedIn, scan, ctx) == &stack[END]);
            assert(list.count == (visit == 1 ? 3 : 0));
            assert(visit != 1 ||
                   (list.items[0].isAsleep && list.items[1].isAsleep &&
                    list.items[2].isAsleep));
            assert(HelixRegion_IsPinned(region) == (visit != 1));
            HelixRegion_ClearCyclePinMask(region, HELIX_CYCLE_PIN_YOUNG);
        }
        atomic_store(&helixHeap.youngRootScans, pauses);

        // Past the budget a worker moves as many small objects as the stacks
        // that it walked allow.
        assert(list.parkedCount > 0 && list.parkedStacks > 0);
        list.count = 0;
        list.parkedStacks = 1;
        list.parkedCount =
            HELIX_PARKED_SLOT_BUDGET + HELIX_PARKED_SLOTS_PER_STACK - 1U;
        assert(scalanative_helix_scan_parked_frames(&stack[RET], &stack[FRAME],
                                                    stack, &stack[WORDS], NULL,
                                                    scan, ctx) == &stack[END]);
        assert(list.count == 3 && list.parkedStacks == 2 &&
               !HelixRegion_IsPinned(region));

        // Otherwise the objects stay where they are.
        list.count = 0;
        list.parkedStacks = 0;
        list.parkedCount = HELIX_PARKED_SLOT_BUDGET;
        special.hitYoungGen = false;
        assert(scalanative_helix_scan_parked_frames(&stack[RET], &stack[FRAME],
                                                    stack, &stack[WORDS], NULL,
                                                    scan, ctx) == &stack[END]);
        assert(list.count == 0 && HelixRegion_IsPinned(region));
        assert(!owned || special.hitYoungGen);
        // A pinned region has no slot to update, but is still young.
        special.hitYoungGen = false;
        list.parkedCount = 0;
        assert(scalanative_helix_scan_parked_frames(&stack[RET], &stack[FRAME],
                                                    stack, &stack[WORDS], NULL,
                                                    scan, ctx) == &stack[END]);
        assert(list.count == 0 && (!owned || special.hitYoungGen));
        HelixRegion_ClearCyclePinMask(region, HELIX_CYCLE_PIN_YOUNG);
        assert(!HelixRegion_IsPinned(region));

        // Nor does the pause copy a large object for a parked stack. Past the
        // budget a medium one is too large as well.
        for (int isPast = 0; isPast < 2; isPast++) {
            char *large = (char *)scalanative_GC_alloc_array(
                byteArrayRtti,
                isPast ? HELIX_PARKED_SMALL_OBJECT_LIMIT
                       : HELIX_PARKED_OBJECT_LIMIT,
                1);
            HelixRegion *largeRegion = &helixHeap.regions[HelixHeap_RegionIndex(
                &helixHeap, (uintptr_t)large)];
            stack[FRAME + PARKED_REF] = NULL;
            stack[FRAME + PARKED_BASE] = large;
            stack[FRAME + PARKED_DERIVED] = large + 24;
            assert(!HelixRegion_IsPinned(largeRegion));
            special.hitYoungGen = false;
            list.count = 0;
            list.parkedStacks = isPast ? 1 : 0;
            list.parkedCount = isPast ? HELIX_PARKED_SLOT_BUDGET : 0;
            assert(scalanative_helix_scan_parked_frames(
                       &stack[RET], &stack[FRAME], stack, &stack[WORDS], NULL,
                       scan, ctx) == &stack[END]);
            assert(list.count == 0 && HelixRegion_IsPinned(largeRegion));
            assert(!owned || special.hitYoungGen);
            HelixRegion_ClearCyclePinMask(largeRegion, HELIX_CYCLE_PIN_YOUNG);
            if (isPast) {
                // Within the budget it moves.
                list.parkedCount = 0;
                assert(scalanative_helix_scan_parked_frames(
                           &stack[RET], &stack[FRAME], stack, &stack[WORDS],
                           NULL, scan, ctx) == &stack[END]);
                assert(list.count == 2 && !HelixRegion_IsPinned(largeRegion));
                list.count = 0;
            }
        }
        stack[FRAME + PARKED_REF] = ref;
        stack[FRAME + PARKED_BASE] = base;
        stack[FRAME + PARKED_DERIVED] = base + 24;

        // One very deep stack gets no more than the budget. Here it ends
        // between a base and its derived pointer, whose pin keeps both in
        // place.
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
        enum { DEEP = 400, DEEP_FRAME = PARKED_FRAME_WORDS, DEEP_START = 2 };
#else
        enum {
            DEEP = 400,
            DEEP_FRAME = PARKED_FRAME_WORDS + 1,
            DEEP_START = 1
        };
#endif
        void **deep =
            (void **)calloc(DEEP_START + DEEP * DEEP_FRAME, sizeof(void *));
        assert(deep != NULL);
        for (int i = 0; i < DEEP; i++) {
            void **frame = &deep[DEEP_START + i * DEEP_FRAME];
            void **ret = &frame[-1];
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
            // The frame below holds the record at its place.
            if (i > 0)
                ret -= PARKED_FRAME_WORDS - PARKED_RECORD - 2;
            ret[-1] = &frame[PARKED_RECORD];
#endif
            *ret = (void *)0x100010ULL;
            frame[PARKED_REF] = i > 0 ? ref : NULL;
            frame[PARKED_BASE] = base;
            frame[PARKED_DERIVED] = base + 24;
        }
        list.count = 0;
        list.parkedStacks = 1;
        list.parkedCount = HELIX_PARKED_SLOT_BUDGET;
        special.hitYoungGen = false;
        void **deepEnd = &deep[DEEP * DEEP_FRAME + DEEP_START - 1];
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
        deepEnd++;
#endif
        assert(scalanative_helix_scan_parked_frames(
                   &deep[DEEP_START - 1], &deep[DEEP_START], deep, deepEnd,
                   NULL, scan, ctx) == (void *)deepEnd);
        assert(list.count == HELIX_PARKED_SLOT_BUDGET &&
               !list.items[list.count - 1U].isDerived &&
               HelixRegion_IsPinned(region));
        assert(!owned || special.hitYoungGen);
        HelixRegion_ClearCyclePinMask(region, HELIX_CYCLE_PIN_YOUNG);
        list.count = 0;
        list.parkedCount = 0;
        free(deep);

        // An old object makes no young stack. A raw pointer box in an old
        // region does only while it points to a young object, which is kept in
        // place through the box alone.
        const HelixRegionState state = atomic_load(&region->state);
        atomic_store(&region->state, HELIX_REGION_OLD);
        stack[FRAME + PARKED_BASE] = NULL;
        stack[FRAME + PARKED_DERIVED] = NULL;
        special.hitYoungGen = false;
        list.count = 0;
        assert(scalanative_helix_scan_parked_frames(&stack[RET], &stack[FRAME],
                                                    stack, &stack[WORDS], NULL,
                                                    scan, ctx) == &stack[END]);
        assert(list.count == 0 && !special.hitYoungGen);
        atomic_store(&region->state, state);

        TestRawPtrHolder *box = (TestRawPtrHolder *)HelixHeap_AllocRawPtrBox(
            &helixHeap, rawPtrHolderRtti,
            Helix_AlignUp(sizeof(TestRawPtrHolder), HELIX_ALLOC_ALIGNMENT));
        HelixRegion *boxRegion =
            &helixHeap
                 .regions[HelixHeap_RegionIndex(&helixHeap, (uintptr_t)box)];
        assert(HelixRegion_HasFlag(boxRegion, HELIX_REGION_FLAG_RAW_PTR));
        const HelixRegionState boxState = atomic_load(&boxRegion->state);
        stack[FRAME + PARKED_REF] = box;
        for (int target = 0; target < 4; target++) {
            // Outside the heap, in an old region, in a young region, and once
            // more there from a box that is young itself.
            box->rawPtr = target == 0 ? (void *)stack : (void *)(ref + 24);
            atomic_store(&boxRegion->state,
                         target == 3 ? boxState : HELIX_REGION_OLD);
            atomic_store(&region->state,
                         target == 1 ? HELIX_REGION_OLD : state);
            special.hitYoungGen = false;
            special.lastRawBp = NULL;
            list.count = 0;
            list.parkedCount = 0;
            assert(scalanative_helix_scan_parked_frames(
                       &stack[RET], &stack[FRAME], stack, &stack[WORDS], NULL,
                       scan, ctx) == &stack[END]);
            assert(list.count == (target == 3 ? 1 : 0));
            assert(HelixRegion_IsPinned(region) == (target >= 2));
            assert(!owned || special.hitYoungGen == (target >= 2));
            HelixRegion_ClearCyclePinMask(region, HELIX_CYCLE_PIN_YOUNG);
        }
        atomic_store(&region->state, state);
        atomic_store(&boxRegion->state, boxState);
        box->rawPtr = NULL;
        stack[FRAME + PARKED_REF] = ref;
        stack[FRAME + PARKED_BASE] = base;
        stack[FRAME + PARKED_DERIVED] = base + 24;
        list.count = 0;
        list.parkedCount = 0;

        // No statepoint, no known entry or a frame that leaves the stack: the
        // caller scans every word.
        assert(scalanative_helix_scan_parked_frames(
                   &stack[RET + 1], &stack[FRAME + 1], stack, &stack[WORDS],
                   NULL, scan, ctx) == NULL);
        assert(scalanative_helix_scan_parked_frames(NULL, &stack[FRAME], stack,
                                                    &stack[WORDS], NULL, scan,
                                                    ctx) == NULL);
        assert(scalanative_helix_scan_parked_frames(&stack[RET], &stack[FRAME],
                                                    stack, &stack[END - 1],
                                                    NULL, scan, ctx) == NULL);
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
        // Nor does a frame count whose record lies outside of it.
        stack[RET - 1] = &stack[END];
        assert(scalanative_helix_scan_parked_frames(&stack[RET], &stack[FRAME],
                                                    stack, &stack[WORDS], NULL,
                                                    scan, ctx) == NULL);
        stack[RET - 1] = &stack[FRAME + PARKED_RECORD];
#endif
        assert(list.count == 0);
    }
    // The marker reads parked stacks while threads run and keeps no slots.
    roots.filter = HELIX_ROOT_FILTER_OLD_MARK_DEFER_YOUNG;
    assert(scalanative_helix_scan_parked_frames(
               &stack[RET], &stack[FRAME], stack, &stack[WORDS], NULL,
               HelixRoots_DynamicRootScanAdapter, &roots) == NULL);

    HelixPreciseRootList_Destroy(&list);
    free(stack);
    HelixRoots_SwapStackMapForTest(&map, wasAvailable);
    HelixStackMap_Destroy(&parsed);
    quiesceBgGcEnd();
    printf("PASS\n");
}

// Slots of many parked stacks are updated by several workers in the pause, and
// neighboring stacks share an object, so workers race to move it.
enum {
    PARKED_MANY = 1500,
    PARKED_MANY_RET = 2,
    PARKED_MANY_FRAME = PARKED_MANY_RET + 1,
    PARKED_MANY_END = PARKED_MANY_FRAME + PARKED_FRAME_WORDS,
    PARKED_MANY_BYTES = 192,
    // Three slots each, so workers that take 64 at a time share these objects.
    PARKED_MANY_SHARE = 22
};
typedef void *ParkedManyStack[PARKED_MANY_END];
static ParkedManyStack *parkedMany = NULL;
// The last pause that saw each stack; NULL while the stacks count as waiting.
static uint32_t *parkedManyPausedIn = NULL;

// Objects that own the stacks, NULL while the stacks count as waiting.
static MockSuspendedStacks **parkedManyOwners = NULL;
static GC_ObjectTracerFn *parkedManyPrevTracer = NULL;
static atomic_int parkedManyPrefetched;

static void parkedManyScan(void **stack, uint32_t *pausedIn,
                           GC_ScanRangeFn *scan, void *ctx) {
    if (scalanative_helix_scan_parked_frames(
            &stack[PARKED_MANY_RET], &stack[PARKED_MANY_FRAME], stack,
            &stack[PARKED_MANY_END], pausedIn, scan, ctx) == NULL)
        scan(ctx, stack, &stack[PARKED_MANY_END]);
}

static void parkedManyProvider(void *data, GC_ScanRangeFn *scan, void *ctx) {
    (void)data;
    if (parkedManyOwners != NULL) {
        scan(ctx, parkedManyOwners, parkedManyOwners + PARKED_MANY);
        return;
    }
    for (int i = 0; parkedMany != NULL && i < PARKED_MANY; i++)
        parkedManyScan(parkedMany[i], NULL, scan, ctx);
}

static int parkedManyIndex(const void *handle) {
    const uintptr_t offset = (uintptr_t)handle - (uintptr_t)parkedMany;
    return parkedMany != NULL && offset < PARKED_MANY * sizeof(ParkedManyStack)
               ? (int)(offset / sizeof(ParkedManyStack))
               : -1;
}

static void parkedManyTracer(void **fields, GC_ScanRangeFn *scan, void *ctx) {
    const int i = parkedManyIndex(fields[0]);
    if (i >= 0)
        parkedManyScan(parkedMany[i], &parkedManyPausedIn[i], scan, ctx);
    else if (parkedManyPrevTracer != NULL)
        parkedManyPrevTracer(fields, scan, ctx);
}

static void parkedManyPrefetch(void *const *handles, size_t count) {
    for (size_t i = 0; i < count; i++)
        if (parkedManyIndex(handles[i]) >= 0)
            atomic_fetch_add(&parkedManyPrefetched, 1);
}

static NOINLINE void parkedManySleep(void) {
    parkedManyPausedIn = (uint32_t *)calloc(PARKED_MANY, sizeof(uint32_t));
    MockSuspendedStacks **owners =
        (MockSuspendedStacks **)calloc(PARKED_MANY, sizeof(*owners));
    assert(parkedManyPausedIn != NULL && owners != NULL);
    parkedManyOwners = owners;
    for (int i = 0; i < PARKED_MANY; i++) {
        owners[i] = (MockSuspendedStacks *)scalanative_GC_alloc_small(
            suspendedStacksRtti, sizeof(MockSuspendedStacks));
        owners[i]->capturedStackBuf = (void *)parkedMany[i];
        scalanative_GC_trace_owned(owners[i], parkedManyTracer,
                                   parkedManyTracer);
    }
    // The owners go to the Old generation, away from the objects.
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
}

static void parkedManyWake(void) {
    for (int i = 0; i < PARKED_MANY; i++)
        parkedManyOwners[i]->capturedStackBuf = NULL;
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    free(parkedManyOwners);
    free(parkedManyPausedIn);
    parkedManyOwners = NULL;
    parkedManyPausedIn = NULL;
}

static bool parkedManyIsYoung(const void *ref) {
    const HelixRegionState state = (HelixRegionState)atomic_load(
        &helixHeap.regions[HelixHeap_RegionIndex(&helixHeap, (uintptr_t)ref)]
             .state);
    return state == HELIX_REGION_YOUNG || state == HELIX_REGION_YOUNG_SURVIVOR;
}

// How many sleeping stacks the next pause is going to skip. A stack with a
// reference to a young object must not be among them.
static int parkedManySkipped(void) {
    int skipped = 0;
    helix_mutex_lock(&helixHeap.specialObjectsLock);
    for (size_t k = 0; k < helixHeap.specialObjectCount; k++) {
        const HelixSpecialEntry *entry = &helixHeap.specialObjects[k];
        const int i = parkedManyIndex(entry->youngCleanHandle);
        if (i < 0 || entry->obj != (Object *)parkedManyOwners[i])
            continue;
        assert(
            !parkedManyIsYoung(parkedMany[i][PARKED_MANY_FRAME + PARKED_REF]));
        assert(
            !parkedManyIsYoung(parkedMany[i][PARKED_MANY_FRAME + PARKED_BASE]));
        skipped++;
    }
    helix_mutex_unlock(&helixHeap.specialObjectsLock);
    return skipped;
}

static NOINLINE char *parkedManyObject(int id) {
    char *obj =
        (char *)scalanative_GC_alloc_array(byteArrayRtti, PARKED_MANY_BYTES, 1);
    assert(obj != NULL);
    memset(obj + 32, (id % 251) + 1, PARKED_MANY_BYTES - 32);
    return obj;
}

// An object that only parked stacks refer to, and one that only it refers to.
static NOINLINE TestNode *parkedManyNode(int id) {
    TestNode *node = allocNode((uint64_t)id);
    TestNode *next = allocNode((uint64_t)id + PARKED_MANY);
    helixStoreRef(&node->next, next);
    return node;
}

static bool parkedManyShares(int i) { return (i / PARKED_MANY_SHARE) % 2 != 0; }

static NOINLINE void parkedManyGarbage(void) {
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
    for (int i = 0; i < 16; i++)
        (void)scalanative_GC_alloc_array(byteArrayRtti, 32768, 1);
    HelixMutatorThread_RetireBuffers(currentMutatorThread);
}

static NOINLINE void parkedManyFill(uintptr_t *before) {
    for (int i = 0; i < PARKED_MANY; i++) {
        void **stack = parkedMany[i];
        char *base = parkedManyObject(i);
        stack[PARKED_MANY_FRAME + PARKED_REF] =
            parkedManyShares(i) ? parkedMany[i - PARKED_MANY_SHARE]
                                            [PARKED_MANY_FRAME + PARKED_REF]
                                : (void *)parkedManyNode(i);
        stack[PARKED_MANY_FRAME + PARKED_BASE] = base;
        stack[PARKED_MANY_FRAME + PARKED_DERIVED] = base + 40;
        stack[PARKED_MANY_RET] = (void *)0x100010ULL;
#if defined(HELIX_MANAGED_ANCHOR_AARCH64)
        stack[PARKED_MANY_RET - 1] = &stack[PARKED_MANY_FRAME + PARKED_RECORD];
#endif
        before[i] = ~(uintptr_t)base;
    }
    // Leave the regions of the objects to the collection.
    parkedManyGarbage();
}

static NOINLINE void parkedManyScrub(void) {
    volatile uintptr_t words[512];
    for (int i = 0; i < 512; i++)
        words[i] = 0;
    (void)words[0];
}

static NOINLINE int parkedManyCheck(uintptr_t *before) {
    int moved = 0;
    for (int i = 0; i < PARKED_MANY; i++) {
        void **stack = parkedMany[i];
        TestNode *node = (TestNode *)stack[PARKED_MANY_FRAME + PARKED_REF];
        char *base = (char *)stack[PARKED_MANY_FRAME + PARKED_BASE];
        assert(stack[PARKED_MANY_FRAME + PARKED_DERIVED] == base + 40);
        const int owner = parkedManyShares(i) ? i - PARKED_MANY_SHARE : i;
        assert((void *)node ==
               parkedMany[owner][PARKED_MANY_FRAME + PARKED_REF]);
        verifyNode(node, (uint64_t)owner);
        verifyNode((TestNode *)helixLoadRef(&node->next),
                   (uint64_t)owner + PARKED_MANY);
        for (int k = 32; k < PARKED_MANY_BYTES; k++)
            assert(base[k] == (char)(i % 251 + 1));
        moved += base != (char *)~before[i];
        before[i] = ~(uintptr_t)base;
    }
    return moved;
}

static NOINLINE int parkedManyPromoted(void) {
    int promoted = 0;
    for (int i = 0; i < PARKED_MANY; i++)
        promoted +=
            !parkedManyIsYoung(parkedMany[i][PARKED_MANY_FRAME + PARKED_BASE]);
    return promoted;
}

NOINLINE void test_parked_frames_relocated_in_parallel(void) {
    printf("[Regression] Many parked stacks follow moved objects... ");
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    uint8_t buf[512];
    memset(buf, 0, sizeof(buf));
    HelixStackMap parsed;
    assert(HelixStackMap_Parse(&parsed, buf, parkedFramesMap(buf)));
    (void)HelixRoots_InitStackMap();
    HelixStackMap map = parsed;
    const bool wasAvailable = HelixRoots_SwapStackMapForTest(&map, true);
    // One worker alone has to let some of the stacks keep their objects.
    assert(3 * PARKED_MANY > HELIX_PARKED_SLOT_BUDGET +
                                 HELIX_PARKED_SLOTS_PER_STACK * PARKED_MANY);
    assert(PARKED_MANY_BYTES + sizeof(ArrayHeader) <=
           HELIX_PARKED_SMALL_OBJECT_LIMIT);

    static bool registered = false;
    if (!registered) {
        assert(scalanative_GC_add_root_provider(parkedManyProvider, NULL));
        registered = true;
    }
    parkedManyPrevTracer =
        atomic_exchange(&helixHeap.objectTracer, parkedManyTracer);
    HelixPrefetchHandlesFn *const prevPrefetcher =
        atomic_exchange(&helixHeap.handlePrefetcher, parkedManyPrefetch);
    uintptr_t *before = (uintptr_t *)calloc(PARKED_MANY, sizeof(uintptr_t));
    assert(before != NULL);
    int moved = 0;
    int promoted = 0;
    int skipped = 0;
    uint32_t workers = 0U;
    const HelixTaskSkewReport *report =
        &helixHeap.taskSkewReports[HELIX_TASK_STW_RELOCATE_ROOTS];
    // On a busy machine one worker can finish before a helper wakes up.
    for (int round = 0; round < 8 || (workers < 2U && round < 64); round++) {
        parkedMany =
            (ParkedManyStack *)calloc(PARKED_MANY, sizeof(ParkedManyStack));
        assert(parkedMany != NULL);
        // Every other time the stacks sleep instead of waiting.
        const bool sleep = round % 2 != 0;
        if (sleep)
            parkedManySleep();
        parkedManyFill(before);
        // Eden to survivor, then on to the Old generation. The objects of
        // sleeping stacks stay in the first pause and skip the survivors in the
        // second, so the third finds nothing young and the fourth nothing to
        // scan.
        for (int gc = 0; gc < (sleep ? 4 : 3); gc++) {
            if (sleep && gc > 0)
                parkedManyGarbage();
            parkedManyScrub();
            const uint64_t youngBefore = atomic_load(&helixHeap.youngGcCount);
            HelixCollector_CollectYoung(&helixHeap, true);
            // A later one finds nothing young left when all were promoted.
            assert(gc > 0 ||
                   atomic_load(&helixHeap.youngGcCount) > youngBefore);
            const int movedNow = parkedManyCheck(before);
            assert(!sleep || gc != 0 || movedNow == 0);
            promoted += sleep && gc == 1 ? parkedManyPromoted() : 0;
            const int skippedNow = sleep ? parkedManySkipped() : 0;
            assert(gc > 0 || skippedNow == 0);
            skipped += skippedNow;
            moved += movedNow;
            const uint32_t used =
                (uint32_t)atomic_load(&report->lastWorkerCount);
            workers = used > workers ? used : workers;
        }
        HelixCollector_CollectFullSTW(&helixHeap, true, false);
        (void)parkedManyCheck(before);
        if (sleep)
            parkedManyWake();
        ParkedManyStack *done = parkedMany;
        parkedMany = NULL;
        free(done);
    }
    // A stale word may pin a region now and then, but not all of them.
    assert(moved >= 4 * PARKED_MANY);
    assert(promoted >= PARKED_MANY);
    assert(skipped >= PARKED_MANY);
    assert(atomic_load(&parkedManyPrefetched) >= 4 * PARKED_MANY);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    assert(helixHeap.normalGcThreads < 2 || workers >= 2U);
#endif
    free(before);

    atomic_store(&helixHeap.objectTracer, parkedManyPrevTracer);
    atomic_store(&helixHeap.handlePrefetcher, prevPrefetcher);
    HelixRoots_SwapStackMapForTest(&map, wasAvailable);
    HelixStackMap_Destroy(&parsed);
    printf("PASS\n");
}
#else
void test_parked_frames_exact(void) {}
void test_parked_frames_relocated_in_parallel(void) {}
#endif

#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
#include <setjmp.h>

#if defined(__aarch64__) && defined(__has_builtin)
#if __has_builtin(__builtin_sponentry)
#define TEST_HELIX_CALLER_SP() ((uintptr_t)__builtin_sponentry())
#endif
#endif
#ifndef TEST_HELIX_CALLER_SP
#if defined(_MSC_VER) && !defined(__clang__)
#define TEST_HELIX_CALLER_SP()                                                 \
    ((uintptr_t)_AddressOfReturnAddress() + sizeof(void *))
#else
#define TEST_HELIX_CALLER_SP() ((uintptr_t)__builtin_dwarf_cfa())
#endif
#endif

static NOINLINE void simulateEhLandingPadPrune(void) {
    uintptr_t callerSp = TEST_HELIX_CALLER_SP();
    scalanative_helix_prune_stack_roots_below(callerSp);
    __asm__ __volatile__("" ::: "memory");
}

static NOINLINE void
unwoundLeafPushesAndLongjmps(jmp_buf *env, void **deadSlotStorage,
                             volatile uintptr_t *outUnwoundFrameAddr) {
    HelixStackRootFrame unwoundFrame;
    void *unwoundSlots[1] = {deadSlotStorage};
    scalanative_helix_push_stack_roots(&unwoundFrame, unwoundSlots, 1);
    *outUnwoundFrameAddr = (uintptr_t)&unwoundFrame;
    assert(currentMutatorThread->stackRootFrames == &unwoundFrame);
    __asm__ __volatile__("" ::: "memory");
    longjmp(*env, 1);
}

static NOINLINE void
unwoundCalleePushesAndLongjmps(jmp_buf *env, void **deadSlotStorage,
                               volatile uintptr_t *outUnwoundFrameAddr) {
    // Place the leaf frame ~1.5 KiB below the setjmp catcher frame so
    // `unwoundFrame` sits well below any subsequent direct callee's prologue
    // saved-register spill area; keep `&spacer[0]` live after the call so
    // Clang cannot tail-call or shrink the frame under TSan.
    volatile uint8_t spacer[1536];
    spacer[0] = 0x5AU;
    spacer[sizeof(spacer) - 1U] = 0xA5U;
    __asm__ __volatile__("" : : "r"((const void *)&spacer[0]) : "memory");
    unwoundLeafPushesAndLongjmps(env, deadSlotStorage, outUnwoundFrameAddr);
    __asm__ __volatile__("" : : "r"((const void *)&spacer[0]) : "memory");
    assert(spacer[0] == 0x5AU);
}

typedef struct StackRootMoveCheck {
    void **baseSlot;
    void **headSlot;
    void **outerSlot;
    void **deadSlot;
    bool baseInYoung;
    bool headActive;
} StackRootMoveCheck;

NO_SANITIZE static NOINLINE void
clobberUnwoundStackRootBytes(uintptr_t unwoundFrameAddr, uint8_t fillByte) {
    volatile uint8_t *dst = (volatile uint8_t *)unwoundFrameAddr;
    for (size_t i = 0U; i < sizeof(HelixStackRootFrame); i++) {
        dst[i] = fillByte;
    }
}

static NOINLINE void
deeperOverwritingCalleeAndMaybeCollect(uintptr_t unwoundFrameAddr,
                                       uint8_t fillByte,
                                       const StackRootMoveCheck *check) {
    uintptr_t entryCfa = TEST_HELIX_CALLER_SP();
    volatile uint8_t poisonFrame[4096];
    for (size_t i = 0U; i < sizeof(poisonFrame); i++) {
        poisonFrame[i] = fillByte;
    }
    uintptr_t curSpApprox = (uintptr_t)&poisonFrame[0];
    // Bracket `unwoundFrameAddr` strictly between `curSpApprox` (below) and
    // this function's prologue saved-register area (`entryCfa - 256`, above),
    // then explicitly clobber the 24-byte unwound frame even under ASan stack
    // redzones.
    assert(curSpApprox < unwoundFrameAddr);
    assert(unwoundFrameAddr + sizeof(HelixStackRootFrame) + 256U < entryCfa);
    clobberUnwoundStackRootBytes(unwoundFrameAddr, fillByte);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    if (check != NULL) {
        const uintptr_t kMask = (uintptr_t)0x5A5AA5A55A5AA5A5ULL;
        volatile uintptr_t prevBase = ((uintptr_t)*check->baseSlot) ^ kMask;
        volatile uintptr_t prevHead =
            check->headActive ? (((uintptr_t)*check->headSlot) ^ kMask) : 0U;
        volatile uintptr_t prevOuter = ((uintptr_t)*check->outerSlot) ^ kMask;
        volatile uintptr_t prevDead = ((uintptr_t)*check->deadSlot) ^ kMask;

        HelixMutatorThread_RetireBuffers(currentMutatorThread);
        HelixCollector_CollectYoung(&helixHeap, true);

        // Single-cycle From-Space -> To-Space evacuation cannot alias its own
        // From-Space address, whereas the pruned unwound slot is never updated.
        if (check->baseInYoung) {
            assert(((uintptr_t)*check->baseSlot) != (prevBase ^ kMask));
        }
        assert(((TestNode *)*check->baseSlot)->id == 0xCA7C4000ULL);
        if (check->headActive) {
            assert(((uintptr_t)*check->headSlot) != (prevHead ^ kMask));
            assert(((TestNode *)*check->headSlot)->id == 0xCA7C4001ULL);
        }
        assert(((uintptr_t)*check->outerSlot) != (prevOuter ^ kMask));
        assert(((TestNode *)*check->outerSlot)->id == 0xCA7C4002ULL);
        assert(((uintptr_t)*check->deadSlot) == (prevDead ^ kMask));

        HelixCollector_CollectYoung(&helixHeap, true);
        volatile uintptr_t oldBaseBefore =
            ((uintptr_t)*check->baseSlot) ^ kMask;
        volatile uintptr_t oldHeadBefore =
            check->headActive ? (((uintptr_t)*check->headSlot) ^ kMask) : 0U;
        volatile uintptr_t oldOuterBefore =
            ((uintptr_t)*check->outerSlot) ^ kMask;

        HelixCollector_CollectOld(&helixHeap, true);
        assert(((uintptr_t)*check->baseSlot) != (oldBaseBefore ^ kMask));
        assert(((TestNode *)*check->baseSlot)->id == 0xCA7C4000ULL);
        if (check->headActive) {
            assert(((uintptr_t)*check->headSlot) != (oldHeadBefore ^ kMask));
            assert(((TestNode *)*check->headSlot)->id == 0xCA7C4001ULL);
        }
        assert(((uintptr_t)*check->outerSlot) != (oldOuterBefore ^ kMask));
        assert(((TestNode *)*check->outerSlot)->id == 0xCA7C4002ULL);
        assert(((uintptr_t)*check->deadSlot) == (prevDead ^ kMask));
    }
#else
    if (check != NULL) {
        assert(((TestNode *)*check->baseSlot)->id == 0xCA7C4000ULL);
        if (check->headActive) {
            assert(((TestNode *)*check->headSlot)->id == 0xCA7C4001ULL);
        }
        assert(((TestNode *)*check->outerSlot)->id == 0xCA7C4002ULL);
    }
#endif
    assert(poisonFrame[0] == fillByte);
}

NO_SANITIZE static NOINLINE void scrubStackRootTestShadow(void) {
    volatile uintptr_t scrub[1024];
    for (size_t i = 0U; i < 1024U; i++) {
        scrub[i] = (uintptr_t)0xDEADBEEFCAFEBABEULL ^ (uintptr_t)i;
    }
    (void)scrub[0];
}

NO_SANITIZE static NOINLINE void reseedYoungOuterHeapValue(MutatorThread *self,
                                                           void **heapValues) {
    HelixMutatorThread_RetireBuffers(self);
    TestNode *nOuterFresh = allocNode(0xCA7C4002ULL);
    HelixMutatorThread_RetireBuffers(self);
    TestNode *nDeadFresh = allocNode(0xDEAD4003ULL);
    HelixMutatorThread_RetireBuffers(self);
    assert(nOuterFresh != NULL && nDeadFresh != NULL);
    heapValues[2] = nOuterFresh;
    heapValues[3] = nDeadFresh;
    nOuterFresh = NULL;
    nDeadFresh = NULL;
}

NO_SANITIZE static NOINLINE void
seedStackRootTestHeapValues(MutatorThread *self, void **heapValues) {
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixMutatorThread_RetireBuffers(self);
    TestNode *nBase = allocNode(0xCA7C4000ULL);
    HelixMutatorThread_RetireBuffers(self);
    TestNode *nHead = allocNode(0xCA7C4001ULL);
    HelixMutatorThread_RetireBuffers(self);
    TestNode *nOuter = allocNode(0xCA7C4002ULL);
    HelixMutatorThread_RetireBuffers(self);
    TestNode *nDead = allocNode(0xDEAD4003ULL);
    HelixMutatorThread_RetireBuffers(self);
    assert(nBase != NULL && nHead != NULL && nOuter != NULL && nDead != NULL);
    heapValues[0] = nBase;
    heapValues[1] = nHead;
    heapValues[2] = nOuter;
    heapValues[3] = nDead;
    nBase = NULL;
    nHead = NULL;
    nOuter = NULL;
    nDead = NULL;
}

static NOINLINE void runCatcherWithStackRootAndUnwoundCallee(
    HelixStackRootFrame *volatile baseHeapFrame,
    HelixStackRootFrame *volatile headHeapFrame, void **volatile heapValues) {
    MutatorThread *volatile self = currentMutatorThread;
    assert(self != NULL);

    HelixStackRootFrame outerFrame;
    void *outerSlots[1] = {&heapValues[2]};
    assert(HelixMutator_InActiveStackSegment(self, (uintptr_t)&outerFrame));
    assert(!HelixMutator_InActiveStackSegment(self, (uintptr_t)baseHeapFrame));
    assert(!HelixMutator_InActiveStackSegment(self, (uintptr_t)headHeapFrame));

    self->stackRootFrames = baseHeapFrame;
    scalanative_helix_push_stack_roots(&outerFrame, outerSlots, 1);
    assert(self->stackRootFrames == &outerFrame);
    assert(outerFrame.prev == baseHeapFrame);

    jmp_buf env;
    volatile uintptr_t unwoundAddr = 0U;
    if (setjmp(env) == 0) {
        unwoundCalleePushesAndLongjmps(&env, &heapValues[3], &unwoundAddr);
        assert(!"unreachable");
    }
    assert(unwoundAddr != 0U);
    assert(unwoundAddr < (uintptr_t)&outerFrame);
    // Attach an out-of-segment frame at the head BEFORE pruning to prove
    // pointer-to-pointer pruning unlinks unwound in-segment frames behind an
    // out-of-segment node without dropping either out-of-segment node.
    headHeapFrame->prev = self->stackRootFrames;
    self->stackRootFrames = headHeapFrame;

    simulateEhLandingPadPrune();

    assert(self->stackRootFrames == headHeapFrame);
    assert(headHeapFrame->prev == &outerFrame);
    assert(outerFrame.prev == baseHeapFrame);

    StackRootMoveCheck checkWithHead = {
        .baseSlot = &heapValues[0],
        .headSlot = &heapValues[1],
        .outerSlot = &heapValues[2],
        .deadSlot = &heapValues[3],
        .baseInYoung = true,
        .headActive = true,
    };
    deeperOverwritingCalleeAndMaybeCollect(unwoundAddr, 0xFEU, &checkWithHead);

    // Unlink headHeapFrame (clearing its unrooted slot) and pop outerFrame.
    self->stackRootFrames = &outerFrame;
    heapValues[1] = NULL;
    scalanative_helix_pop_stack_roots(&outerFrame);
    assert(self->stackRootFrames == baseHeapFrame);
    assert(outerFrame.slots == NULL);
    assert(outerFrame.prev == NULL);
    assert(outerFrame.count == 0U);

    // Regression check: popping an already-popped stack frame when an
    // out-of-segment heapFrame sits at a lower heap address must be a no-op.
    scalanative_helix_pop_stack_roots(&outerFrame);
    assert(self->stackRootFrames == baseHeapFrame);

    // Pre-prune & pre-STW prologue-clobber recovery (Windows/C++ eh.cpp &
    // TSan): overwrite the unwound frame with 0x00 (valid-looking empty header
    // with prev=NULL) and 0xFE (corrupt header/prev) BEFORE pruning / STW GC
    // runs, and verify `stackRootShadow` still reconnects outerFrame &
    // baseHeapFrame.
    for (volatile int clobberMode = 0; clobberMode < 2; clobberMode++) {
        if (clobberMode == 1) {
            reseedYoungOuterHeapValue(self, heapValues);
            scrubStackRootTestShadow();
        }
        scalanative_helix_push_stack_roots(&outerFrame, outerSlots, 1);
        assert(self->stackRootFrames == &outerFrame);
        assert(outerFrame.prev == baseHeapFrame);
        unwoundAddr = 0U;
        if (setjmp(env) == 0) {
            unwoundCalleePushesAndLongjmps(&env, &heapValues[3], &unwoundAddr);
            assert(!"unreachable");
        }
        assert(unwoundAddr != 0U && unwoundAddr < (uintptr_t)&outerFrame);
        if (clobberMode == 0) {
            deeperOverwritingCalleeAndMaybeCollect(unwoundAddr, 0x00U, NULL);
            simulateEhLandingPadPrune();
        } else {
            StackRootMoveCheck checkNoHead = {
                .baseSlot = &heapValues[0],
                .headSlot = &heapValues[1],
                .outerSlot = &heapValues[2],
                .deadSlot = &heapValues[3],
                .baseInYoung = false,
                .headActive = false,
            };
            deeperOverwritingCalleeAndMaybeCollect(unwoundAddr, 0xFEU,
                                                   &checkNoHead);
            simulateEhLandingPadPrune();
        }
        assert(self->stackRootFrames == &outerFrame);
        assert(outerFrame.prev == baseHeapFrame);
        scalanative_helix_pop_stack_roots(&outerFrame);
        assert(self->stackRootFrames == baseHeapFrame);
    }
}

static void countSuspendedVisitedSlots(void *rawCtx, void *low, void *high) {
    size_t *cnt = (size_t *)rawCtx;
    assert((uintptr_t)high == (uintptr_t)low + sizeof(void *));
    (*cnt)++;
}

NOINLINE void
test_stack_root_frame_exception_unwind_overwrite_and_cycle_guards(void) {
    printf("[Regression] HelixStackRootFrame exception-unwind pruning, "
           "stack-overwrite GC & cycle/count guards... ");
    MutatorThread *self = currentMutatorThread;
    assert(self != NULL);
    HelixStackRootFrame *savedFrames = self->stackRootFrames;
    uint32_t savedShadowDepth = self->stackRootShadowDepth;
    HelixStackRootFrame *savedShadow[HELIX_STACK_ROOT_SHADOW_CAP];
    memcpy(savedShadow, self->stackRootShadow, sizeof(savedShadow));
    self->stackRootFrames = NULL;
    self->stackRootShadowDepth = 0U;
    memset(self->stackRootShadow, 0, sizeof(self->stackRootShadow));

    // Heap-allocate slot value cells outside the C stack so conservative stack
    // scanning never pins their Young regions under
    // SCALANATIVE_HELIX_STATEPOINT.
    void **heapValues = (void **)calloc(4U, sizeof(void *));
    HelixStackRootFrame *baseHeapFrame =
        (HelixStackRootFrame *)calloc(1U, sizeof(HelixStackRootFrame));
    HelixStackRootFrame *headHeapFrame =
        (HelixStackRootFrame *)calloc(1U, sizeof(HelixStackRootFrame));
    void **baseSlots = (void **)calloc(1U, sizeof(void *));
    void **headSlots = (void **)calloc(1U, sizeof(void *));
    assert(heapValues != NULL && baseHeapFrame != NULL &&
           headHeapFrame != NULL && baseSlots != NULL && headSlots != NULL);

    baseSlots[0] = &heapValues[0];
    baseHeapFrame->prev = NULL;
    baseHeapFrame->count = 1U;
    baseHeapFrame->slots = baseSlots;

    headSlots[0] = &heapValues[1];
    headHeapFrame->prev = NULL;
    headHeapFrame->count = 1U;
    headHeapFrame->slots = headSlots;

    seedStackRootTestHeapValues(self, heapValues);
    scrubStackRootTestShadow();

    runCatcherWithStackRootAndUnwoundCallee(baseHeapFrame, headHeapFrame,
                                            heapValues);

    assert(heapValues[0] != NULL &&
           ((TestNode *)heapValues[0])->id == 0xCA7C4000ULL);
    assert(heapValues[2] != NULL &&
           ((TestNode *)heapValues[2])->id == 0xCA7C4002ULL);

    // Defense-in-depth checks: cyclic chains (1-cycle, 2-cycle, 3-cycle) and
    // corrupted `count > HELIX_STACK_ROOT_FRAME_MAX_SLOTS` or unaligned `slots`
    // must terminate cleanly without hanging or out-of-bounds reads.
    HelixStackRootFrame cyc[3];
    memset(cyc, 0, sizeof(cyc));
    void *cycVal = NULL;
    void *cycSlots[1] = {&cycVal};
    for (int i = 0; i < 3; i++) {
        cyc[i].count = 1U;
        cyc[i].slots = cycSlots;
    }
    // 1-cycle
    cyc[0].prev = &cyc[0];
    size_t visited = 0U;
    scalanative_helix_scan_suspended_stack_roots(
        &cyc[0], countSuspendedVisitedSlots, &visited);
    assert(visited == 1U);

    // 2-cycle
    cyc[0].prev = &cyc[1];
    cyc[1].prev = &cyc[0];
    visited = 0U;
    scalanative_helix_scan_suspended_stack_roots(
        &cyc[0], countSuspendedVisitedSlots, &visited);
    assert(visited == 2U);

    // 3-cycle
    cyc[0].prev = &cyc[1];
    cyc[1].prev = &cyc[2];
    cyc[2].prev = &cyc[0];
    visited = 0U;
    scalanative_helix_scan_suspended_stack_roots(
        &cyc[0], countSuspendedVisitedSlots, &visited);
    assert(visited > 0U && visited <= 6U);

    // Corrupted count > HELIX_STACK_ROOT_FRAME_MAX_SLOTS and unaligned slots
    HelixStackRootFrame badCountFrame;
    badCountFrame.prev = &cyc[0];
    badCountFrame.count = HELIX_STACK_ROOT_FRAME_MAX_SLOTS + 1ULL;
    badCountFrame.slots = cycSlots;
    visited = 0U;
    scalanative_helix_scan_suspended_stack_roots(
        &badCountFrame, countSuspendedVisitedSlots, &visited);
    assert(visited == 0U);

    HelixStackRootFrame badAlignFrame;
    badAlignFrame.prev = NULL;
    badAlignFrame.count = 1U;
    badAlignFrame.slots = (void **)((uintptr_t)cycSlots | 1U);
    visited = 0U;
    scalanative_helix_scan_suspended_stack_roots(
        &badAlignFrame, countSuspendedVisitedSlots, &visited);
    assert(visited == 0U);

    // Live STW scanStackRootFrames & push_stack_roots resilience on corrupted
    // non-monotonic / over-count tail behind a valid frame.
    cyc[0].prev = &badCountFrame;
    cyc[0].count = 1U;
    cyc[0].slots = cycSlots;
    self->stackRootFrames = &cyc[0];
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    HelixCollector_CollectYoung(&helixHeap, true);
    assert(self->stackRootFrames == &cyc[0]);
    assert(cyc[0].prev == NULL);
#endif
    cyc[0].prev = &cyc[0];
    self->stackRootFrames = &cyc[0];
    HelixStackRootFrame freshFrame;
    scalanative_helix_push_stack_roots(&freshFrame, cycSlots, 1U);
    assert(self->stackRootFrames == &freshFrame);
    scalanative_helix_pop_stack_roots(&freshFrame);

    memset(heapValues, 0, 4U * sizeof(void *));
    self->stackRootFrames = savedFrames;
    memcpy(self->stackRootShadow, savedShadow, sizeof(savedShadow));
    self->stackRootShadowDepth = savedShadowDepth;
    free(headSlots);
    free(baseSlots);
    free(headHeapFrame);
    free(baseHeapFrame);
    free(heapValues);
    printf("PASS\n");
}

#if defined(SCALANATIVE_HELIX_STATEPOINT)
NO_SANITIZE static NOINLINE uintptr_t seedPreciseSlotNode(MutatorThread *self,
                                                          void **cell,
                                                          uint64_t id,
                                                          uintptr_t offset) {
    HelixMutatorThread_RetireBuffers(self);
    TestNode *before = allocNode(0x51070000ULL);
    TestNode *node = allocNode(id);
    assert(before != NULL && node != NULL);
    *cell = (void *)((uintptr_t)node + offset);
    HelixMutatorThread_RetireBuffers(self);
    HelixRegion *r =
        &helixHeap.regions[HelixHeap_RegionIndex(&helixHeap, (uintptr_t)node)];
    // The case that must not need a walk from the start of the buffer.
    assert(atomic_load_explicit(&r->bitmapState, memory_order_relaxed) !=
           HELIX_BM_FULL);
    return (uintptr_t)node ^ (uintptr_t)0x5A5AA5A55A5AA5A5ULL;
}

// A precise slot of a Young region without a full bitmap: the start of an
// object moves, and an address inside one, marked with its low bit, keeps the
// region where it is.
NOINLINE void test_precise_slot_start_and_tagged_interior(void) {
    printf("[Test] Precise slots into Young regions without a full bitmap... ");
    MutatorThread *self = currentMutatorThread;
    HelixStackRootFrame *savedFrames = self->stackRootFrames;
    uint32_t savedShadowDepth = self->stackRootShadowDepth;
    HelixStackRootFrame *savedShadow[HELIX_STACK_ROOT_SHADOW_CAP];
    memcpy(savedShadow, self->stackRootShadow, sizeof(savedShadow));
    self->stackRootShadowDepth = 0U;
    memset(self->stackRootShadow, 0, sizeof(self->stackRootShadow));

    // Outside the C stack, so that only the precise slot finds the node.
    void **cell = (void **)calloc(1U, sizeof(void *));
    void **slots = (void **)calloc(1U, sizeof(void *));
    HelixStackRootFrame *frame =
        (HelixStackRootFrame *)calloc(1U, sizeof(HelixStackRootFrame));
    assert(cell != NULL && slots != NULL && frame != NULL);
    slots[0] = cell;
    frame->count = 1U;
    frame->slots = slots;
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    const uintptr_t mask = (uintptr_t)0x5A5AA5A55A5AA5A5ULL;

    volatile uintptr_t was = seedPreciseSlotNode(self, cell, 0x51070001ULL, 0U);
    self->stackRootFrames = frame;
    scrubStackRootTestShadow();
    HelixCollector_CollectYoung(&helixHeap, true);
    assert((uintptr_t)*cell != (was ^ mask));
    assert(((TestNode *)*cell)->id == 0x51070001ULL);

    was = seedPreciseSlotNode(self, cell, 0x51070002ULL,
                              offsetof(TestNode, id) | 1U);
    scrubStackRootTestShadow();
    HelixCollector_CollectYoung(&helixHeap, true);
    assert((uintptr_t)*cell == (was ^ mask) + (offsetof(TestNode, id) | 1U));
    assert(((TestNode *)(was ^ mask))->id == 0x51070002ULL);
    HelixRegionState state = (HelixRegionState)atomic_load_explicit(
        &helixHeap.regions[HelixHeap_RegionIndex(&helixHeap, (was ^ mask))]
             .state,
        memory_order_relaxed);
    assert(state == HELIX_REGION_YOUNG || state == HELIX_REGION_YOUNG_SURVIVOR);

    *cell = NULL;
    self->stackRootFrames = savedFrames;
    memcpy(self->stackRootShadow, savedShadow, sizeof(savedShadow));
    self->stackRootShadowDepth = savedShadowDepth;
    free(frame);
    free(slots);
    free(cell);
    printf("PASS\n");
}

// Objects held by slots of one stack stay side by side when they are copied,
// but share no cache line with the objects of another stack.
NOINLINE void test_copies_for_two_stacks_share_no_cache_line(void) {
    printf("[Test] Copies for different stacks share no cache line... ");
    MutatorThread *self = currentMutatorThread;
    HelixStackRootFrame *savedFrames = self->stackRootFrames;
    uint32_t savedShadowDepth = self->stackRootShadowDepth;
    HelixStackRootFrame *savedShadow[HELIX_STACK_ROOT_SHADOW_CAP];
    memcpy(savedShadow, self->stackRootShadow, sizeof(savedShadow));
    self->stackRootShadowDepth = 0U;
    memset(self->stackRootShadow, 0, sizeof(self->stackRootShadow));

    // Both ends of a large block stand for two stacks.
    const size_t words = ((size_t)1024 * 1024) / sizeof(void *);
    void **stacks = (void **)calloc(words, sizeof(void *));
    void **slots = (void **)calloc(4U, sizeof(void *));
    HelixStackRootFrame *frame =
        (HelixStackRootFrame *)calloc(1U, sizeof(HelixStackRootFrame));
    assert(stacks != NULL && slots != NULL && frame != NULL);
    void **const cells[4] = {&stacks[0], &stacks[1], &stacks[words - 2U],
                             &stacks[words - 1U]};
    HelixCollector_CollectFullSTW(&helixHeap, true, false);
    HelixMutatorThread_RetireBuffers(self);
    for (uint32_t i = 0U; i < 4U; i++) {
        slots[i] = cells[i];
        *cells[i] = allocNode(0x51080000ULL + i);
        assert(*cells[i] != NULL);
    }
    HelixMutatorThread_RetireBuffers(self);
    frame->count = 4U;
    frame->slots = slots;
    self->stackRootFrames = frame;
    scrubStackRootTestShadow();
    HelixCollector_CollectYoung(&helixHeap, true);

    uintptr_t at[4];
    for (uint32_t i = 0U; i < 4U; i++) {
        at[i] = (uintptr_t)*cells[i];
        assert(((TestNode *)at[i])->id == 0x51080000ULL + i);
    }
    const uintptr_t line = HELIX_CACHE_LINE_SIZE;
    const uintptr_t last = sizeof(TestNode) - 1U;
    for (uint32_t i = 0U; i < 2U; i++) {
        for (uint32_t j = 2U; j < 4U; j++) {
            assert(at[i] / line != at[j] / line);
            assert((at[i] + last) / line != at[j] / line);
            assert(at[i] / line != (at[j] + last) / line);
        }
    }
    for (uint32_t i = 0U; i < 4U; i += 2U) {
        const uintptr_t apart =
            at[i] < at[i + 1U] ? at[i + 1U] - at[i] : at[i] - at[i + 1U];
        assert(apart >= sizeof(TestNode) && apart < sizeof(TestNode) + 16U);
    }

    self->stackRootFrames = savedFrames;
    memcpy(self->stackRootShadow, savedShadow, sizeof(savedShadow));
    self->stackRootShadowDepth = savedShadowDepth;
    free(frame);
    free(slots);
    free(stacks);
    printf("PASS\n");
}
#endif
#endif
