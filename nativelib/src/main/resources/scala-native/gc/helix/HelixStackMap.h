#ifndef HELIX_STACKMAP_H
#define HELIX_STACKMAP_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

// LLVM StackMap Format v3 location types (from LLVM docs/StackMaps.rst).
typedef enum HelixStackMapLocType {
    HELIX_SM_LOC_REGISTER = 1,
    HELIX_SM_LOC_DIRECT = 2,
    HELIX_SM_LOC_INDIRECT = 3,
    HELIX_SM_LOC_CONSTANT = 4,
    HELIX_SM_LOC_CONST_INDEX = 5,
} HelixStackMapLocType;

// Sentinel indicating no paired base location index (base or self-rooted slot).
#define HELIX_SM_NO_BASE UINT16_MAX

// Entry flag set in HelixStackMapEntry.reserved when the owning function's
// machine-code prologue is verified to save the caller frame pointer at
// `[curSp + stackSize - sizeof(void *)]` (x86_64: `push %rbp; mov %rsp, %rbp`).
#define HELIX_SM_ENTRY_FP_AT_TOP 1u

// Set in HelixStackMapEntry.reserved until HelixStackMap_FindRecord first
// returns the entry: its locations are not decoded yet, and locOffset is the
// place of the record in the section, in units of 8 bytes.
#define HELIX_SM_ENTRY_ENCODED 0x8000u

// Number of DWARF registers tracked by the callee-saved slot table during
// exact frame unwind (covers x86_64 rbx/rbp/r12-r15 and AArch64 x19-x28).
#define HELIX_SM_CALLEE_SAVED_REGS 32u

// Compact runtime representation of a relocatable root location (12 bytes).
// Retains HELIX_SM_LOC_INDIRECT (3) stack slots and HELIX_SM_LOC_REGISTER (1)
// register-resident roots; locType reuses the trailing padding byte.
typedef struct HelixStackMapLocation {
    int32_t offset;
    uint16_t dwarfRegNum;
    uint16_t baseLocIndex; // index in this record's kept locations; HELIX_SM_NO_BASE
                           // for a base, and for a raw stack slot word
    uint8_t isDerived;
    uint8_t locType; // HELIX_SM_LOC_INDIRECT (3) or HELIX_SM_LOC_REGISTER (1);
                     // 0 if the frame has to be scanned word by word
} HelixStackMapLocation;

// Sentinel for empty slot in the read-only open-addressing hash table.
#define HELIX_SM_HASH_EMPTY UINT32_MAX

// Compact SoA record payload (12 bytes; returnAddr stored separately in
// HelixStackMap.returnAddrs, which the hash table looks into).
typedef struct HelixStackMapEntry {
    uint32_t stackSize;
    uint32_t locOffset;
    uint16_t numLocations;
    uint16_t reserved;
} HelixStackMapEntry;

struct HelixStackMapSource; // the section, for the records not decoded yet

typedef struct HelixStackMap {
    struct HelixStackMapSource *source;
    uint32_t numFunctions;
    uint32_t numConstants;
    uint32_t numRecords;
    uintptr_t minReturnAddr;
    uintptr_t maxReturnAddr;
    uintptr_t *returnAddrs;      // in section order, parallel to entries
    HelixStackMapEntry *entries; // only for entries from FindRecord
    size_t entryCount;
    uint32_t *hashSlots;         // power-of-2 open-addressing table -> entryIdx
    uint32_t hashMask;           // tableSize - 1
    HelixStackMapLocation *locations; // of the records decoded so far
} HelixStackMap;

// Visitor receives the exact address of a live stack root slot (`Object **`)
// so a relocating collector can update `*slot` in-place after evacuation.
// `isDerived` is true when the location represents a derived pointer slot
// emitted by LLVM gc.statepoint (base/derived pair).
typedef void (*HelixStackRootSlotVisitor)(void **slot, bool isDerived,
                                          void **baseSlot, void *ctx);

// Index the records of an LLVM StackMap v3 section by return address.
// Returns true on success, false if malformed or unsupported version.
// The section has to stay in place until HelixStackMap_Destroy, because records
// are decoded when they are first found.
bool HelixStackMap_Parse(HelixStackMap *map, const uint8_t *base, size_t size);

// Release what HelixStackMap_Parse or HelixStackMap_LoadFromSelfElf holds.
void HelixStackMap_Destroy(HelixStackMap *map);

// Undo, in the child of a fork, the decoding of a record by a thread that the
// child doesn't have.
void HelixStackMap_AfterForkChild(HelixStackMap *map);
#if defined(GC_ASSERTIONS)
// Leaves the first record of `returnAddr` as a thread leaves it that is about
// to finish decoding it, with its flags published or not.
bool HelixStackMap_HoldDecodingForTest(HelixStackMap *map, uintptr_t returnAddr,
                                       bool published);
size_t HelixStackMap_LocationCountForTest(const HelixStackMap *map);
#endif

// Strip AArch64 pointer authentication (PAC) and top-byte ignore (TBI) tag bits
// from a return address before subtracting PIE slide or searching the stackmap
// table. No-op on other architectures.
static inline uintptr_t HelixStackMap_StripReturnAddr(uintptr_t addr) {
#if defined(__aarch64__) || defined(_M_ARM64)
#if defined(__PTRAUTH__) && defined(__has_builtin) &&                          \
    __has_builtin(__builtin_ptrauth_strip)
    addr = (uintptr_t)__builtin_ptrauth_strip((void *)addr, 0);
#elif defined(__ARM_FEATURE_PAC_DEFAULT) && defined(__GNUC__)
    register uintptr_t x30 __asm__("x30") = addr;
    __asm__ volatile("hint #7" /* xpaclri */ : "+r"(x30));
    addr = x30;
#endif
    return addr & UINT64_C(0x00ffffffffffffff);
#else
    return addr;
#endif
}

// Find the stackmap record matching an exact callsite return IP. Threads can
// call this at the same time.
const HelixStackMapEntry *HelixStackMap_FindRecord(const HelixStackMap *map,
                                                   uintptr_t returnAddr);

// Visit every relocatable root slot (`void **`) for an already-located
// stackmap entry, resolving HELIX_SM_LOC_REGISTER locations through
// `calleeSavedSlot` when non-null.
size_t HelixStackMap_VisitEntryRootsWithRegs(
    const HelixStackMap *map, const HelixStackMapEntry *entry,
    uintptr_t framePtr, uintptr_t stackPtr,
    void **const calleeSavedSlot[HELIX_SM_CALLEE_SAVED_REGS],
    HelixStackRootSlotVisitor visitor, void *ctx);

// Visit every relocatable stack root slot (`void **`) for an already-located
// stackmap entry without searching again.
size_t HelixStackMap_VisitEntryRoots(const HelixStackMap *map,
                                     const HelixStackMapEntry *entry,
                                     uintptr_t framePtr, uintptr_t stackPtr,
                                     HelixStackRootSlotVisitor visitor,
                                     void *ctx);

// Visit every relocatable stack root slot (`void **`) for the given frame.
// Returns the number of unique indirect stack root slots visited.
size_t HelixStackMap_VisitFrameRoots(const HelixStackMap *map,
                                     uintptr_t returnAddr, uintptr_t framePtr,
                                     uintptr_t stackPtr,
                                     HelixStackRootSlotVisitor visitor,
                                     void *ctx);

// Return the stack frame size (in bytes) recorded for the function owning
// `returnAddr`, or 0 if not found.
uint64_t HelixStackMap_GetFrameSize(const HelixStackMap *map,
                                    uintptr_t returnAddr);

// Load and parse `.llvm_stackmaps` directly from `/proc/self/exe` (Linux ELF).
// Writes the dynamic PIE load bias (0 for `-no-pie`) to `*outSlide` if non-null.
// Caller owns `*outRawBuf` (if non-null) and should free it after destroy.
bool HelixStackMap_LoadFromSelfElf(HelixStackMap *map, uint8_t **outRawBuf,
                                   uintptr_t *outSlide);

#ifdef __cplusplus
}
#endif

#endif // HELIX_STACKMAP_H
