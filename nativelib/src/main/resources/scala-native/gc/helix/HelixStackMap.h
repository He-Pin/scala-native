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

// Set in HelixStackMapEntry.reserved of every entry that the statepoint plugin
// wrote, see HelixStackMap_LoadInPlace: the locations follow the entry.
#define HELIX_SM_ENTRY_IN_PLACE 2u

// Set beside it if a location is relative to the frame pointer (x86_64 only).
#define HELIX_SM_ENTRY_USES_FP 4u

// Set in HelixStackMapEntry.reserved until HelixStackMap_FindRecord first
// returns the entry: its locations are not decoded yet, and locOffset is the
// place of the record in the section, in units of 8 bytes.
#define HELIX_SM_ENTRY_ENCODED 0x8000u

// Number of DWARF registers tracked by the callee-saved slot table during
// exact frame unwind (covers x86_64 rbx/rbp/r12-r15 and AArch64 x19-x28).
#define HELIX_SM_CALLEE_SAVED_REGS 32u

// Compact runtime representation of a relocatable root location (8 bytes).
// Retains HELIX_SM_LOC_INDIRECT (3) stack slots and HELIX_SM_LOC_REGISTER (1)
// register-resident roots. HelixStackMapPrinter.h of the statepoint plugin
// writes the same bytes.
typedef struct HelixStackMapLocation {
    int32_t offset;
    uint16_t
        baseLocIndex; // index in this record's kept locations; HELIX_SM_NO_BASE
                      // for a base, and for a raw stack slot word
    uint8_t dwarfRegNum;
    uint8_t isDerived : 1;
    uint8_t locType : 7; // HELIX_SM_LOC_INDIRECT (3) or HELIX_SM_LOC_REGISTER
                         // (1); 0 if the frame has to be scanned word by word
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

// The calls of a function in the format of the statepoint plugin. Both fields
// are the distance of what they refer to from the field itself.
typedef struct HelixStackMapFunction {
    int32_t firstCall; // the return address of the first call
    int32_t calls; // the number of calls, their offsets from the start of the
                   // function, and for each the distance of its entry from
                   // the number of calls; each one takes 32 bits
} HelixStackMapFunction;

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
    uint32_t *hashSlots; // power-of-2 open-addressing table -> entryIdx
    uint32_t hashMask;   // tableSize - 1
    HelixStackMapLocation *locations; // of the records decoded so far
    // Only for the format of the plugin, which has none of the tables above.
    const HelixStackMapFunction *functions;
    uint32_t *functionOrder; // NULL if the functions are in address order
    uint64_t *found;         // the results of recent searches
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

// Use the stack maps that the statepoint plugin wrote, see
// HelixStackMapPrinter.h there, where they are. `functions` has to stay in
// place, and the return addresses to look up are the ones of the running
// program.
bool HelixStackMap_LoadInPlace(HelixStackMap *map,
                               const HelixStackMapFunction *functions,
                               size_t numFunctions);

// The number of records. Takes a while for stack maps that are used in place.
size_t HelixStackMap_CountRecords(const HelixStackMap *map);

// Parse a 64-bit ELF image buffer containing `.shstrtab`, `.llvm_stackmaps`,
// and optional `.text`. `buf` must remain valid until HelixStackMap_Destroy.
bool HelixStackMap_ParseElf64(HelixStackMap *map, const uint8_t *buf,
                              size_t fsize, bool *outIsPie);

// Dynamic heap + mmap bytes currently owned by `map`.
size_t HelixStackMap_AccountedBytes(const HelixStackMap *map);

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

// The DWARF numbers of the stack pointer and the frame pointer, which roots are
// relative to. On 32-bit targets the statepoint plugin only uses the former.
#if defined(__x86_64__) || defined(_M_X64)
#define HELIX_SM_SP_REG 7u
#define HELIX_SM_FP_REG 6u
#elif defined(__aarch64__) || defined(_M_ARM64)
#define HELIX_SM_SP_REG 31u
#define HELIX_SM_FP_REG 29u
#elif defined(__i386__)
#define HELIX_SM_SP_REG 4u
#define HELIX_SM_FP_REG 5u
#elif defined(__arm__)
#define HELIX_SM_SP_REG 13u
#define HELIX_SM_FP_REG 11u
#elif defined(__riscv) && __riscv_xlen == 32
#define HELIX_SM_SP_REG 2u
#define HELIX_SM_FP_REG 8u
#else
#define HELIX_SM_SP_REG 0xFFFFu
#define HELIX_SM_FP_REG 0xFFFFu
#endif

// Strip AArch64 pointer authentication (PAC) and top-byte ignore (TBI) tag
// bits, or the bit that marks Thumb code on 32-bit ARM, from a return address
// before subtracting PIE slide or searching the stackmap table. No-op on other
// architectures.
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
#elif defined(__arm__)
    return addr & ~(uintptr_t)1u;
#else
    return addr;
#endif
}

// Find the stackmap record matching an exact callsite return IP. Threads can
// call this at the same time.
const HelixStackMapEntry *HelixStackMap_FindRecord(const HelixStackMap *map,
                                                   uintptr_t returnAddr);

// The locations of an entry from HelixStackMap_FindRecord.
static inline const HelixStackMapLocation *
HelixStackMap_Locations(const HelixStackMap *map,
                        const HelixStackMapEntry *entry) {
    return (entry->reserved & HELIX_SM_ENTRY_IN_PLACE) != 0
               ? (const HelixStackMapLocation *)(entry + 1)
               : &map->locations[entry->locOffset];
}

// Whether the function that `returnAddr` returns to saves the frame pointer of
// its caller at the top of the frame, which HELIX_SM_ENTRY_FP_AT_TOP stands
// for.
bool HelixStackMap_ReadsFpAtTop(const HelixStackMap *map,
                                const HelixStackMapEntry *entry,
                                uintptr_t returnAddr);

static inline bool HelixStackMap_HasFpAtTop(const HelixStackMap *map,
                                            const HelixStackMapEntry *entry,
                                            uintptr_t returnAddr) {
    return (entry->reserved & HELIX_SM_ENTRY_FP_AT_TOP) != 0 ||
           ((entry->reserved & HELIX_SM_ENTRY_USES_FP) != 0 &&
            HelixStackMap_ReadsFpAtTop(map, entry, returnAddr));
}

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

// Load the stack maps of the plugin, or else load and parse `.llvm_stackmaps`
// directly from `/proc/self/exe` (Linux ELF).
// Writes the dynamic PIE load bias (0 for `-no-pie`) to `*outSlide` if
// non-null. Caller owns `*outRawBuf` (if non-null) and should free it after
// destroy.
bool HelixStackMap_LoadFromSelfElf(HelixStackMap *map, uint8_t **outRawBuf,
                                   uintptr_t *outSlide);

#ifdef __cplusplus
}
#endif

#endif // HELIX_STACKMAP_H
