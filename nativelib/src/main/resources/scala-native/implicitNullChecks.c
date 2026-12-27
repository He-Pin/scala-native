#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif

#include "implicitNullChecks.h"

#include <string.h>

enum {
    FAULT_MAP_VERSION = 1,
    MODULE_HEADER_SIZE = 8,
    FUNCTION_HEADER_SIZE = 16,
    FAULT_SIZE = 12
};

static uint32_t readU32(const uint8_t *p) {
    uint32_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

static uint64_t readU64(const uint8_t *p) {
    uint64_t v;
    memcpy(&v, p, sizeof(v));
    return v;
}

/* The linker appends the map of each module to the one before:
 *   u8 version, u8[3] reserved, u32 functions
 *   for each function: u64 address, u32 faults, u32 reserved
 *     for each fault: u32 kind, u32 offset of the access, u32 offset of the
 *     code to continue at
 * Nothing in it is aligned. */
uintptr_t scalanative_ImplicitNullChecks_find(const uint8_t *maps, size_t size,
                                              uintptr_t pc) {
    size_t at = 0;
    while (maps != NULL && size - at >= MODULE_HEADER_SIZE) {
        if (maps[at] != FAULT_MAP_VERSION) {
            if (maps[at] != 0)
                return 0; // a layout this code does not know
            at++;         // padding between two modules
            continue;
        }
        uint32_t functions = readU32(maps + at + 4);
        at += MODULE_HEADER_SIZE;
        for (uint32_t f = 0; f < functions; f++) {
            if (size - at < FUNCTION_HEADER_SIZE)
                return 0;
            uint64_t start = readU64(maps + at);
            uint32_t faults = readU32(maps + at + 8);
            at += FUNCTION_HEADER_SIZE;
            if ((size - at) / FAULT_SIZE < faults)
                return 0;
            if (pc >= start && pc - start <= UINT32_MAX) {
                uint32_t offset = (uint32_t)(pc - start);
                for (uint32_t i = 0; i < faults; i++) {
                    const uint8_t *fault = maps + at + (size_t)i * FAULT_SIZE;
                    if (readU32(fault + 4) == offset)
                        return (uintptr_t)(start + readU32(fault + 8));
                }
            }
            at += (size_t)faults * FAULT_SIZE;
        }
    }
    return 0;
}

#ifdef SN_HAS_IMPLICIT_NULL_CHECKS

#include <stdatomic.h>
#ifdef __linux__
// On Darwin <signal.h> declares ucontext_t, and this header is deprecated.
#include <ucontext.h>
#endif

#ifdef __APPLE__
static const uint8_t *faultMaps;
static size_t faultMapsSize;

static uintptr_t searchFaultMaps(uintptr_t pc) {
    return scalanative_ImplicitNullChecks_find(faultMaps, faultMapsSize, pc);
}
#else
/* The name of the section with the fault maps is not a C identifier, so no
 * linker symbols tell where it is. HelixImplicitNull.h has each module say it,
 * in a section that has them. */
typedef struct {
    int64_t distance; // from this field to the fault maps of the module
    uint64_t size;
} ModuleFaultMaps;

extern const ModuleFaultMaps __start_scalanative_faultmaps[]
    __attribute__((weak, visibility("hidden")));
extern const ModuleFaultMaps __stop_scalanative_faultmaps[]
    __attribute__((weak, visibility("hidden")));

static uintptr_t searchFaultMaps(uintptr_t pc) {
    for (const ModuleFaultMaps *module = __start_scalanative_faultmaps;
         module < __stop_scalanative_faultmaps; module++) {
        const uint8_t *maps =
            (const uint8_t *)((uintptr_t)module + (uintptr_t)module->distance);
        uintptr_t target =
            scalanative_ImplicitNullChecks_find(maps, (size_t)module->size, pc);
        if (target != 0)
            return target;
    }
    return 0;
}
#endif

/* The access that a null reference faults on is at most a page away from
 * address 0, on either side: LLVM keeps the test of accesses further out. */
#define MAX_NULL_OFFSET 4096

/* Programs that throw many of these exceptions fault at few places. An entry
 * holds the faulting pc and the pc to continue at, both as the distance from
 * this function, which other code of the program is less than 2 GB away from.
 */
#define CACHE_SIZE 256
static _Atomic uint64_t cache[CACHE_SIZE];

static uintptr_t continuationOf(uintptr_t pc) {
    const uintptr_t base = (uintptr_t)&scalanative_ImplicitNullChecks_find;
    const uint32_t key = (uint32_t)(pc - base);
    const bool isNear = (uintptr_t)(intptr_t)(int32_t)key == pc - base;
    _Atomic uint64_t *entry = &cache[((pc >> 2) ^ (pc >> 10)) % CACHE_SIZE];
    uint64_t cached = atomic_load_explicit(entry, memory_order_relaxed);
    if (cached != 0 && (uint32_t)(cached >> 32) == key && isNear)
        return base + (uintptr_t)(intptr_t)(int32_t)(uint32_t)cached;
    uintptr_t target = searchFaultMaps(pc);
    uint32_t value = (uint32_t)(target - base);
    if (target != 0 && isNear &&
        (uintptr_t)(intptr_t)(int32_t)value == target - base)
        atomic_store_explicit(entry, ((uint64_t)key << 32) | value,
                              memory_order_relaxed);
    return target;
}

static bool isAccessNearNull(const siginfo_t *info) {
#ifdef __linux__
    // Others have no address: x86 reports one that is not canonical as 0.
    if (info->si_code != SEGV_MAPERR && info->si_code != SEGV_ACCERR)
        return false;
#else
    if (info->si_code <= 0)
        return false; // sent by a process
#endif
    uintptr_t address = (uintptr_t)info->si_addr;
    return address < MAX_NULL_OFFSET ||
           address >= (uintptr_t)0 - MAX_NULL_OFFSET;
}

bool scalanative_ImplicitNullChecks_handle(const siginfo_t *info,
                                           void *context) {
    if (info == NULL || context == NULL || !isAccessNearNull(info))
        return false;
    ucontext_t *uc = (ucontext_t *)context;
#if defined(__linux__) && defined(__x86_64__)
    uintptr_t pc = (uintptr_t)uc->uc_mcontext.gregs[REG_RIP];
#elif defined(__linux__)
    uintptr_t pc = (uintptr_t)uc->uc_mcontext.pc;
#elif defined(__x86_64__)
    uintptr_t pc = (uintptr_t)uc->uc_mcontext->__ss.__rip;
#else
    uintptr_t pc = (uintptr_t)uc->uc_mcontext->__ss.__pc;
#endif
    uintptr_t target = continuationOf(pc);
    if (target == 0)
        return false;
#if defined(__linux__) && defined(__x86_64__)
    uc->uc_mcontext.gregs[REG_RIP] = (greg_t)target;
#elif defined(__linux__)
    uc->uc_mcontext.pc = target;
#elif defined(__x86_64__)
    uc->uc_mcontext->__ss.__rip = target;
#else
    uc->uc_mcontext->__ss.__pc = target;
#endif
    return true;
}

#ifdef __APPLE__
#include <mach-o/dyld.h>
#include <mach-o/getsect.h>

void scalanative_ImplicitNullChecks_init(void) {
    const struct mach_header *header = _dyld_get_image_header(0);
    unsigned long size = 0;
    if (header == NULL)
        return;
    faultMaps = getsectiondata((const struct mach_header_64 *)header,
                               "__LLVM_FAULTMAPS", "__llvm_faultmaps", &size);
    faultMapsSize = (size_t)size;
}
#endif // __APPLE__

#endif // SN_HAS_IMPLICIT_NULL_CHECKS
