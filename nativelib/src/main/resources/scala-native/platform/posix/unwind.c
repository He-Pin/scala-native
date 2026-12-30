// Unwind implementation used only on Posix compliant systems
#if defined(__unix__) || defined(__unix) || defined(unix) ||                   \
    (defined(__APPLE__) && defined(__MACH__))

// _GNU_SOURCE needed for dladdr/Dl_info on Linux (must be before any includes)
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#include "../unwind.h"
#include "libunwind/libunwind.h"
#include <dlfcn.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <string.h>

#include "symbolTable.h"

// Set in nativelib's scala-native.properties. Without it libunwind gives up on
// a frame with a signed return address instead of authenticating it, which
// results in unw_context_t and unw_cursor_t having a different size here than
// in libunwind.
#if !defined(_LIBUNWIND_IS_NATIVE_ONLY)
#error "_LIBUNWIND_IS_NATIVE_ONLY must be defined, see scala-native.properties"
#endif

#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(SCALANATIVE_GC_HELIX)
extern void scalanative_helix_on_stack_switch(void);
#endif

int scalanative_unwind_get_context(void *context) {
#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(SCALANATIVE_GC_HELIX)
    // A return address on the stack may be that of a trap
    scalanative_helix_on_stack_switch();
#endif
    return unw_getcontext((unw_context_t *)context);
}

int scalanative_unwind_init_local(void *cursor, void *context) {
    return unw_init_local((unw_cursor_t *)cursor, (unw_context_t *)context);
}

int scalanative_unwind_step(void *cursor) {
#if defined(SCALANATIVE_HELIX_STATEPOINT) && defined(SCALANATIVE_GC_HELIX)
    // The caller may allocate between two steps, so there can be new traps
    scalanative_helix_on_stack_switch();
#endif
    return unw_step((unw_cursor_t *)cursor);
}

int scalanative_unwind_get_proc_name(void *cursor, char *buffer, size_t length,
                                     void *offset) {
    return unw_get_proc_name((unw_cursor_t *)cursor, buffer, length,
                             (unw_word_t *)offset);
}

static inline uintptr_t stripPointerAuthentication(uintptr_t pc) {
#if defined(__aarch64__)
    // xpaclri is a hint instruction: no-op on cores without pointer auth.
    register uintptr_t x30 __asm__("x30") = pc;
    __asm__("hint #7" : "+r"(x30));
    return x30;
#else
    return pc;
#endif
}

int scalanative_unwind_get_reg(void *cursor, int regnum, size_t *valp) {
    int res = unw_get_reg((unw_cursor_t *)cursor, regnum, (unw_word_t *)valp);
#if defined(__aarch64__)
    if (res == 0 && regnum == UNW_REG_IP && valp != NULL) {
        *valp = (size_t)stripPointerAuthentication((uintptr_t)(*valp));
    }
#endif
    return res;
}

#if defined(__NetBSD__)
// __start in crt0 leaves the return address of ___start, the caller of main,
// unset. It holds what the dynamic linker left on the stack, often an address
// in its own image, where a stack walk would continue. ___start never returns:
// clear the slot to end the stack there.
void scalanative_unwind_end_main_stack(char **argv) {
#if defined(__x86_64__)
    // The kernel puts argc below argv, __start aligns the stack below it
    uintptr_t entryStack = (uintptr_t)(argv - 1) & ~(uintptr_t)15;
    ((volatile uintptr_t *)entryStack)[-1] = 0;
#endif
}
#endif

int scalanative_unw_reg_ip() { return UNW_REG_IP; }

size_t scalanative_unwind_sizeof_context() { return sizeof(unw_context_t); }
size_t scalanative_unwind_sizeof_cursor() { return sizeof(unw_cursor_t); }

static int dladdrName(const Dl_info *info, size_t ip, char *buffer,
                      size_t length, size_t *offset) {
    if (info->dli_sname == NULL) {
        buffer[0] = '\0';
        return UNW_ENOINFO;
    }
    size_t name_len = strlen(info->dli_sname);
    if (name_len >= length) {
        // Name truncated
        memcpy(buffer, info->dli_sname, length - 1);
        buffer[length - 1] = '\0';
    } else {
        memcpy(buffer, info->dli_sname, name_len + 1);
    }
    if (offset != NULL) {
        size_t saddr = (size_t)info->dli_saddr;
        *offset = (ip >= saddr) ? (ip - saddr) : 0;
    }
    return 0;
}

#if defined(SCALANATIVE_SYMBOL_TABLE)
// Start of ip's function from its unwind info, 0 if unknown
static uintptr_t functionStart(size_t ip) {
    unw_context_t context;
    unw_cursor_t cursor;
    unw_proc_info_t info;
    if (ip == 0 || unw_getcontext(&context) != 0 ||
        unw_init_local(&cursor, &context) != 0) {
        return 0;
    }
    // Return addresses may point past the end of a call's function
    unw_word_t pc = (unw_word_t)(ip - 1);
    if (unw_set_reg(&cursor, UNW_REG_IP, pc) != 0 ||
        unw_get_proc_info(&cursor, &info) != 0 || info.start_ip > pc ||
        pc >= info.end_ip) {
        return 0;
    }
    return (uintptr_t)info.start_ip;
}

// Load address of our own image
static void *ownImageBase(void) {
    static _Atomic(void *) base = NULL;
    void *result = atomic_load_explicit(&base, memory_order_relaxed);
    if (result == NULL) {
        Dl_info self;
        if (dladdr((void *)&ownImageBase, &self) != 0) {
            result = self.dli_fbase;
            atomic_store_explicit(&base, result, memory_order_relaxed);
        }
    }
    return result;
}

// Mangled names are not exported, so the nearest dladdr symbol may belong to
// another function: trust it only past ip's function start or in other images.
// Our own exports without unwind info (e.g. assembly) get a module offset.
static bool dladdrTrusted(const Dl_info *info, uintptr_t start) {
    if (info->dli_sname == NULL) {
        return false;
    }
    if (start != 0) {
        return ((uintptr_t)info->dli_saddr & ~SCALANATIVE_THUMB_BIT) >= start;
    }
    return info->dli_fbase != ownImageBase();
}

// Without ip's function start, the table names the nearest Scala method below
// ip, an exported function between them is closer
static bool exportedCloser(const Dl_info *info, size_t ip, size_t tableOffset) {
    return info->dli_sname != NULL && tableOffset <= ip &&
           ((uintptr_t)info->dli_saddr & ~SCALANATIVE_THUMB_BIT) >
               ip - tableOffset;
}

// Names ip as <file>+0x<offset> without stdio/snprintf (async-signal-safe).
static int moduleOffsetName(const Dl_info *info, size_t ip, char *buffer,
                            size_t length, size_t *offset) {
    if (length == 0) {
        return UNW_EINVAL;
    }
    buffer[0] = '\0';
    if (info->dli_fname == NULL || info->dli_fbase == NULL ||
        ip < (size_t)(uintptr_t)info->dli_fbase) {
        return UNW_ENOINFO;
    }
    const char *name = strrchr(info->dli_fname, '/');
    name = name != NULL ? name + 1 : info->dli_fname;
    size_t nameLen = strlen(name);
    size_t rva = ip - (size_t)(uintptr_t)info->dli_fbase;
    static const char kHex[16] = {'0', '1', '2', '3', '4', '5', '6', '7',
                                  '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'};
    char hexDigits[sizeof(size_t) * 2];
    size_t hexLen = 0;
    do {
        hexDigits[sizeof(hexDigits) - 1 - hexLen] = kHex[rva & 0xFU];
        rva >>= 4;
        hexLen++;
    } while (rva != 0);

    if (nameLen >= length || 3 + hexLen >= length - nameLen) {
        buffer[0] = '\0';
        return UNW_ENOINFO;
    }
    memcpy(buffer, name, nameLen);
    memcpy(buffer + nameLen, "+0x", 3);
    memcpy(buffer + nameLen + 3, hexDigits + (sizeof(hexDigits) - hexLen),
           hexLen);
    buffer[nameLen + 3 + hexLen] = '\0';
    if (offset != NULL) {
        *offset = 0;
    }
    return 0;
}
#endif // SCALANATIVE_SYMBOL_TABLE

// Look up procedure name by instruction pointer address.
// This works without needing the cursor to be at the correct stack frame.
// Returns 0 on success, negative value on error.
int scalanative_unwind_get_proc_name_by_ip(size_t ip, char *buffer,
                                           size_t length, size_t *offset) {
    if (buffer == NULL || length == 0) {
        return UNW_EINVAL;
    }
    ip = (size_t)stripPointerAuthentication((uintptr_t)ip);
    // Return addresses after tail/noreturn calls may sit at the next symbol's
    // entry point; probe `dladdr` at `ip - 1` (clearing Thumb LSB on 32-bit
    // ARM) so we resolve the calling function rather than its neighbor.
    uintptr_t lookupIp = (uintptr_t)ip & ~SCALANATIVE_THUMB_BIT;
    if (lookupIp > 0) {
        lookupIp -= 1;
    }
#if defined(SCALANATIVE_SYMBOL_TABLE)
    uintptr_t start = functionStart(ip);
    size_t tableOffset = 0;
    bool inTable = scalanative_symbol_table_lookup((uintptr_t)ip, start, buffer,
                                                   length, &tableOffset) == 0;
#endif
    Dl_info info;
    bool found = false;
#if defined(SCALANATIVE_SYMBOL_TABLE)
    if (inTable && start == 0) {
        found = dladdr((void *)lookupIp, &info) != 0;
    }
    if (inTable &&
        (start != 0 || !found || !exportedCloser(&info, ip, tableOffset))) {
        if (offset != NULL) {
            *offset = tableOffset;
        }
        return 0;
    }
#endif
    if (!found && dladdr((void *)lookupIp, &info) == 0) {
        buffer[0] = '\0';
        return UNW_ENOINFO;
    }
#if defined(SCALANATIVE_SYMBOL_TABLE)
    // A closer exported function than the table's guess is trusted
    if (!inTable && !dladdrTrusted(&info, start)) {
        return moduleOffsetName(&info, ip, buffer, length, offset);
    }
#endif
    return dladdrName(&info, ip, buffer, length, offset);
}

#endif // Unix or Mac OS
