#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <io.h>
#else
#include <errno.h>
#include <unistd.h>
#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
#if defined(__APPLE__) || defined(__FreeBSD__)
#include <pthread.h>
#endif
#ifdef __FreeBSD__
#include <pthread_np.h>
#endif
#ifdef __linux__
#include <sys/syscall.h>
#endif
#ifdef __NetBSD__
#include <lwp.h>
#endif
#endif
#endif

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "StackTrace.h"
#include "platform/unwind.h"

#define MAX_ALIGNED_SLOTS(size)                                                \
    (((size) + sizeof(max_align_t) - 1) / sizeof(max_align_t))

// Matches StackTrace.scala Context.SymbolMaxLength so long mangled Scala names
// in SCALANATIVE_SYMBOL_TABLE are not truncated or dropped.
#define SN_STACKTRACE_SYM_CAP 512
#define SN_STACKTRACE_MAX_FRAMES 128
#define SN_STACKTRACE_MAX_STEPS 4096
// Bounded spin (~10-25 ms) serializes concurrent dladdr/unwind walks while
// guaranteeing progress if another faulting thread dies mid-backtrace.
#define SN_STACKTRACE_SPIN_LIMIT 2000000U

_Static_assert(ATOMIC_POINTER_LOCK_FREE == 2,
               "g_stackTraceOwner must be hardware lock-free");

// Non-zero owner tag identifying the thread currently formatting a backtrace.
// Prevents same-thread signal reentrancy loops and serializes concurrent crash
// output without pthread_mutex_lock (which deadlocks on signal re-entry or if a
// faulting thread terminates mid-print).
static _Atomic(uintptr_t) g_stackTraceOwner = 0U;

static inline void stackTraceCpuPause(void) {
#if defined(__x86_64__) || defined(__i386__)
    __builtin_ia32_pause();
#elif defined(__aarch64__) || defined(__arm__)
    __asm__ __volatile__("yield" ::: "memory");
#else
    atomic_signal_fence(memory_order_seq_cst);
#endif
}

static uintptr_t stackTraceCallerTag(void) {
#if !defined(SCALANATIVE_MULTITHREADING_ENABLED)
    uintptr_t tag = 1U;
#elif defined(_WIN32)
    uintptr_t tag = (uintptr_t)GetCurrentThreadId();
#elif defined(__linux__)
    uintptr_t tag = (uintptr_t)syscall(SYS_gettid);
#elif defined(__APPLE__)
#if UINTPTR_MAX >= UINT64_MAX
    uint64_t id = 0;
    pthread_threadid_np(NULL, &id);
    uintptr_t tag = (uintptr_t)id;
#else
    uintptr_t tag = (uintptr_t)pthread_mach_thread_np(pthread_self());
#endif
#elif defined(__FreeBSD__)
    uintptr_t tag = (uintptr_t)pthread_getthreadid_np();
#elif defined(__NetBSD__)
    uintptr_t tag = (uintptr_t)_lwp_self();
#elif defined(__OpenBSD__)
    uintptr_t tag = (uintptr_t)getthrid();
#else
    uintptr_t tag = 1U;
#endif
    return tag != 0U ? tag : 1U;
}

static void stackTraceWriteAll(int fd, const char *buf, size_t len) {
    if (fd < 0 || len == 0) {
        return;
    }
#ifdef _WIN32
    if (fd == 2) {
        HANDLE errHandle = GetStdHandle(STD_ERROR_HANDLE);
        if (errHandle != NULL && errHandle != INVALID_HANDLE_VALUE) {
            DWORD written = 0;
            (void)WriteFile(errHandle, buf, (DWORD)len, &written, NULL);
            return;
        }
    }
    (void)_write(fd, buf, (unsigned int)len);
#else
    size_t off = 0;
    while (off < len) {
        ssize_t n = write(fd, buf + off, len - off);
        if (n > 0) {
            off += (size_t)n;
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            break;
        }
    }
#endif
}

static size_t stackTraceAppendBytes(char *buf, size_t cap, size_t pos,
                                    const char *src, size_t len) {
    if (pos >= cap || len == 0) {
        return pos;
    }
    size_t avail = cap - pos;
    size_t copyLen = len < avail ? len : avail;
    memcpy(buf + pos, src, copyLen);
    return pos + copyLen;
}

static size_t stackTraceAppendStr(char *buf, size_t cap, size_t pos,
                                  const char *str) {
    return stackTraceAppendBytes(buf, cap, pos, str, strlen(str));
}

static size_t stackTraceAppendHex(char *buf, size_t cap, size_t pos,
                                  uintptr_t value) {
    static const char kHex[16] = {'0', '1', '2', '3', '4', '5', '6', '7',
                                  '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'};
    char digits[sizeof(uintptr_t) * 2];
    size_t n = 0;
    do {
        digits[sizeof(digits) - 1 - n] = kHex[value & 0xFU];
        value >>= 4;
        n++;
    } while (value != 0);
    return stackTraceAppendBytes(buf, cap, pos, digits + (sizeof(digits) - n),
                                 n);
}

static size_t stackTraceAppendDec(char *buf, size_t cap, size_t pos,
                                  size_t value) {
    char digits[24];
    size_t n = 0;
    do {
        digits[sizeof(digits) - 1 - n] = (char)('0' + (value % 10));
        value /= 10;
        n++;
    } while (value != 0 && n < sizeof(digits));
    return stackTraceAppendBytes(buf, cap, pos, digits + (sizeof(digits) - n),
                                 n);
}

/* Callers are fatal-error paths, mostly signal handlers followed by _exit.
 * Format on the stack and write directly via write(2) without mutex_lock,
 * malloc, or stdio: the fault may have interrupted malloc or stderr's lock. */
void StackTrace_PrintStackTraceToFd(int fd) {
    if (fd < 0) {
        return;
    }
#ifndef _WIN32
    int savedErrno = errno;
#endif
    uintptr_t selfTag = stackTraceCallerTag();
    if (atomic_load_explicit(&g_stackTraceOwner, memory_order_acquire) ==
        selfTag) {
        // Same-thread nested signal while unwinding: bail out immediately
        // instead of deadlocking or faulting recursively.
#ifndef _WIN32
        errno = savedErrno;
#endif
        return;
    }

    bool acquired = false;
    for (uint32_t spin = 0U; spin < SN_STACKTRACE_SPIN_LIMIT; spin++) {
        uintptr_t cur =
            atomic_load_explicit(&g_stackTraceOwner, memory_order_relaxed);
        if (cur == selfTag) {
#ifndef _WIN32
            errno = savedErrno;
#endif
            return;
        }
        if (cur == 0U && atomic_compare_exchange_weak_explicit(
                             &g_stackTraceOwner, &cur, selfTag,
                             memory_order_acquire, memory_order_relaxed)) {
            acquired = true;
            break;
        }
        stackTraceCpuPause();
    }

    max_align_t cursor[MAX_ALIGNED_SLOTS(scalanative_unwind_sizeof_cursor())];
    max_align_t context[MAX_ALIGNED_SLOTS(scalanative_unwind_sizeof_context())];
    if (scalanative_unwind_get_context(context) == 0 &&
        scalanative_unwind_init_local(cursor, context) == 0) {
        int frames = 0;
        while (frames < SN_STACKTRACE_MAX_STEPS &&
               scalanative_unwind_step(cursor) > 0) {
            size_t offset = 0;
            size_t pc = 0;
            if (scalanative_unwind_get_reg(cursor, scalanative_unw_reg_ip(),
                                           &pc) != 0 ||
                pc == 0) {
                break;
            }
            frames++;
            if (frames <= SN_STACKTRACE_MAX_FRAMES) {
                char sym[SN_STACKTRACE_SYM_CAP];
                sym[0] = '\0';
                int rc = scalanative_unwind_get_proc_name_by_ip(
                    pc, sym, sizeof(sym), &offset);
                if (rc != 0 || sym[0] == '\0') {
                    offset = 0;
                    rc = scalanative_unwind_get_proc_name(cursor, sym,
                                                          sizeof(sym), &offset);
                }

                char line[SN_STACKTRACE_SYM_CAP + 64];
                size_t pos = 0;
                pos =
                    stackTraceAppendBytes(line, sizeof(line), pos, "\tat ", 4);
                if (rc == 0 && sym[0] != '\0') {
                    sym[sizeof(sym) - 1] = '\0';
                    pos = stackTraceAppendStr(line, sizeof(line), pos, sym);
                    if (offset != 0) {
                        pos = stackTraceAppendBytes(line, sizeof(line), pos,
                                                    "+0x", 3);
                        pos = stackTraceAppendHex(line, sizeof(line), pos,
                                                  (uintptr_t)offset);
                    }
                } else {
                    pos =
                        stackTraceAppendBytes(line, sizeof(line), pos, "0x", 2);
                    pos = stackTraceAppendHex(line, sizeof(line), pos,
                                              (uintptr_t)pc);
                }
                pos = stackTraceAppendBytes(line, sizeof(line), pos, "\n", 1);
                stackTraceWriteAll(fd, line, pos);
            }
        }
        if (frames > SN_STACKTRACE_MAX_FRAMES) {
            char tail[96];
            size_t pos = 0;
            pos =
                stackTraceAppendBytes(tail, sizeof(tail), pos, "\t... and ", 9);
            pos = stackTraceAppendDec(
                tail, sizeof(tail), pos,
                (size_t)(frames - SN_STACKTRACE_MAX_FRAMES));
            if (frames >= SN_STACKTRACE_MAX_STEPS) {
                pos = stackTraceAppendBytes(tail, sizeof(tail), pos, "+", 1);
            }
            pos = stackTraceAppendBytes(tail, sizeof(tail), pos, " more\n", 6);
            stackTraceWriteAll(fd, tail, pos);
        }
    }

    if (acquired) {
        uintptr_t expected = selfTag;
        (void)atomic_compare_exchange_strong_explicit(
            &g_stackTraceOwner, &expected, 0U, memory_order_release,
            memory_order_relaxed);
    }
#ifndef _WIN32
    errno = savedErrno;
#endif
}

void StackTrace_PrintStackTrace(void) {
#ifdef _WIN32
    StackTrace_PrintStackTraceToFd(2);
#else
    StackTrace_PrintStackTraceToFd(STDERR_FILENO);
#endif
}
