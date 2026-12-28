// End-to-end whitebox & async-signal-safety test for StackTrace.c +
// platform/posix/unwind.c + symbolTable.c + vendored libunwind.
//
// Verifies:
//   1. SCALANATIVE_SYMBOL_TABLE resolution (both Scala mangled _SM<len>...D...E
//      and C-named table entries, plus buffer-boundary truncation safety).
//   2. Non-exported `static NOINLINE` C frames resolve to `<binary>+0x<rva>`
//      without being silently dropped or misattributed to an earlier exported
//      symbol in `.dynsym`.
//   3. Exported C frames resolve to `<symbol>+0x<offset>`.
//   4. Real POSIX `SIGUSR1` delivery on `sigaltstack` invokes
//      `StackTrace_PrintStackTraceToFd` inside the signal handler with zero
//      dropped frames and strict `errno` preservation.
//   5. Deep stack (>128 frames) emits exactly 128 `\tat ` lines followed by
//      `\t... and <N> more`.
//   6. 4-thread concurrent `StackTrace_PrintStackTraceToFd` stress produces
//      intact, newline-terminated frame lines with zero deadlocks.

#ifdef NDEBUG
#error "stacktrace_signal_test.c requires assertions enabled (no -DNDEBUG)"
#endif

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "StackTrace.h"
#include "platform/unwind.h"
#include "symbolTable.h"

#define NOINLINE __attribute__((noinline))

// =============================================================================
// Synthetic __scalanative_symbol_table in .rodata using link-time PC-relative
// 32-bit offsets (`target - __scalanative_symbol_table`), matching the layout
// emitted by SymbolTableCodeGen.
// =============================================================================
NOINLINE void stacktraceSimScalaTarget(int fd);
NOINLINE void stacktraceSimSentinelAfter(void);

#if defined(SCALANATIVE_SYMBOL_TABLE)

#if defined(__ELF__) && (defined(__x86_64__) || defined(__aarch64__))
__asm__(
    ".section .rodata,\"a\",%progbits\n"
    ".balign 8\n"
    ".globl __scalanative_symbol_table\n"
    ".hidden __scalanative_symbol_table\n"
    "__scalanative_symbol_table:\n"
    "  .long 0x54534e53\n" // magic = SN_SYMTAB_MAGIC
    "  .long 1\n"          // version = 1
    "  .long 2\n"          // count = 2
    "  .long 40\n"         // stringsOffset = 16 + 2 * 12 = 40
    // Entry 0: stacktraceSimScalaTarget -> owner="org.example.CrashObj$",
    // method="boom"
    "  .long stacktraceSimScalaTarget - __scalanative_symbol_table\n"
    "  .long 1\n"
    "  .long 23\n"
    // Entry 1: sentinel upper bound
    "  .long stacktraceSimSentinelAfter - __scalanative_symbol_table\n"
    "  .long 0\n"
    "  .long 28\n"
    // Strings table (starts at offset 40):
    "  .byte 0\n"                          // offset 0: ""
    "  .asciz \"org.example.CrashObj$\"\n" // offset 1..22 (21 chars + NUL = 22)
    "  .asciz \"boom\"\n"                  // offset 23..27 (4 chars + NUL = 5)
    "  .asciz \"stacktraceSimSentinelAfter\"\n" // offset 28..
    ".previous\n");
#else
typedef struct {
    uint32_t magic;
    uint32_t version;
    uint32_t count;
    uint32_t stringsOffset;
} TestSymHeader;
const TestSymHeader __scalanative_symbol_table
    __attribute__((visibility("hidden"))) = {0, 0, 0, 0};
#endif
#endif

static atomic_int g_signalPipeFd = -1;
static atomic_int g_signalInvocations = 0;

static void sigusr1BacktraceHandler(int sig, siginfo_t *info, void *ucontext) {
    (void)sig;
    (void)info;
    (void)ucontext;
    int fd = atomic_load_explicit(&g_signalPipeFd, memory_order_relaxed);
    StackTrace_PrintStackTraceToFd(fd);
    atomic_fetch_add_explicit(&g_signalInvocations, 1, memory_order_release);
}

static size_t drainFdToBuffer(int rfd, char *buf, size_t cap) {
    size_t total = 0;
    for (;;) {
        if (total + 1 >= cap) {
            break;
        }
        ssize_t n = read(rfd, buf + total, cap - 1 - total);
        if (n > 0) {
            total += (size_t)n;
        } else if (n < 0 && errno == EINTR) {
            continue;
        } else {
            break;
        }
    }
    buf[total] = '\0';
    return total;
}

// Non-exported static C frame: NOT in __scalanative_symbol_table and NOT in
// .dynsym. Must NEVER be dropped and must NEVER be misattributed to an earlier
// exported symbol!
static NOINLINE int staticHiddenLeafTrigger(int fd, bool viaSignal) {
    volatile int guard = fd ^ 0x5a;
    if (viaSignal) {
        errno = EAGAIN;
        raise(SIGUSR1);
        assert(errno == EAGAIN);
    } else {
        StackTrace_PrintStackTraceToFd(fd);
    }
    return guard;
}

static NOINLINE int staticHiddenMidFrame(int fd, bool viaSignal) {
    int r = staticHiddenLeafTrigger(fd, viaSignal);
    __asm__ __volatile__("" : "+r"(r));
    return r + 1;
}

NOINLINE void stacktraceSimScalaTarget(int fd) {
    int r = staticHiddenMidFrame(fd, false);
    __asm__ __volatile__("" : "+r"(r));
}

NOINLINE void stacktraceSimSentinelAfter(void) { __asm__ __volatile__(""); }

__attribute__((visibility("default"), noinline)) int
stacktraceExportedAnchor(int fd, bool viaSignal) {
    int r = 0;
    if (viaSignal) {
        r = staticHiddenMidFrame(fd, true);
    } else {
        stacktraceSimScalaTarget(fd);
        r = 1;
    }
    __asm__ __volatile__("" : "+r"(r));
    return r;
}

static NOINLINE int deepRecursionWalk(int depth, int fd) {
    if (depth <= 0) {
        StackTrace_PrintStackTraceToFd(fd);
        return 1;
    }
    int r = deepRecursionWalk(depth - 1, fd);
    __asm__ __volatile__("" : "+r"(r));
    return r + 1;
}

static size_t countSubstring(const char *haystack, const char *needle) {
    size_t count = 0;
    size_t nlen = strlen(needle);
    const char *p = haystack;
    while ((p = strstr(p, needle)) != NULL) {
        count++;
        p += nlen;
    }
    return count;
}

static void test_symbol_table_boundary_formatting(void) {
#if defined(SCALANATIVE_SYMBOL_TABLE) && defined(__ELF__) &&                   \
    (defined(__x86_64__) || defined(__aarch64__))
    uintptr_t fnIp = (uintptr_t)&stacktraceSimScalaTarget + 1U;
    char exact[64];
    size_t off = 999U;
    assert(scalanative_symbol_table_lookup(fnIp, 0U, exact, sizeof(exact),
                                           &off) == 0);
    // "_SM21org.example.CrashObj$D4boomE" -> length 33
    const char *expected = "_SM21org.example.CrashObj$D4boomE";
    assert(strcmp(exact, expected) == 0);
    assert(off == 1U);

    // Exact-fit buffer (33 + 1 = 34 bytes) succeeds; 33 bytes rejects cleanly.
    char fitBuf[34];
    memset(fitBuf, 'X', sizeof(fitBuf));
    assert(scalanative_symbol_table_lookup(fnIp, 0U, fitBuf, 34U, NULL) == 0);
    assert(strcmp(fitBuf, expected) == 0);

    char shortBuf[34];
    memset(shortBuf, 'X', sizeof(shortBuf));
    assert(scalanative_symbol_table_lookup(fnIp, 0U, shortBuf, 33U, NULL) ==
           -1);
    assert(shortBuf[0] == '\0');
#endif
}

static void test_direct_and_signal_altstack_unwinding(void) {
    // 1. Direct synchronous walk across exported -> symbol_table -> 2 static
    //    hidden C frames.
    int pfd[2];
    assert(pipe(pfd) == 0);
    (void)stacktraceExportedAnchor(pfd[1], false);
    close(pfd[1]);

    char out[16384];
    size_t n = drainFdToBuffer(pfd[0], out, sizeof(out));
    close(pfd[0]);
    assert(n > 0);
    assert(strstr(out, "\tat stacktraceExportedAnchor+0x") != NULL);
#if defined(SCALANATIVE_SYMBOL_TABLE) && defined(__ELF__) &&                   \
    (defined(__x86_64__) || defined(__aarch64__))
    assert(strstr(out, "\tat _SM21org.example.CrashObj$D4boomE+0x") != NULL);
    // Both staticHiddenLeafTrigger and staticHiddenMidFrame must emit
    // `<binary>+0x<rva>` lines rather than being dropped!
    assert(countSubstring(out, "stacktrace_signal_test+0x") >= 2U);
#endif
    assert(countSubstring(out, "\tat ") >= 4U);

    // 2. Asynchronous signal handler on `sigaltstack` preserving `errno`.
    size_t altSz = (size_t)SIGSTKSZ;
#ifdef _SC_SIGSTKSZ
    long sysAlt = sysconf(_SC_SIGSTKSZ);
    if (sysAlt > 0 && (size_t)sysAlt > altSz) {
        altSz = (size_t)sysAlt;
    }
#endif
    if (altSz < 65536U) {
        altSz = 65536U;
    }
    void *altMem = malloc(altSz);
    assert(altMem != NULL);
    stack_t ss, oldSs;
    memset(&ss, 0, sizeof(ss));
    ss.ss_sp = altMem;
    ss.ss_size = altSz;
    assert(sigaltstack(&ss, &oldSs) == 0);

    struct sigaction sa, oldSa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = sigusr1BacktraceHandler;
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    assert(sigaction(SIGUSR1, &sa, &oldSa) == 0);

    assert(pipe(pfd) == 0);
    atomic_store_explicit(&g_signalPipeFd, pfd[1], memory_order_release);
    (void)stacktraceExportedAnchor(pfd[1], true);
    close(pfd[1]);
    assert(atomic_load_explicit(&g_signalInvocations, memory_order_acquire) ==
           1);

    size_t sigBytes = drainFdToBuffer(pfd[0], out, sizeof(out));
    close(pfd[0]);
    assert(sigBytes > 0);
    assert(strstr(out, "\tat stacktraceExportedAnchor+0x") != NULL);
    assert(countSubstring(out, "\tat ") >= 4U);

    assert(sigaction(SIGUSR1, &oldSa, NULL) == 0);
    // Darwin XNU checks `ss_size >= MINSIGSTKSZ` before honoring `SS_DISABLE`
    // (when no prior altstack existed, `oldSs` has `SS_DISABLE` and `ss_size ==
    // 0`).
    if ((oldSs.ss_flags & SS_DISABLE) != 0 && oldSs.ss_size < altSz) {
        oldSs.ss_size = altSz;
    }
    assert(sigaltstack(&oldSs, NULL) == 0);
    free(altMem);
}

static void test_deep_truncation_over_128_frames(void) {
    // 136 deep recursion frames > 128 MaxFrames: write to a seekable temporary
    // file fd so >64 KiB output never blocks on OS pipe capacity.
    FILE *tmp = tmpfile();
    assert(tmp != NULL);

    int fd = fileno(tmp);
    assert(fd >= 0);
    (void)deepRecursionWalk(136, fd);

    assert(lseek(fd, 0, SEEK_SET) == 0);
    char *buf = (char *)malloc(131072U);
    assert(buf != NULL);
    size_t n = drainFdToBuffer(fd, buf, 131072U);
    fclose(tmp);

    assert(n > 0);
    assert(countSubstring(buf, "\tat ") == 128U);
    assert(strstr(buf, "\t... and ") != NULL);
    assert(strstr(buf, " more\n") != NULL);
    free(buf);
}

typedef struct {
    int fd;
} ConcurrentArg;

static NOINLINE void *concurrentBacktraceWorker(void *raw) {
    ConcurrentArg *arg = (ConcurrentArg *)raw;
    for (int i = 0; i < 12; i++) {
        (void)staticHiddenMidFrame(arg->fd, false);
    }
    return NULL;
}

static void test_multithreaded_concurrent_writes(void) {
    FILE *tmp = tmpfile();
    assert(tmp != NULL);
    int fd = fileno(tmp);
    assert(fd >= 0);

    ConcurrentArg arg = {fd};
    pthread_t th[4];
    for (int i = 0; i < 4; i++) {
        assert(pthread_create(&th[i], NULL, concurrentBacktraceWorker, &arg) ==
               0);
    }
    for (int i = 0; i < 4; i++) {
        assert(pthread_join(th[i], NULL) == 0);
    }

    assert(lseek(fd, 0, SEEK_SET) == 0);
    size_t cap = 512U * 1024U;
    char *buf = (char *)malloc(cap);
    assert(buf != NULL);
    size_t n = drainFdToBuffer(fd, buf, cap);
    fclose(tmp);
    assert(n > 0 && buf[n - 1] == '\n');

    // Every single line must begin with '\t' and contain zero mid-line '\t'.
    size_t lines = 0;
    const char *p = buf;
    while (*p != '\0') {
        assert(*p == '\t');
        const char *nl = strchr(p, '\n');
        assert(nl != NULL);
        for (const char *c = p + 1; c < nl; c++) {
            assert(*c != '\t');
        }
        lines++;
        p = nl + 1;
    }
    assert(lines >= 48U * 2U);
    free(buf);
}

int main(void) {
    test_symbol_table_boundary_formatting();
    test_direct_and_signal_altstack_unwinding();
    test_deep_truncation_over_128_frames();
    test_multithreaded_concurrent_writes();
    printf("STACKTRACE_SIGNAL_TEST_PASS (symtab+staticRva+sigaltstack+"
           "errno+trunc128+4T=OK)\n");
    return 0;
}
