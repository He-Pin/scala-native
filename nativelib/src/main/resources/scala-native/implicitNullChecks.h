#ifndef SN_IMPLICIT_NULL_CHECKS_H
#define SN_IMPLICIT_NULL_CHECKS_H

/* Null checks without instructions.
 *
 * With SCALANATIVE_IMPLICIT_NULL_CHECKS the compiler leaves out the null test
 * of an access that faults by itself when the reference is null, and lists the
 * access in the `.llvm_faultmaps` section together with the code that throws
 * the NullPointerException
 * (https://llvm.org/docs/FaultMaps.html). The signal handler continues there.
 *
 * So the program needs the SIGSEGV handler of the runtime, like for stack
 * overflows: with SIGSEGV blocked, or after native code has replaced the
 * handler, such an access ends the program. GC_HELIX_IMPLICIT_NULL_CHECKS=0
 * at build time keeps all tests.
 */

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#if defined(SCALANATIVE_IMPLICIT_NULL_CHECKS) && !defined(_WIN32) &&           \
    (defined(__x86_64__) || defined(__aarch64__)) &&                           \
    (defined(__linux__) || defined(__APPLE__))
#define SN_HAS_IMPLICIT_NULL_CHECKS 1
#endif

/* The address that a thread that faulted at `pc` continues at, or 0 when `pc`
 * is not listed in the fault maps [maps, maps + size). Async-signal-safe. */
uintptr_t scalanative_ImplicitNullChecks_find(const uint8_t *maps, size_t size,
                                              uintptr_t pc);

#ifdef SN_HAS_IMPLICIT_NULL_CHECKS
#include <signal.h>

#ifdef __APPLE__
/* Locates the fault maps of the program. Called once, before any Scala code
 * that can fault. */
void scalanative_ImplicitNullChecks_init(void);
#else // the linker does
#define scalanative_ImplicitNullChecks_init() ((void)0)
#endif

/* When the signal is the fault of a null check without instructions, lets the
 * interrupted thread continue where the exception is thrown and returns true.
 * Async-signal-safe. */
bool scalanative_ImplicitNullChecks_handle(const siginfo_t *info,
                                           void *context);
#else
#define scalanative_ImplicitNullChecks_init() ((void)0)
#define scalanative_ImplicitNullChecks_handle(info, context) (false)
#endif

#endif // SN_IMPLICIT_NULL_CHECKS_H
