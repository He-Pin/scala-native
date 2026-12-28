#ifndef HELIX_CACHE_LINE_H
#define HELIX_CACHE_LINE_H

#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)

#include <stddef.h>

// Hardware coherence / destructive-interference cache-line isolation size.
// Selected per target CPU architecture (overridable via
// `-DHELIX_CACHE_LINE_SIZE=<pow2>` for specialized microarchitectures such as
// 128B ThunderX or 256B A64FX):
//   - 256B: IBM z/Architecture (`s390x` / `s390`)
//   - 128B: Apple Silicon ARM64 (`__APPLE__ && (__aarch64__ || __arm64__)`,
//           covering macOS/iOS/tvOS/watchOS M/A/S-series incl. `arm64_32`),
//           IBM POWER64 (`powerpc64` / `ppc64` / `ppc64le`)
//   -  32B: ARM Cortex-M microcontrollers (`TARGET_PLAYDATE`, ARMv6-M /
//           ARMv7-M / ARMv7E-M / ARMv8-M / ARMv8.1-M)
//   -  64B: x86_64, x86/i386, Linux/Windows/BSD ARM64 (Neoverse, Graviton,
//           Ampere, Cortex-A/X, Snapdragon), RISC-V, LoongArch, SPARC,
//           ARMv7-A, WebAssembly, and other targets.
#ifndef HELIX_CACHE_LINE_SIZE
#if defined(__s390x__) || defined(__s390__)
#define HELIX_CACHE_LINE_SIZE 256
#elif (defined(__APPLE__) && (defined(__aarch64__) || defined(__arm64__))) ||  \
    defined(__powerpc64__) || defined(__ppc64__) || defined(__PPC64__)
#define HELIX_CACHE_LINE_SIZE 128
#elif defined(TARGET_PLAYDATE) || defined(__ARM_ARCH_7EM__) ||                 \
    defined(__ARM_ARCH_7M__) || defined(__ARM_ARCH_6M__) ||                    \
    defined(__ARM_ARCH_8M_BASE__) || defined(__ARM_ARCH_8M_MAIN__) ||          \
    defined(__ARM_ARCH_8_1M_MAIN__)
#define HELIX_CACHE_LINE_SIZE 32
#else
#define HELIX_CACHE_LINE_SIZE 64
#endif
#endif

_Static_assert(HELIX_CACHE_LINE_SIZE >= 32 && HELIX_CACHE_LINE_SIZE <= 256 &&
                   (HELIX_CACHE_LINE_SIZE & (HELIX_CACHE_LINE_SIZE - 1)) == 0,
               "HELIX_CACHE_LINE_SIZE must be a power of two in [32, 256]");
#if UINTPTR_MAX == UINT64_MAX
_Static_assert(
    HELIX_CACHE_LINE_SIZE >= 64,
    "64-bit targets require HELIX_CACHE_LINE_SIZE >= 64 for single-line "
    "HelixWorkStripe producer state");
#endif

#endif // defined(SCALANATIVE_GC_HELIX)
#endif // HELIX_CACHE_LINE_H
