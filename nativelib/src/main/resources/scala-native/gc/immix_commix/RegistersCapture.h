#ifndef REGISTERS_CAPTURE_H
#define REGISTERS_CAPTURE_H

#if defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#endif

#if defined(__i386__) || defined(__x86__)
#define CAPTURE_X86
typedef struct {
    void *ebx;
    void *edi;
    void *esi;
} RegistersBuffer[1];

#elif defined(__x86_64__) && defined(_WIN32)
#define CAPTURE_X86_64_WINDOWS
typedef struct {
    void *integer[8];  // rbx, rbp, rsi, rdi, r12-r15
    void *xmm[10 * 2]; // xmm6-xmm15
} RegistersBuffer[1];

#elif defined(__x86_64__)
#define CAPTURE_X86_64
typedef struct {
    void *rbx;
    void *rbp;
    void *rdi;
    void *r12;
    void *r13;
    void *r14;
    void *r15;
    void *xmm[16 * 2];
} RegistersBuffer[1];

#elif defined(__aarch64__) && (defined(__LP64__) || defined(_WIN64)) &&        \
    (defined(__GNUC__) || defined(__clang__))
// Not setjmp: Android's bionic stores x19-x29 XOR-ed with a cookie.
#define CAPTURE_AARCH64
typedef struct {
    void *x[11]; // x19-x29
    void *d[8];  // d8-d15
} RegistersBuffer[1];

#else
#define CAPTURE_SETJMP
#include <setjmp.h>
typedef jmp_buf RegistersBuffer;
#endif

// Saves every callee-saved register in the calling function's frame, where
// the collector finds the callers' values while that frame is live.
// RegistersCapture alone misses the values that the prologue of the
// function around it saved and reused.
#if defined(__GNUC__) || defined(__clang__)
#define SpillCalleeSavedRegisters() __builtin_unwind_init()
#else
#define SpillCalleeSavedRegisters()
#endif

#ifdef CAPTURE_SETJMP
#define RegistersCapture(out) (void)setjmp(out);
#else
INLINE static void RegistersCapture(RegistersBuffer out) {
#ifdef CAPTURE_X86
    void *regEsi;
    void *regEdi;
    void *regEbx;
#ifdef __GNUC__
    __asm__("mov %%esi, %0\n\t" : "=r"(regEsi));
    __asm__("mov %%edi, %0\n\t" : "=r"(regEdi));
    __asm__("mov %%ebx, %0\n\t" : "=r"(regEbx));
#else // _WIN
    __asm {
      mov regEsi, esi
      mov regEdi, edi
      mov regEbx, ebx
    }
#endif
    out->esi = regEsi;
    out->edi = regEdi;
    out->ebx = regEbx;

#elif defined(CAPTURE_AARCH64)
    // x16 is a scratch register, so loading the address keeps x19-x29 intact
    register void *base __asm__("x16") = out;
    __asm__ volatile("stp x19, x20, [%0, #0]\n\t"
                     "stp x21, x22, [%0, #16]\n\t"
                     "stp x23, x24, [%0, #32]\n\t"
                     "stp x25, x26, [%0, #48]\n\t"
                     "stp x27, x28, [%0, #64]\n\t"
                     "str x29, [%0, #80]\n\t"
                     "stp d8, d9, [%0, #88]\n\t"
                     "stp d10, d11, [%0, #104]\n\t"
                     "stp d12, d13, [%0, #120]\n\t"
                     "stp d14, d15, [%0, #136]\n\t"
                     :
                     : "r"(base)
                     : "memory");

#elif defined(CAPTURE_X86_64_WINDOWS)
    // Not RtlCaptureContext: a call needs a callee-saved register to keep
    // `out`, and the value that the caller had in it would be lost.
    register void *base __asm__("rax") = out;
    __asm__ volatile("movq %%rbx, 0(%0)\n\t"
                     "movq %%rbp, 8(%0)\n\t"
                     "movq %%rsi, 16(%0)\n\t"
                     "movq %%rdi, 24(%0)\n\t"
                     "movq %%r12, 32(%0)\n\t"
                     "movq %%r13, 40(%0)\n\t"
                     "movq %%r14, 48(%0)\n\t"
                     "movq %%r15, 56(%0)\n\t"
                     "movups %%xmm6, 64(%0)\n\t"
                     "movups %%xmm7, 80(%0)\n\t"
                     "movups %%xmm8, 96(%0)\n\t"
                     "movups %%xmm9, 112(%0)\n\t"
                     "movups %%xmm10, 128(%0)\n\t"
                     "movups %%xmm11, 144(%0)\n\t"
                     "movups %%xmm12, 160(%0)\n\t"
                     "movups %%xmm13, 176(%0)\n\t"
                     "movups %%xmm14, 192(%0)\n\t"
                     "movups %%xmm15, 208(%0)\n\t"
                     :
                     : "r"(base)
                     : "memory");

#elif defined(CAPTURE_X86_64)
    void *regBx;
    void *regBp;
    void *regDi;
    void *reg12;
    void *reg13;
    void *reg14;
    void *reg15;
    __asm__("movq %%rbx, %0\n\t" : "=r"(regBx));
    __asm__("movq %%rbp, %0\n\t" : "=r"(regBp));
    __asm__("movq %%rdi, %0\n\t" : "=r"(regDi));
    __asm__("movq %%r12, %0\n\t" : "=r"(reg12));
    __asm__("movq %%r13, %0\n\t" : "=r"(reg13));
    __asm__("movq %%r14, %0\n\t" : "=r"(reg14));
    __asm__("movq %%r15, %0\n\t" : "=r"(reg15));
    out->rbx = regBx;
    out->rbp = regBp;
    out->r12 = reg12;
    out->r13 = reg13;
    out->r14 = reg14;
    out->r15 = reg15;

#else
#error "Unable to capture registers state"
#endif // CaptureRegisters
}
#endif // RegistersCapture

#endif // REGISTERS_CAPTURE_H
