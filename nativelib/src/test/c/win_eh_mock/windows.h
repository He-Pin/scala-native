// Minimal Win64 SEH / unwind mock header allowing Linux/macOS host compilation
// and deterministic whitebox execution of `platform/windows/eh.c` under
// `-Wall -Wextra -Werror` without modifying the production translation unit.
#ifndef HELIX_TEST_WIN_EH_MOCK_WINDOWS_H
#define HELIX_TEST_WIN_EH_MOCK_WINDOWS_H

#include <stddef.h>
#include <stdint.h>

typedef uint32_t DWORD;
typedef uint32_t *LPDWORD;
typedef uint64_t DWORD64;
typedef uintptr_t ULONG_PTR;
typedef size_t SIZE_T;
typedef void *PVOID;
typedef void *HANDLE;
typedef void *LPSECURITY_ATTRIBUTES;
#define WINAPI

typedef struct IMAGE_DOS_HEADER {
    uint16_t e_magic;
} IMAGE_DOS_HEADER;

typedef enum EXCEPTION_DISPOSITION {
    ExceptionContinueExecution = 0,
    ExceptionContinueSearch = 1,
    ExceptionNestedException = 2,
    ExceptionCollidedUnwind = 3
} EXCEPTION_DISPOSITION;

#define EXCEPTION_NONCONTINUABLE 0x1u
#define EXCEPTION_UNWIND 0x66u
#define EXCEPTION_TARGET_UNWIND 0x20u
#define EXCEPTION_MAXIMUM_PARAMETERS 15

typedef struct EXCEPTION_RECORD {
    DWORD ExceptionCode;
    DWORD ExceptionFlags;
    struct EXCEPTION_RECORD *ExceptionRecord;
    PVOID ExceptionAddress;
    DWORD NumberParameters;
    ULONG_PTR ExceptionInformation[EXCEPTION_MAXIMUM_PARAMETERS];
} EXCEPTION_RECORD;

#if defined(__x86_64__)
#define UNW_FLAG_NHANDLER 0x0u
#define UNW_FLAG_EHANDLER 0x1u
#define UNW_FLAG_UHANDLER 0x2u
#define UNW_FLAG_CHAININFO 0x4u

typedef struct RUNTIME_FUNCTION {
    DWORD BeginAddress;
    DWORD EndAddress;
    DWORD UnwindData;
} RUNTIME_FUNCTION, *PRUNTIME_FUNCTION;

typedef struct M128A {
    uint64_t Low;
    int64_t High;
} M128A;

typedef struct CONTEXT {
    DWORD64 Rbx, Rbp, Rsi, Rdi, R12, R13, R14, R15, Rip, Rsp;
    M128A Xmm6, Xmm7, Xmm8, Xmm9, Xmm10, Xmm11, Xmm12, Xmm13, Xmm14, Xmm15;
} CONTEXT;
#elif defined(__aarch64__)
#define UNW_FLAG_NHANDLER 0x0u
#define CONTEXT_UNWOUND_TO_CALL 0x20000000u

typedef struct RUNTIME_FUNCTION {
    DWORD BeginAddress;
    union {
        DWORD UnwindData;
        struct {
            DWORD Flag : 2;
            DWORD FunctionLength : 11;
            DWORD RegF : 3;
            DWORD RegI : 4;
            DWORD H : 1;
            DWORD CR : 2;
            DWORD FrameSize : 9;
        };
    };
} RUNTIME_FUNCTION, *PRUNTIME_FUNCTION;

typedef union IMAGE_ARM64_RUNTIME_FUNCTION_ENTRY_XDATA {
    DWORD HeaderData;
    struct {
        DWORD FunctionLength : 18;
        DWORD Version : 2;
        DWORD ExceptionDataPresent : 1;
        DWORD EpilogInHeader : 1;
        DWORD EpilogCount : 5;
        DWORD CodeWords : 5;
    };
} IMAGE_ARM64_RUNTIME_FUNCTION_ENTRY_XDATA;

typedef union IMAGE_ARM64_RUNTIME_FUNCTION_ENTRY_XDATA_EXTENDED {
    DWORD ExtendedHeaderData;
    struct {
        DWORD ExtendedEpilogCount : 16;
        DWORD ExtendedCodeWords : 8;
    };
} IMAGE_ARM64_RUNTIME_FUNCTION_ENTRY_XDATA_EXTENDED;

typedef struct ARM64_NT_NEON128 {
    uint64_t Low;
    int64_t High;
} ARM64_NT_NEON128;

typedef struct CONTEXT {
    DWORD ContextFlags;
    DWORD64 X19, X20, X21, X22, X23, X24, X25, X26, X27, X28, X29, X30;
    DWORD64 Sp, Pc;
    ARM64_NT_NEON128 V[32];
} CONTEXT;
#endif

typedef struct DISPATCHER_CONTEXT {
    DWORD64 ControlPc;
    DWORD64 ImageBase;
    PRUNTIME_FUNCTION FunctionEntry;
    DWORD64 EstablisherFrame;
    DWORD64 TargetIp;
    CONTEXT *ContextRecord;
    PVOID LanguageHandler;
    PVOID HandlerData;
    PVOID HistoryTable;
} DISPATCHER_CONTEXT;

typedef struct SRWLOCK {
    uintptr_t ptr;
} SRWLOCK;

#define SRWLOCK_INIT                                                           \
    { 0 }

void AcquireSRWLockExclusive(SRWLOCK *lock);
void ReleaseSRWLockExclusive(SRWLOCK *lock);
void RaiseException(DWORD code, DWORD flags, DWORD nArgs,
                    const ULONG_PTR *args);
void RtlCaptureContext(CONTEXT *ctx);
PRUNTIME_FUNCTION RtlLookupFunctionEntry(DWORD64 pc, DWORD64 *imageBase,
                                         PVOID historyTable);
PVOID RtlVirtualUnwind(DWORD handlerType, DWORD64 imageBase, DWORD64 controlPc,
                       PRUNTIME_FUNCTION fn, CONTEXT *ctx, PVOID *handlerData,
                       DWORD64 *establisherFrame, PVOID ctxPointers);
void RtlUnwindEx(PVOID targetFrame, PVOID targetIp, EXCEPTION_RECORD *record,
                 PVOID returnValue, CONTEXT *ctx, PVOID historyTable);

#endif // HELIX_TEST_WIN_EH_MOCK_WINDOWS_H
