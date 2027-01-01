// The registers that a caller left in place across a coroutine switch lie only
// in the frame of the runtime entry that switched. A collector that reads the
// managed frames above it from the stack map has to find them there: the
// caller can have them from C code further up, whose references no stack map
// describes.

#ifdef NDEBUG
#error "delimcc_parked_registers_test.c requires assertions enabled"
#endif

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>

// Included to see the scan of its parked stacks.
#include "delimcc_oneshot.c"

static ThreadInfo threadInfo;
static GC_RootProviderFn *provider = NULL;
static GC_ObjectTracerFn *tracer = NULL;

#if !defined(HELIX_ONESHOT_MANAGED_FRAMES)
int main(void) {
    printf("SKIP: parked stacks are scanned word by word here\n");
    return 0;
}
#else

#if defined(__x86_64__)
#define REGISTERS 6
#else
#define REGISTERS 10
#endif

// Calls fn(a, b, c) with values[] in the callee-saved registers. Of the frame
// pointer only x86-64 makes a general register.
extern void *callWithRegisters(void *fn, void *a, void *b, void *c,
                               const uint64_t *values);
#if defined(__APPLE__)
#define SYMBOL(name) "_" #name
#else
#define SYMBOL(name) #name
#endif
// clang-format off
__asm__(
    ".text\n"
    ".p2align 4\n"
    ".globl " SYMBOL(callWithRegisters) "\n"
    SYMBOL(callWithRegisters) ":\n"
#if defined(__x86_64__)
    "pushq %rbx\n pushq %rbp\n pushq %r12\n"
    "pushq %r13\n pushq %r14\n pushq %r15\n"
    "subq $8, %rsp\n"
    "movq %rdi, %rax\n movq %rsi, %rdi\n"
    "movq %rdx, %rsi\n movq %rcx, %rdx\n"
    "movq (%r8), %rbx\n movq 8(%r8), %rbp\n movq 16(%r8), %r12\n"
    "movq 24(%r8), %r13\n movq 32(%r8), %r14\n movq 40(%r8), %r15\n"
    "callq *%rax\n"
    "addq $8, %rsp\n"
    "popq %r15\n popq %r14\n popq %r13\n"
    "popq %r12\n popq %rbp\n popq %rbx\n"
    "retq\n"
#else
    "stp x29, x30, [sp, #-96]!\n mov x29, sp\n"
    "stp x19, x20, [sp, #16]\n stp x21, x22, [sp, #32]\n"
    "stp x23, x24, [sp, #48]\n stp x25, x26, [sp, #64]\n"
    "stp x27, x28, [sp, #80]\n"
    "mov x9, x0\n mov x0, x1\n mov x1, x2\n mov x2, x3\n"
    "ldp x19, x20, [x4]\n ldp x21, x22, [x4, #16]\n"
    "ldp x23, x24, [x4, #32]\n ldp x25, x26, [x4, #48]\n"
    "ldp x27, x28, [x4, #64]\n"
    "blr x9\n"
    "ldp x19, x20, [sp, #16]\n ldp x21, x22, [sp, #32]\n"
    "ldp x23, x24, [sp, #48]\n ldp x25, x26, [sp, #64]\n"
    "ldp x27, x28, [sp, #80]\n ldp x29, x30, [sp], #96\n"
    "ret\n"
#endif
);
// clang-format on

// Stands for the walk of the managed frames: it covers none of them. What the
// caller scans above `callerSp` does not count below.
static void *walkedFrom = NULL;
void *scalanative_helix_scan_parked_frames(
    void *retSlot, void *callerSp, void *top, void *bottom, uint32_t *pausedIn,
    void (*scan)(void *ctx, void *low, void *high), void *ctx) {
    (void)pausedIn, (void)scan, (void)ctx;
    assert(retSlot >= top && retSlot < callerSp && callerSp < bottom);
    walkedFrom = callerSp;
    return callerSp;
}

typedef struct Seen {
    const uint64_t *values;
    unsigned mask;
} Seen;

__attribute__((no_sanitize("address", "thread"))) static void
look(void *ctx, void *low, void *high) {
    Seen *seen = (Seen *)ctx;
#ifndef SN_ASAN
    assert(walkedFrom != NULL);
#endif
    // A stack with a fake stack of AddressSanitizer is not walked, but scanned
    // word by word from bottom to top.
    if (walkedFrom != NULL && low >= walkedFrom)
        return;
    assert(walkedFrom == NULL || high <= walkedFrom);
    for (uint64_t *word = (uint64_t *)low; word < (uint64_t *)high; word++)
        for (int i = 0; i < REGISTERS; i++)
            if (*word == seen->values[i])
                seen->mask |= 1U << i;
}

static uint64_t values[3][REGISTERS];
static Continuation *parked = NULL;

static void expectWaiting(int call) {
    Seen seen = {values[call], 0};
    provider(NULL, look, &seen);
    if (seen.mask != (1U << REGISTERS) - 1U) {
        printf("FAIL: call %d: only registers %#x were scanned\n", call,
               seen.mask);
        exit(1);
    }
}

static void *hold(Continuation *continuation, void *arg) {
    (void)arg;
    expectWaiting(1); // the suspended coroutine
    parked = continuation;
    scalanative_continuation_oneshot_captured(continuation, NULL);
    return NULL;
}

static void *body(ContinuationBoundaryLabel label, void *arg) {
    (void)arg;
    expectWaiting(0); // the stack that called the boundary
    void *result =
        callWithRegisters((void *)scalanative_continuation_oneshot_suspend,
                          (void *)label, (void *)hold, NULL, values[1]);
    expectWaiting(2); // the stack that resumed the coroutine
    return result;
}

int main(void) {
    char *bottom = (char *)__builtin_frame_address(0);
    threadInfo.stackSize = threadInfo.maxStackSize = 256 * 1024;
    threadInfo.stackBottom = bottom;
    threadInfo.stackTop = bottom - threadInfo.stackSize;

    for (int call = 0; call < 3; call++)
        for (int i = 0; i < REGISTERS; i++)
            values[call][i] = 0x5ca1ab1e00000000ULL + (call << 8) + i;
    void *none =
        callWithRegisters((void *)scalanative_continuation_oneshot_boundary,
                          (void *)body, NULL, NULL, values[0]);
    assert(none == NULL && parked != NULL && tracer != NULL);

    Seen seen = {values[1], 0};
    void *fields[2] = {(void *)parked, NULL};
    tracer(fields, look, &seen);
    if (seen.mask != (1U << REGISTERS) - 1U) {
        printf("FAIL: captured: only registers %#x were scanned\n", seen.mask);
        return 1;
    }

    int answer = 0;
    void *result =
        callWithRegisters((void *)scalanative_continuation_oneshot_resume,
                          (void *)fields, &answer, NULL, values[2]);
    assert(result == &answer);
    printf("PASS: test_parked_registers\n");
    return 0;
}
#endif

// What the runtime provides.
_Atomic(uint_fast64_t) scalanative_GC_markCycle = 0;
_Atomic(uint_fast64_t) scalanative_GC_completedMarkCycle = 0;
_Atomic int32_t scalanative_StackOverflowGuards_pendingCount = 0;
bool scalanative_GC_add_root_provider(GC_RootProviderFn *fn, void *data) {
    (void)data;
    provider = fn;
    return true;
}
void **scalanative_GC_trace_owned(void *owner, GC_ObjectTracerFn *ownerTracer,
                                  GC_ObjectTracerFn *anchorTracer) {
    (void)owner, (void)anchorTracer;
    tracer = ownerTracer;
    return NULL;
}
void scalanative_GC_collect(void) {}
void scalanative_StackOverflowGuards_syncTrap() {}

size_t scalanative_StackOverflowGuards_size(void) {
    return 4 * scalanative_page_size();
}
size_t scalanative_page_size(void) { return (size_t)sysconf(_SC_PAGESIZE); }
ThreadInfo *scalanative_currentThreadInfo(void) { return &threadInfo; }
void scalanative_helix_on_stack_switch(void) {}
void scalanative_helix_prune_stack_roots_below(uintptr_t floorSp) {
    (void)floorSp;
}
void *scalanative_helix_swap_stack_roots(void *head) { return head; }
void scalanative_helix_scan_suspended_stack_roots(
    void *head, void (*scan)(void *ctx, void *low, void *high), void *ctx) {
    (void)head, (void)scan, (void)ctx;
}
void scalanative_helix_set_handle_prefetcher(
    void (*prefetch)(void *const *handles, size_t count)) {
    (void)prefetch;
}

void scalanative_helix_set_slot_prefetcher(
    void (*prefetch)(void *const *handles, size_t count)) {
    (void)prefetch;
}
