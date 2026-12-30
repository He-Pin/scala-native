#if defined(__linux__) && !defined(_GNU_SOURCE)
#define _GNU_SOURCE
#endif
#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX) &&                                           \
    (UINTPTR_MAX == UINT64_MAX || defined(SCALANATIVE_HELIX_STATEPOINT))

#include "HelixStackWatermark.h"
#if defined(SCALANATIVE_HELIX_STATEPOINT)
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(HELIX_WM_SUPPORTED)
// Below this many frames a walk is cheaper than arming traps and taking them.
#define HELIX_WM_MIN_FRAMES 256U

static atomic_bool g_wmInitDone = false;
static atomic_int g_wmMode = 0; // 0 off, 1 deep stacks, 2 every stack
static atomic_uint_least64_t g_wmArmedCount = 0;
static atomic_uint_least64_t g_wmFiredCount = 0;
static atomic_uint_least64_t g_wmDisarmedCount = 0;
static atomic_uint_least64_t g_wmThrowDisarmedCount = 0;
static atomic_uint_least64_t g_wmMismatchCount = 0;
static atomic_uint_least64_t g_wmSkippedFramesCount = 0;
static atomic_uint_least64_t g_wmSkippedScansCount = 0;
static atomic_uint_least64_t g_wmFullCycleGen = 1;

extern void helix_return_barrier(void);

static void helixWmCount(atomic_uint_least64_t *counter, uint64_t n) {
    atomic_fetch_add_explicit(counter, n, memory_order_relaxed);
}

static unsigned long long helixWmStat(atomic_uint_least64_t *counter) {
    return (unsigned long long)atomic_load_explicit(counter,
                                                    memory_order_relaxed);
}

static void helixWmReportStats(void) {
    fprintf(
        stderr,
        "[helix-wm] armed=%llu fired=%llu disarmed=%llu (throw=%llu) "
        "mismatch=%llu skipped_frames=%llu skipped_scans=%llu\n",
        helixWmStat(&g_wmArmedCount), helixWmStat(&g_wmFiredCount),
        helixWmStat(&g_wmDisarmedCount), helixWmStat(&g_wmThrowDisarmedCount),
        helixWmStat(&g_wmMismatchCount), helixWmStat(&g_wmSkippedFramesCount),
        helixWmStat(&g_wmSkippedScansCount));
}

static int helixWmMode(void) {
    if (!atomic_load_explicit(&g_wmInitDone, memory_order_acquire)) {
        const char *env = getenv("GC_HELIX_STACK_WATERMARK");
        int mode = 0;
        if (env != NULL) {
            mode =
                env[0] == '2' ? 2 : (env[0] == '1' || strcmp(env, "true") == 0);
        }
        int expected = 0;
        if (mode != 0 &&
            atomic_compare_exchange_strong(&g_wmMode, &expected, mode)) {
            atexit(helixWmReportStats);
        }
        atomic_store_explicit(&g_wmInitDone, true, memory_order_release);
    }
    return atomic_load_explicit(&g_wmMode, memory_order_relaxed);
}

bool HelixWm_IsEnabled(void) { return helixWmMode() != 0; }

void HelixWm_BumpFullCycleGen(void) { helixWmCount(&g_wmFullCycleGen, 1); }

void HelixWm_Forget(HelixMutatorThread *thread) {
    thread->wmCleanSp = 0;
    thread->wmCleanHeight = 0;
    thread->wmSpanEnd = 0;
    thread->wmRawCount = 0;
}

// Puts back the return address a trap replaced. False when something else
// wrote to the place, which no code of ours does.
static bool helixWmRestore(HelixMutatorThread *thread,
                           const HelixWatermarkTrap *trap) {
    thread->wmDropped[thread->wmDroppedCount++ % HELIX_WM_DROPPED_TRAPS] =
        *trap;
    if (*trap->retSlot != (uintptr_t)&helix_return_barrier) {
        helixWmCount(&g_wmMismatchCount, 1);
        return false;
    }
    *trap->retSlot = trap->origRetAddr;
    helixWmCount(&g_wmDisarmedCount, 1);
    return true;
}

// A child forked meanwhile must find every trap on the stack in the list, so
// it goes from the stack first.
static bool helixWmRestoreLast(HelixMutatorThread *thread) {
    const uint32_t last = thread->wmTrapCount - 1;
    const bool restored = helixWmRestore(thread, &thread->wmTraps[last]);
    atomic_thread_fence(memory_order_release);
    thread->wmTrapCount = last;
    return restored;
}

void HelixWm_DisarmAll(HelixMutatorThread *thread) {
    while (thread->wmTrapCount > 0) {
        (void)helixWmRestoreLast(thread);
    }
    HelixWm_Forget(thread);
}

void HelixWm_RestoreAt(HelixMutatorThread *thread, uintptr_t retSlot) {
    if (thread->wmTrapCount > 0 &&
        (uintptr_t)thread->wmTraps[thread->wmTrapCount - 1].retSlot ==
            retSlot) {
        (void)helixWmRestoreLast(thread);
    }
}

void HelixWm_BeginScan(HelixMutatorThread *thread, uintptr_t stackTop,
                       bool youngScan, HelixWmScan *scan) {
    scan->active = youngScan;
    scan->frames = 0;
    scan->nextTrap = 2;
    scan->planned = 0;
    scan->cleanSp = 0;
    scan->cleanIndex = 0;
    scan->skipSp = 0;
    scan->skipHeight = 0;
    scan->skipped = false;
    scan->rawKept = 0;
    scan->rawCount = 0;
    if (!youngScan || thread->wmTrapCount == 0 || thread->wmCleanSp == 0 ||
        thread->wmCleanGen !=
            atomic_load_explicit(&g_wmFullCycleGen, memory_order_acquire)) {
        HelixWm_DisarmAll(thread);
        return;
    }
    // No frame from the shallowest trap on has run since the last scan, and
    // the frames from wmCleanSp on held nothing young then.
    const HelixWatermarkTrap *top = &thread->wmTraps[thread->wmTrapCount - 1];
    if ((uintptr_t)top->retSlot < stackTop ||
        *top->retSlot != (uintptr_t)&helix_return_barrier) {
        // The frames above it went away without a return
        HelixWm_DisarmAll(thread);
        return;
    }
    if (top->frameSp >= thread->wmCleanSp) {
        scan->skipSp = top->frameSp;
        scan->skipHeight = top->height;
    } else {
        scan->skipSp = thread->wmCleanSp;
        scan->skipHeight = thread->wmCleanHeight;
    }
    // The walk reads the return addresses before that. Deeper traps stay.
    while (thread->wmTrapCount > 0 &&
           thread->wmTraps[thread->wmTrapCount - 1].frameSp < scan->skipSp) {
        if (!helixWmRestoreLast(thread)) {
            HelixWm_DisarmAll(thread);
            scan->skipSp = 0;
            return;
        }
    }
    for (uint32_t i = 0; i < thread->wmRawCount; i++) {
        if ((uintptr_t)thread->wmRawWords[i] >= scan->skipSp) {
            scan->rawWords[scan->rawCount++] = thread->wmRawWords[i];
        }
    }
    scan->rawKept = scan->rawCount;
}

void HelixWm_EndScan(HelixMutatorThread *thread, HelixWmScan *scan,
                     uintptr_t spanEnd) {
    if (!scan->active) {
        return;
    }
    if (scan->skipped) {
        spanEnd = thread->wmSpanEnd;
        helixWmCount(&g_wmSkippedFramesCount, scan->skipHeight);
        helixWmCount(&g_wmSkippedScansCount, 1);
    }
    const uint32_t total =
        scan->frames + (scan->skipped ? scan->skipHeight : 0);
    uint32_t cleanHeight = 0;
    if (scan->cleanSp != 0) {
        cleanHeight = total - scan->cleanIndex;
    } else if (scan->skipped) {
        scan->cleanSp = scan->skipSp;
        cleanHeight = scan->skipHeight;
    }
    if ((total < HELIX_WM_MIN_FRAMES && helixWmMode() != 2) ||
        cleanHeight == 0 || (scan->skipSp != 0 && !scan->skipped)) {
        HelixWm_DisarmAll(thread);
        return;
    }
    thread->wmCleanSp = scan->cleanSp;
    thread->wmCleanHeight = cleanHeight;
    thread->wmSpanEnd = spanEnd;
    thread->wmRawCount = scan->rawCount;
    memcpy(thread->wmRawWords, scan->rawWords,
           scan->rawCount * sizeof(scan->rawWords[0]));
    thread->wmCleanGen =
        atomic_load_explicit(&g_wmFullCycleGen, memory_order_acquire);

    // Keep traps at growing distances from the top, so that a stack that goes
    // up and down takes few of them and still skips most of its frames.
    uint32_t lastDepth =
        scan->planned > 0 ? scan->plan[scan->planned - 1].height : 0U;
    HelixWatermarkTrap kept[HELIX_WM_MAX_TRAPS];
    uint32_t nKept = 0;
    for (uint32_t i = thread->wmTrapCount; i > 0; i--) {
        const HelixWatermarkTrap *trap = &thread->wmTraps[i - 1];
        const uint32_t depth = total - trap->height;
        if (depth / 3U >= lastDepth &&
            scan->planned + nKept < HELIX_WM_MAX_TRAPS) {
            kept[nKept++] = *trap;
            lastDepth = depth;
        } else {
            (void)helixWmRestore(thread, trap);
        }
    }
    uint32_t count = 0;
    while (nKept > 0) {
        thread->wmTraps[count++] = kept[--nKept];
    }
    const uint32_t firstNew = count;
    for (uint32_t i = scan->planned; i > 0; i--) {
        HelixWatermarkTrap trap = scan->plan[i - 1];
        trap.height = total - trap.height;
        thread->wmTraps[count++] = trap;
    }
    thread->wmTrapCount = count;
    atomic_thread_fence(memory_order_release);
    for (uint32_t i = firstNew; i < count; i++) {
        *thread->wmTraps[i].retSlot = (uintptr_t)&helix_return_barrier;
    }
    helixWmCount(&g_wmArmedCount, scan->planned);
}

void HelixRoots_DisarmWatermarkForCurrentThread(void) {
    HelixMutatorThread *thread = HelixMutatorThread_Current();
    if (thread == NULL || thread->wmTrapCount == 0) {
        return;
    }
    helixWmCount(&g_wmThrowDisarmedCount, thread->wmTrapCount);
    HelixWm_DisarmAll(thread);
}

// Whether a function whose return took the trap leaves this stack pointer.
static bool helixWmIsReturnTo(const HelixWatermarkTrap *trap,
                              uintptr_t frameSp) {
#if defined(__i386__)
    // One that returns in memory pops the pointer to it
    return frameSp == trap->frameSp ||
           frameSp == trap->frameSp + sizeof(void *);
#else
    return frameSp == trap->frameSp;
#endif
}

// Called by helix_return_barrier with the stack pointer after the return.
// Returns where the function would have returned to.
__attribute__((used)) uintptr_t
helix_return_barrier_handler(uintptr_t frameSp) {
    HelixMutatorThread *thread = HelixMutatorThread_Current();
    // Frames return in order, so it is the shallowest trap.
    uint32_t count =
        thread != NULL
            ? __atomic_load_n(&thread->wmTrapCount, __ATOMIC_RELAXED)
            : 0;
    HelixWatermarkTrap top = {0};
    if (count > 0) {
        top = thread->wmTraps[count - 1];
    }
    if (count == 0 || !helixWmIsReturnTo(&top, frameSp)) {
        // A signal handler ran code that collected after the return and
        // before we got here, which took the trap off the list.
        const uint32_t dropped = thread != NULL ? thread->wmDroppedCount : 0;
        for (uint32_t i = 1; i <= dropped && i <= HELIX_WM_DROPPED_TRAPS; i++) {
            const HelixWatermarkTrap *trap =
                &thread->wmDropped[(dropped - i) % HELIX_WM_DROPPED_TRAPS];
            if (helixWmIsReturnTo(trap, frameSp)) {
                return trap->origRetAddr;
            }
        }
        fprintf(stderr, "[Helix] return barrier taken without a trap\n");
        abort();
    }
    helixWmCount(&g_wmFiredCount, 1);
    // A signal handler that collects can still take the traps off the list
    // here. The copy stays right, but the count must not go down twice.
    __atomic_compare_exchange_n(&thread->wmTrapCount, &count, count - 1, false,
                                __ATOMIC_RELAXED, __ATOMIC_RELAXED);
    return top.origRetAddr;
}

#if defined(__APPLE__)
#define HELIX_WM_SYMBOL(name) "_" #name
#define HELIX_WM_BEGIN                                                         \
    ".text\n.p2align 4\n.globl _helix_return_barrier\n"                        \
    ".private_extern _helix_return_barrier\n"
#define HELIX_WM_END ""
#else
#define HELIX_WM_SYMBOL(name) #name
#define HELIX_WM_BEGIN                                                         \
    ".text\n.p2align 4\n.globl helix_return_barrier\n"                         \
    ".hidden helix_return_barrier\n"                                           \
    ".type helix_return_barrier, %function\n"
#define HELIX_WM_END ".size helix_return_barrier, .-helix_return_barrier\n"
#endif

// Keeps the registers a function returns values in.
#if defined(__x86_64__)
__asm__(HELIX_WM_BEGIN HELIX_WM_SYMBOL(helix_return_barrier) ":\n"
    "    subq $8, %rsp\n" // the return address goes back here
    "    pushfq\n"
    "    pushq %rax\n"
    "    pushq %rdx\n"
    "    pushq %rcx\n"
    "    pushq %rsi\n"
    "    pushq %rdi\n"
    "    pushq %r8\n"
    "    pushq %r9\n"
    "    pushq %r10\n"
    "    pushq %r11\n"
    "    subq $40, %rsp\n"
    "    movdqu %xmm0, (%rsp)\n"
    "    movdqu %xmm1, 16(%rsp)\n"
    "    leaq 128(%rsp), %rdi\n"
    "    callq " HELIX_WM_SYMBOL(helix_return_barrier_handler) "\n"
    "    movq %rax, 120(%rsp)\n"
    "    movdqu 16(%rsp), %xmm1\n"
    "    movdqu (%rsp), %xmm0\n"
    "    addq $40, %rsp\n"
    "    popq %r11\n"
    "    popq %r10\n"
    "    popq %r9\n"
    "    popq %r8\n"
    "    popq %rdi\n"
    "    popq %rsi\n"
    "    popq %rcx\n"
    "    popq %rdx\n"
    "    popq %rax\n"
    "    popfq\n"
    "    retq\n"
    HELIX_WM_END);
#elif defined(__i386__)
// Nothing keeps the x87 registers over a call, and one can hold the result.
#if defined(__SSE__)
#define HELIX_WM_SAVE_XMM                                                      \
    "    movups %xmm0, (%esp)\n"                                               \
    "    movups %xmm1, 16(%esp)\n"                                             \
    "    movups %xmm2, 32(%esp)\n"
#define HELIX_WM_LOAD_XMM                                                      \
    "    movups (%esp), %xmm0\n"                                               \
    "    movups 16(%esp), %xmm1\n"                                             \
    "    movups 32(%esp), %xmm2\n"
#else
#define HELIX_WM_SAVE_XMM ""
#define HELIX_WM_LOAD_XMM ""
#endif
__asm__(HELIX_WM_BEGIN HELIX_WM_SYMBOL(helix_return_barrier) ":\n"
    "    subl $4, %esp\n" // the return address goes back here
    "    pushfl\n"
    "    pushl %eax\n"
    "    pushl %edx\n"
    "    pushl %ecx\n"
    "    pushl %ebx\n"
    "    leal 24(%esp), %ebx\n"
    "    subl $184, %esp\n"
    "    andl $-16, %esp\n"
    HELIX_WM_SAVE_XMM
    "    fnsave 48(%esp)\n"
    "    subl $16, %esp\n"
    "    movl %ebx, (%esp)\n"
    "    calll " HELIX_WM_SYMBOL(helix_return_barrier_handler) "\n"
    "    addl $16, %esp\n"
    "    frstor 48(%esp)\n"
    HELIX_WM_LOAD_XMM
    "    movl %eax, -4(%ebx)\n"
    "    leal -24(%ebx), %esp\n"
    "    popl %ebx\n"
    "    popl %ecx\n"
    "    popl %edx\n"
    "    popl %eax\n"
    "    popfl\n"
    "    retl\n"
    HELIX_WM_END);
#elif defined(__arm__)
#if defined(__thumb__)
#define HELIX_WM_ISA ".thumb\n.thumb_func\n"
#else
#define HELIX_WM_ISA ".arm\n"
#endif
#if defined(__ARM_FP)
#define HELIX_WM_SAVE_FP "    vpush {d0-d7}\n"
#define HELIX_WM_LOAD_FP "    vpop {d0-d7}\n"
#define HELIX_WM_FP_SIZE 64
#else
#define HELIX_WM_SAVE_FP ""
#define HELIX_WM_LOAD_FP ""
#define HELIX_WM_FP_SIZE 0
#endif
#define HELIX_WM_STR_(value) #value
#define HELIX_WM_STR(value) HELIX_WM_STR_(value)
__asm__(".syntax unified\n" HELIX_WM_BEGIN HELIX_WM_ISA
    HELIX_WM_SYMBOL(helix_return_barrier) ":\n"
    "    sub sp, sp, #4\n" // the return address goes back here
    "    push {r0-r3, r12}\n"
    HELIX_WM_SAVE_FP
    "    add r0, sp, #(24 + " HELIX_WM_STR(HELIX_WM_FP_SIZE) ")\n"
    "    bl " HELIX_WM_SYMBOL(helix_return_barrier_handler) "\n"
    "    str r0, [sp, #(20 + " HELIX_WM_STR(HELIX_WM_FP_SIZE) ")]\n"
    HELIX_WM_LOAD_FP
    "    pop {r0-r3, r12}\n"
    "    pop {pc}\n"
    HELIX_WM_END);
#else
__asm__(HELIX_WM_BEGIN HELIX_WM_SYMBOL(helix_return_barrier) ":\n"
    "    sub sp, sp, #208\n"
    "    stp x0, x1, [sp]\n"
    "    stp x2, x3, [sp, #16]\n"
    "    stp x4, x5, [sp, #32]\n"
    "    stp x6, x7, [sp, #48]\n"
    "    str x8, [sp, #64]\n"
    "    stp q0, q1, [sp, #80]\n"
    "    stp q2, q3, [sp, #112]\n"
    "    stp q4, q5, [sp, #144]\n"
    "    stp q6, q7, [sp, #176]\n"
    "    add x0, sp, #208\n"
    "    bl " HELIX_WM_SYMBOL(helix_return_barrier_handler) "\n"
    "    mov x30, x0\n"
    "    ldp x0, x1, [sp]\n"
    "    ldp x2, x3, [sp, #16]\n"
    "    ldp x4, x5, [sp, #32]\n"
    "    ldp x6, x7, [sp, #48]\n"
    "    ldr x8, [sp, #64]\n"
    "    ldp q0, q1, [sp, #80]\n"
    "    ldp q2, q3, [sp, #112]\n"
    "    ldp q4, q5, [sp, #144]\n"
    "    ldp q6, q7, [sp, #176]\n"
    "    add sp, sp, #208\n"
    "    ret\n"
    HELIX_WM_END);
#endif
#endif // HELIX_WM_SUPPORTED

void HelixPreciseRootList_Init(HelixPreciseRootList *list) {
    list->items = list->inlineBuf;
    list->count = 0;
    list->capacity = HELIX_PRECISE_ROOT_INLINE_CAP;
    list->parkedCount = 0;
    list->parkedStacks = 0;
    list->parkedLimit = 0;
}

void HelixPreciseRootList_Destroy(HelixPreciseRootList *list) {
    if (list->items != list->inlineBuf) {
        free(list->items);
    }
    list->items = list->inlineBuf;
    list->count = 0;
    list->capacity = HELIX_PRECISE_ROOT_INLINE_CAP;
    list->parkedCount = 0;
    list->parkedStacks = 0;
    list->parkedLimit = 0;
}

static bool helixPreciseRootListReserve(HelixPreciseRootList *list,
                                        size_t extra) {
    const size_t needed = list->count + extra;
    if (needed <= list->capacity) {
        return true;
    }
    size_t newCap = list->capacity * 2;
    while (newCap < needed) {
        newCap *= 2;
    }
    const bool isInline = list->items == list->inlineBuf;
    HelixPreciseRootSlot *grown = (HelixPreciseRootSlot *)realloc(
        isInline ? NULL : list->items, newCap * sizeof(HelixPreciseRootSlot));
    if (grown == NULL) {
        return false;
    }
    if (isInline) {
        memcpy(grown, list->inlineBuf,
               list->count * sizeof(HelixPreciseRootSlot));
    }
    list->items = grown;
    list->capacity = newCap;
    return true;
}

bool HelixPreciseRootList_Push(HelixPreciseRootList *list, void **slot,
                                uintptr_t origWord, Object *obj,
                                bool isDerived, void **baseSlot,
                                uintptr_t origBase) {
    if (!helixPreciseRootListReserve(list, 1U)) {
        return false;
    }
    list->items[list->count++] = (HelixPreciseRootSlot){.slot = slot,
                                                        .origWord = origWord,
                                                        .obj = obj,
                                                        .isDerived = isDerived,
                                                        .baseSlot = baseSlot,
                                                        .origBase = origBase};
    return true;
}

bool HelixPreciseRootList_Append(HelixPreciseRootList *list,
                                 const HelixPreciseRootList *from) {
    if (!helixPreciseRootListReserve(list, from->count)) {
        return false;
    }
    memcpy(list->items + list->count, from->items,
           from->count * sizeof(HelixPreciseRootSlot));
    list->count += from->count;
    list->parkedCount += from->parkedCount;
    return true;
}
#endif // SCALANATIVE_HELIX_STATEPOINT

void scalanative_helix_on_stack_switch(void) {
#if defined(HELIX_WM_SUPPORTED)
    HelixRoots_DisarmWatermarkForCurrentThread();
#endif
}

#endif // SCALANATIVE_GC_HELIX && (64-bit || SCALANATIVE_HELIX_STATEPOINT)
