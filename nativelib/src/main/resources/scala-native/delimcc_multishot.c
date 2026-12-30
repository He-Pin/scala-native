#include <stdint.h>
#if defined(SCALANATIVE_GC_HELIX)
extern void scalanative_helix_prune_stack_roots_below(uintptr_t floorSp);
// Return barriers of deep stacks, see HelixStackWatermark.c.
#if UINTPTR_MAX == UINT64_MAX || defined(SCALANATIVE_HELIX_STATEPOINT)
#define HELIX_MULTISHOT_RETURN_BARRIERS 1
extern void scalanative_helix_on_stack_switch(void);
#endif
#endif
#if defined(SCALANATIVE_GC_HELIX) && defined(SCALANATIVE_HELIX_STACKFRAME) &&     !defined(_WIN32) && (UINTPTR_MAX == UINT64_MAX) &&                             (defined(__x86_64__) || defined(__aarch64__))
#define HELIX_MULTISHOT_SF 1
#include <stddef.h>
#include <stdbool.h>
extern size_t scalanative_helix_multishot_sfs_payload_offset(void);
extern size_t scalanative_helix_multishot_sfs_buffer_size(size_t stack_size);
extern bool scalanative_helix_multishot_sfs_capture(
    void *sfs, const void *payload, size_t stack_size,
    const void *jmpbuf, size_t jmpbuf_size);
extern bool scalanative_helix_multishot_sfs_begin_resume_copy(
    void *sfs, const void **out_payload,
    const void *orig_jmpbuf, void *out_jmpbuf, size_t jmpbuf_size);
extern void scalanative_helix_multishot_sfs_end_resume_copy(void *sfs);
extern bool scalanative_helix_multishot_sfs_validate_inline(
    const void *sfs, size_t expected_pay_rel, uint32_t expected_payload_size);
extern void scalanative_helix_multishot_register_blob_resolver(
    void *(*fn)(const void *blob_payload, size_t byte_length));
#define HELIX_MS_SFS_MAGIC ((uint64_t)0x484C585346535632ULL) /* "HLXSFSV2" */
#endif
#if (defined(SCALANATIVE_GC_COMMIX) || defined(SCALANATIVE_GC_IMMIX)) && \
    defined(SCALANATIVE_PRECISE_STACK) && !defined(_WIN32) && \
    (UINTPTR_MAX == UINT64_MAX) && \
    (defined(__x86_64__) || defined(__aarch64__))
#define PRECISE_STACK_MULTISHOT 1
#include <stddef.h>
#include <stdbool.h>
#include "gc/shared/stackslice/StackSliceDelimccMultishot.h"
#if defined(SCALANATIVE_GC_COMMIX)
#include "gc/commix/CommixPreciseStack.h"
#else
#include "gc/immix/ImmixPreciseStack.h"
#endif
/* Shares the gc/shared/stackslice inline-header magic with HELIX_MULTISHOT_SF. */
#define SN_MS_SFS_MAGIC ((uint64_t)0x484C585346535632ULL) /* "HLXSFSV2" */
#if defined(__x86_64__)
#define PS_MS_JMPBUF_SIZE ((size_t)72U)
#define PS_MS_JMPBUF_PC_OFFSET ((size_t)0U)
#define PS_MS_CSR_COUNT 6U
#define PS_MS_CSR_MASK ((uint16_t)0x003FU)
static const size_t kPsMsCsrOffsets[PS_MS_CSR_COUNT] = {
    8U, 24U, 32U, 40U, 48U, 56U
};
#else
#define PS_MS_JMPBUF_SIZE ((size_t)192U)
#define PS_MS_JMPBUF_PC_OFFSET ((size_t)96U)
#define PS_MS_CSR_COUNT 11U
#define PS_MS_CSR_MASK ((uint16_t)0x07FFU)
static const size_t kPsMsCsrOffsets[PS_MS_CSR_COUNT] = {
    8U, 16U, 24U, 32U, 40U, 48U, 56U, 64U, 72U, 80U, 88U
};
#endif
#endif
// Multi-shot delimited continuations: captured stack fragments are copied
// out on suspend and copied back, possibly to another address, on resume.
#if defined(SCALANATIVE_COMPILE_ALWAYS) ||                                     \
    defined(__SCALANATIVE_DELIMCC_MULTISHOT)
#include "delimcc_multishot.h"
#include <stddef.h>
#include <stdio.h>
#include <assert.h>
#include <stdlib.h>
#include <string.h>
#include <stdatomic.h>
#include <setjmp.h>
#include <stdint.h>
#include "gc/shared/ThreadUtil.h"
#include "nativeThreadTLS.h"

// Defined symbols here:
// - ASM_JMPBUF_SIZE: The size of the jmpbuf, should be a constant defined in
// `setjmp.S`.
// - JMPBUF_STACK_POINTER_OFFSET: The offset within the jmpbuf where
//   the stack pointer is located. Should be defined in `setjmp.S`.
#if defined(__aarch64__) // ARM64
#define ASM_JMPBUF_SIZE 192
#define JMPBUF_STACK_POINTER_OFFSET (104 / 8)
#define JMPBUF_FRAME_POINTER_OFFSET (88 / 8)
#elif defined(__x86_64__) &&                                                   \
    (defined(__linux__) || defined(__APPLE__) || defined(__FreeBSD__) ||       \
     defined(__OpenBSD__) || defined(__NetBSD__))
#define ASM_JMPBUF_SIZE 72
#define JMPBUF_STACK_POINTER_OFFSET (16 / 8)
#define JMPBUF_FRAME_POINTER_OFFSET (24 / 8)
#elif defined(__i386__) &&                                                     \
    (defined(__linux__) || defined(__APPLE__)) // x86 linux and macOS
#define ASM_JMPBUF_SIZE 32
#define JMPBUF_STACK_POINTER_OFFSET (16 / 4)
#define JMPBUF_FRAME_POINTER_OFFSET (0 / 4)
#elif defined(__x86_64__) && defined(_WIN64) // x86-64 Windows
#define ASM_JMPBUF_SIZE 256
#define JMPBUF_STACK_POINTER_OFFSET (16 / 8)
#define JMPBUF_FRAME_POINTER_OFFSET (24 / 8)
#else
#error "Unsupported platform"
#endif

#ifdef SCALANATIVE_DELIMCC_DEBUG
#define debug_printf(...) printf(__VA_ARGS__)
#else
#define debug_printf(...) (void)0
#endif

#define DELIMCC_ERROR(...)                                                     \
    do {                                                                       \
        fprintf(stderr, "[ScalaNative Continuations | Error] ");               \
        fprintf(stderr, __VA_ARGS__);                                          \
        fprintf(stderr, "\n");                                                 \
        fflush(stderr);                                                        \
    } while (0)

#define DELIMCC_ERROR_ABORT(...)                                               \
    do {                                                                       \
        DELIMCC_ERROR(__VA_ARGS__);                                            \
        abort();                                                               \
    } while (0)

// The return address is always stored in stack_btm - BOUNDARY_LR_OFFSET.
// See `_lh_boundary_entry`.
#if defined(__i386__)
#define BOUNDARY_LR_OFFSET 12
#else
#define BOUNDARY_LR_OFFSET 8
#endif

// Apple platforms mangle the names of some symbols in assembly. We override the
// names here.
#if defined(__APPLE__)
#define _lh_setjmp lh_setjmp
#define _lh_longjmp lh_longjmp
#define _lh_boundary_entry lh_boundary_entry
#define _lh_resume_entry lh_resume_entry
#define _lh_get_sp lh_get_sp

#define __continuation_boundary_impl _continuation_boundary_impl
#define __continuation_resume_impl _continuation_resume_impl
#endif

#define __externc extern
#ifndef __noreturn
#define __noreturn __attribute__((noreturn))
#endif
#define __returnstwice __attribute__((returns_twice))
#ifndef __noinline
#define __noinline __attribute__((noinline))
#endif
// define the lh_jmp_buf in terms of `void*` elements to have natural alignment
typedef void *lh_jmp_buf[ASM_JMPBUF_SIZE / sizeof(void *)];
// Non-standard setjmp.
__externc __returnstwice int _lh_setjmp(lh_jmp_buf buf);
// Jumps to the given setjmp'd buffer, returning arg as the value.
// arg must be non-zero.
__externc void *_lh_longjmp(lh_jmp_buf buf, int arg);
// Stores the return address in sp+BOUNDARY_LR_OFFSET, then calls
// __cont_boundary_impl.
__externc __returnstwice void *_lh_boundary_entry(ContinuationBody *f,
                                                  void *arg);
// Allocate enough stack for the resumption, and then call __cont_resume_impl.
__externc void *_lh_resume_entry(ptrdiff_t cont_size, Continuation *c,
                                 void *arg);
// Returns the stack pointer of the calling function.
__externc void *_lh_get_sp();

// Label counter
volatile static atomic_ulong label_count;
static ContinuationBoundaryLabel next_label_count() { return ++label_count; }

// The handler structure that is stored and directly accessed on the stack.
typedef struct Handler {
    ContinuationBoundaryLabel id;
    void *stack_btm;       // where the bottom is, should be changed
    volatile void *result; // where the result is stored, should be changed
    struct Handler *next;  // the next handler in the chain
    lh_jmp_buf buf;        // jmp buf
} Handler;

/**
 * Handler chain, thread local.
 *
 * All handler chain handling functions should be __noinline,
 * to make sure that the handlers' address is looked up every time. If a
 * function is suspended and resumed on different threads, a cached thread-local
 * address might wreck havoc on its users.
 *
 * The pointer is declared volatile to prevent the compiler from caching
 * the TLS slot value in a callee-saved register across setjmp/longjmp
 * boundaries.
 */
static SN_ThreadLocal Handler *volatile __handlers = NULL;

/** Force a fresh read of the thread-local handler chain. Required when a
 *  continuation may have been suspended on one carrier and resumed on
 *  another: without this, the compiler could cache the TLS slot address
 *  in a callee-saved register and we would read the wrong carrier's chain
 *  (e.g. "label not found" in handler_split_at). */
__noinline static Handler *handlers_load(void) { return (Handler *)__handlers; }

__noinline static void handlers_store(Handler *h) { __handlers = h; }

static void print_handlers(Handler *hs) {
    while (hs != NULL) {
        debug_printf("[id = %lu, addr = %p] -> ", hs->id, hs);
        hs = hs->next;
    }
    debug_printf("nil\n");
}

__noinline static void handler_push(Handler *h) {
    Handler *cur = handlers_load();
    if (cur != NULL && cur->id == h->id) {
        DELIMCC_ERROR_ABORT("handler_push: duplicate top id=%lu\n",
                            (unsigned long)h->id);
    }
    // debug_printf("Pushing [id = %lu, addr = %p]: ", h->id, h);
    // print_handlers(cur);
    h->next = cur;
    handlers_store(h);
}

__noinline static void handler_pop(ContinuationBoundaryLabel label) {
    Handler *cur = handlers_load();
    // debug_printf("Popping: ");
    // print_handlers(cur);
    if (cur == NULL || label != cur->id) {
        Handler *it = cur;
        // Recover from leaked resume handlers left above the expected frame.
        while (it != NULL && it->id != label && it->stack_btm == NULL)
            it = it->next;
        if (it != NULL && it->id == label) {
            DELIMCC_ERROR("handler_pop: recovered leaked resume handlers "
                          "while popping id=%lu\n",
                          (unsigned long)label);
            handlers_store(it->next);
            return;
        }
        DELIMCC_ERROR_ABORT(
            "handler_pop: expected id=%lu, got head=%p head_id=%lu\n",
            (unsigned long)label, (void *)cur,
            cur == NULL ? 0UL : (unsigned long)cur->id);
    }
    handlers_store(cur->next);
}

__noinline static void handler_install(Handler *head, Handler *tail) {
    if (head == NULL || tail == NULL || tail->next != NULL) {
        DELIMCC_ERROR_ABORT(
            "handler_install: invalid args head=%p tail=%p tail_next=%p\n",
            (void *)head, (void *)tail,
            tail == NULL ? NULL : (void *)tail->next);
    }
    Handler *cur = handlers_load();
    // debug_printf("Installing: ");
    // print_handlers(head);
    // debug_printf("  to : ");
    // print_handlers(cur);
    tail->next = cur;
    handlers_store(head);
}

__noinline static void handler_split_at(ContinuationBoundaryLabel l,
                                        Handler **head, Handler **tail) {
    Handler *hd = handlers_load(), *tl = hd;
    // debug_printf("Splitting [id = %lu]: ", l);
    // print_handlers(hd);
    if (tl == NULL) {
        DELIMCC_ERROR_ABORT(
            "handler_split_at: empty handler chain for label=%lu\n",
            (unsigned long)l);
    }
    while (tl != NULL && tl->id != l)
        tl = tl->next;
    if (tl == NULL) {
        Handler *it = hd;
        int depth = 0;
        DELIMCC_ERROR("handler_split_at: label=%lu not found, chain=",
                      (unsigned long)l);
        while (it != NULL && depth < 16) {
            DELIMCC_ERROR("[id=%lu,btm=%p]->", (unsigned long)it->id,
                          it->stack_btm);
            it = it->next;
            depth++;
        }
        DELIMCC_ERROR("%s\n", it == NULL ? "nil" : "...");
        abort();
    }
    // The resume handler below the boundary remains live until resume
    // returns and restores its saved handler chain.
    handlers_store(tl->next);
    tl->next = NULL;
    *head = hd;
    *tail = tl;
}

// longjmp to the head handler. Useful for `cont_resume`.
__noinline static void *
handler_head_longjmp(int arg, ContinuationBoundaryLabel expected) {
    Handler *cur = handlers_load();
    if (cur == NULL || cur->id != expected || cur->stack_btm != NULL) {
        DELIMCC_ERROR_ABORT(
            "handler_head_longjmp: expected resume handler id=%lu, "
            "got head=%p head_id=%lu stack_btm=%p\n",
            (unsigned long)expected, (void *)cur,
            cur == NULL ? 0UL : (unsigned long)cur->id,
            cur == NULL ? NULL : cur->stack_btm);
    }
#if defined(SCALANATIVE_GC_HELIX)
    scalanative_helix_prune_stack_roots_below((uintptr_t)&cur->buf);
#if defined(HELIX_MULTISHOT_RETURN_BARRIERS)
    scalanative_helix_on_stack_switch();
#endif
#endif
    return _lh_longjmp(cur->buf, arg);
}

// =============================
// Continuation exception escape state (shared by the exception backends)

static SN_ThreadLocal struct ContinuationExceptionHandler
    continuation_exception_handler = {NULL, NULL};

void scalanative_continuation_exception_handler_set(
    struct ContinuationExceptionHandler handler) {
    continuation_exception_handler = handler;
}
struct ContinuationExceptionHandler
scalanative_continuation_exception_handler() {
    return continuation_exception_handler;
}

extern void *scalanative_continuation_exception_to_failure(Exception exception);

bool scalanative_continuation_has_boundary_escape(void) {
    Handler *head = handlers_load();
    return head != NULL && (head->stack_btm != NULL || head->result != NULL);
}

bool scalanative_continuation_has_escape_target(void) {
    if (continuation_exception_handler.env != NULL &&
        continuation_exception_handler.exception_slot != NULL) {
        return true;
    }
    return scalanative_continuation_has_boundary_escape();
}

int scalanative_continuation_exception_escape(Exception exception) {
    Handler *head = handlers_load();
    if (head == NULL || (head->stack_btm == NULL && head->result == NULL))
        return 0;

    void *failure = scalanative_continuation_exception_to_failure(exception);

    if (head->stack_btm == NULL) {
        volatile void **result_slot = (volatile void **)head->result;
        if (result_slot == NULL)
            return 0;
        *result_slot = failure;
    } else {
        head->result = failure;
        // Jumping to a boundary handler bypasses the normal pop path, so we
        // must unlink it first to avoid leaking stale handlers in TLS.
        handlers_store(head->next);
    }

#if defined(SCALANATIVE_GC_HELIX)
    scalanative_helix_prune_stack_roots_below((uintptr_t)&head->buf);
#if defined(HELIX_MULTISHOT_RETURN_BARRIERS)
    scalanative_helix_on_stack_switch();
#endif
#endif
    _lh_longjmp(head->buf, 1);
    __builtin_unreachable();
}

// =============================

// Assigned allocation function. Should not be modified after `init`.
static ContinuationAllocFn *continuation_alloc_fn;

#if defined(SCALANATIVE_USING_CPP_EXCEPTIONS) || defined(_WIN32)
extern void scalanative_terminate_handler_install(void);
#endif

/* Non-zero inside a multi-shot boundary, whose frames might be relocated */
int scalanative_continuation_in_boundary(void) {
    return handlers_load() != NULL;
}

#ifdef HELIX_MULTISHOT_SF
static void *helix_multishot_resolve_blob(const void *blob_payload,
                                          size_t byte_length);
#elif defined(PRECISE_STACK_MULTISHOT)
static void *ps_multishot_resolve_blob(const void *blob_payload,
                                       size_t byte_length);
#endif

void scalanative_continuation_multishot_init(ContinuationAllocFn *alloc_f) {
    if (alloc_f == NULL)
        DELIMCC_ERROR_ABORT(
            "scalanative_continuation_multishot_init: alloc_f is NULL\n");

    continuation_alloc_fn = alloc_f;
    atomic_init(&label_count, 0);
#ifdef HELIX_MULTISHOT_SF
    scalanative_helix_multishot_register_blob_resolver(
        helix_multishot_resolve_blob);
#elif defined(PRECISE_STACK_MULTISHOT)
#if defined(SCALANATIVE_GC_COMMIX)
    CommixPreciseStack_RegisterMultishotBlobResolver(ps_multishot_resolve_blob);
#else
    ImmixPreciseStack_RegisterMultishotBlobResolver(ps_multishot_resolve_blob);
#endif
#endif
}

void scalanative_continuation_multishot_handlers_reset(void) {
    handlers_store(NULL);
}

NO_SANITIZE
__returnstwice void *
__continuation_boundary_impl(void **btm, ContinuationBody *body, void *arg) {
    // debug_printf("Boundary btm is %p\n", btm);
    volatile void *body_arg = arg;

    // allocate handlers and such
    volatile ContinuationBoundaryLabel label = next_label_count();
    Handler h = {
        .id = label,
        .stack_btm = btm,
        .result = NULL,
    };
    debug_printf("Setting up result slot at %p, header = %p\n", &h.result, &h);
    ContinuationBoundaryLabel l = h.id;
    handler_push(&h);

    // setjmp and call
    if (_lh_setjmp(h.buf) == 0) {
        h.result = body(l, (void *)body_arg);
        handler_pop(label);
    }
    return (void *)h.result;
}

// boundary : BoundaryFn -> Result
// Result MUST BE HEAP ALLOCATED
void *scalanative_continuation_multishot_boundary(ContinuationBody *body,
                                                  void *arg)
    __attribute__((disable_tail_calls)) {
    volatile void *boundary_arg = arg;
    return _lh_boundary_entry(body, (void *)boundary_arg);
}

// ========== SUSPENDING ===========

struct Continuation {
    ptrdiff_t size;
    void *stack_top;

    Handler *handlers;

    volatile void **return_slot;
    lh_jmp_buf buf;

    /* When non-NULL, the heap block for this continuation's stack fragment
     * (carrier stack overflow). Layout: [heap_stack_fragment,
     * +HEAP_FRAGMENT_SLACK, +size]; the copied fragment is at block+slack so
     * the resumed code can grow the stack into the slack.
     * Allocated via continuation_alloc_fn(alloc_arg) so GC can reclaim it;
     * no free. heap_fragment_alloc_size is the allocation size (0 if not
     * heap). */
    void *heap_stack_fragment;
    size_t heap_fragment_alloc_size;

    /* alloc_arg passed at suspend; used at resume to allocate
     * heap_stack_fragment via continuation_alloc_fn (non-moving GC). */
    void *alloc_arg;

#if defined(HELIX_MULTISHOT_SF) || defined(PRECISE_STACK_MULTISHOT)
    /* Magic tag plus byte offsets from `continuation` for inline
     * SFS_FLAG_INLINE_PAYLOAD header and copied stack payload inside the
     * movable BlobArray. Zero when inactive (falls back to `stack[]`). */
    uint64_t helix_sfs_magic;
    size_t helix_sfs_offset;
    size_t helix_sfs_payload_offset;
#endif

    char stack[];
};

#ifdef HELIX_MULTISHOT_SF
static inline void *continuation_sfs_ptr(const Continuation *c) {
    return (c->helix_sfs_offset != 0U)
               ? (void *)((uintptr_t)c + c->helix_sfs_offset)
               : NULL;
}

static inline char *continuation_payload_ptr(const Continuation *c) {
    return (c->helix_sfs_payload_offset != 0U)
               ? (char *)((uintptr_t)c + c->helix_sfs_payload_offset)
               : (char *)c->stack;
}

static void *helix_multishot_resolve_blob(const void *blob_payload,
                                          size_t byte_length) {
    if (blob_payload == NULL || byte_length < sizeof(Continuation)) {
        return NULL;
    }
    if (((uintptr_t)blob_payload % _Alignof(Continuation)) != 0U) {
        return NULL;
    }
    const Continuation *c = (const Continuation *)blob_payload;
    if (c->helix_sfs_magic != HELIX_MS_SFS_MAGIC ||
        c->helix_sfs_offset == 0U || c->helix_sfs_payload_offset == 0U ||
        c->size <= 0 || (size_t)c->size > (size_t)UINT32_MAX) {
        return NULL;
    }
    size_t expected_hdr = (offsetof(Continuation, stack) + 15U) & ~(size_t)15U;
    size_t sfs_pay_rel = scalanative_helix_multishot_sfs_payload_offset();
    if (sfs_pay_rel == 0U || c->helix_sfs_offset != expected_hdr ||
        sfs_pay_rel > SIZE_MAX - c->helix_sfs_offset ||
        c->helix_sfs_payload_offset != c->helix_sfs_offset + sfs_pay_rel) {
        return NULL;
    }
    /* Reject trailing bytes too: CalcBufferSize returns headerOffset + payload
     * with no trailing padding, and MultiShotContinuation allocates that exact
     * BlobArray size. */
    if (c->helix_sfs_payload_offset > byte_length ||
        (size_t)c->size != byte_length - c->helix_sfs_payload_offset) {
        return NULL;
    }
    void *sfs = (void *)((uintptr_t)c + c->helix_sfs_offset);
    if (!scalanative_helix_multishot_sfs_validate_inline(
            sfs, sfs_pay_rel, (uint32_t)c->size)) {
        return NULL;
    }
    return sfs;
}
#elif defined(PRECISE_STACK_MULTISHOT)
static inline void *continuation_sfs_ptr(const Continuation *c) {
    return (c->helix_sfs_offset != 0U)
               ? (void *)((uintptr_t)c + c->helix_sfs_offset)
               : NULL;
}

static inline char *continuation_payload_ptr(const Continuation *c) {
    return (c->helix_sfs_payload_offset != 0U)
               ? (char *)((uintptr_t)c + c->helix_sfs_payload_offset)
               : (char *)c->stack;
}

static bool ps_multishot_sfs_validate_inline(const void *sfs,
                                             size_t expected_pay_rel,
                                             uint32_t expected_payload_size) {
    if (sfs == NULL || expected_pay_rel == 0U ||
        expected_payload_size == 0U ||
        expected_pay_rel > (size_t)INTPTR_MAX) {
        return false;
    }
    const StackFrameSlice *slice = (const StackFrameSlice *)sfs;
    uint32_t flags = (uint32_t)SFS_LOAD_ACQUIRE(&slice->flags);
    if ((flags & SFS_FLAG_INLINE_PAYLOAD) == 0U ||
        (flags & SFS_STATE_MASK) != SFS_STATE_PUBLISHED ||
        (flags & SFS_FLAG_IMMUTABLE) != 0U) {
        return false;
    }
    if (slice->payloadRef != (intptr_t)expected_pay_rel ||
        slice->payloadSizeBytes != expected_payload_size) {
        return false;
    }
    return true;
}

static bool ps_multishot_sfs_capture(void *sfs, const void *payload,
                                     size_t stack_size, const void *jmpbuf,
                                     size_t jmpbuf_size) {
    if (sfs == NULL || payload == NULL || jmpbuf == NULL ||
        stack_size == 0U || stack_size > (size_t)UINT32_MAX ||
        jmpbuf_size < PS_MS_JMPBUF_SIZE) {
        return false;
    }
    const uint8_t *jb = (const uint8_t *)jmpbuf;
    uintptr_t resumeIP = 0U;
    memcpy(&resumeIP, jb + PS_MS_JMPBUF_PC_OFFSET, sizeof(resumeIP));
    if (SFS_StripCodePtr(resumeIP) == (uintptr_t)0U) {
        return false;
    }
    uintptr_t csrSlots[REFMAP_MAX_CSR_REGS];
    memset(csrSlots, 0, sizeof(csrSlots));
    for (uint32_t r = 0U; r < PS_MS_CSR_COUNT; ++r) {
        memcpy(&csrSlots[r], jb + kPsMsCsrOffsets[r], sizeof(uintptr_t));
    }
    StackFrameSlice *slice = (StackFrameSlice *)sfs;
    memset(slice, 0, sizeof(*slice));
    int rc = StackSliceDelimccMultishot_CaptureAfterMemcpy(
        slice, (uintptr_t)payload, (uint32_t)stack_size,
        resumeIP, PS_MS_CSR_MASK, csrSlots, NULL, NULL, NULL);
    return (rc == REFMAP_OK);
}

static void *ps_multishot_resolve_blob(const void *blob_payload,
                                       size_t byte_length) {
    if (blob_payload == NULL || byte_length < sizeof(Continuation)) {
        return NULL;
    }
    if (((uintptr_t)blob_payload % _Alignof(Continuation)) != 0U) {
        return NULL;
    }
    const Continuation *c = (const Continuation *)blob_payload;
    if (c->helix_sfs_magic != SN_MS_SFS_MAGIC ||
        c->helix_sfs_offset == 0U || c->helix_sfs_payload_offset == 0U ||
        c->size <= 0 || (size_t)c->size > (size_t)UINT32_MAX) {
        return NULL;
    }
    size_t expected_hdr = (offsetof(Continuation, stack) + 15U) & ~(size_t)15U;
    size_t sfs_pay_rel = StackSliceDelimccMultishot_PayloadOffset(0U);
    if (sfs_pay_rel == 0U || c->helix_sfs_offset != expected_hdr ||
        sfs_pay_rel > SIZE_MAX - c->helix_sfs_offset ||
        c->helix_sfs_payload_offset != c->helix_sfs_offset + sfs_pay_rel) {
        return NULL;
    }
    if (c->helix_sfs_payload_offset > byte_length ||
        (size_t)c->size != byte_length - c->helix_sfs_payload_offset) {
        return NULL;
    }
    void *sfs = (void *)((uintptr_t)c + c->helix_sfs_offset);
    if (!ps_multishot_sfs_validate_inline(sfs, sfs_pay_rel, (uint32_t)c->size)) {
        return NULL;
    }
    return sfs;
}
#endif

static inline int
continuation_contains_stack_address(const Continuation *continuation,
                                    const void *p) {
    uintptr_t addr = (uintptr_t)p;
    uintptr_t stack_top = (uintptr_t)continuation->stack_top;
    uintptr_t stack_end = stack_top + (uintptr_t)continuation->size;
    // Pre-prologue spill area: on x86-64 the red zone extends 128 bytes below
    // RSP; on ARM64 there is no red zone but callee-save spills can create
    // pointers slightly below the captured top.
    const uintptr_t below_slack = 256;
    // Frame pointer chain and spilled references: saved FP or callee-saved
    // regs can point several frames above the captured fragment. Under VT
    // contention (many migrations) false negatives cause SIGBUS (C1); use a
    // large margin so stack-derived pointers are rebased after carrier
    // migration.
    const uintptr_t above_slack = 16384;
    return addr >= (stack_top - below_slack) &&
           addr <= (stack_end + above_slack);
}

static inline ptrdiff_t continuation_address_diff(const void *to,
                                                  const void *from) {
    uintptr_t to_addr = (uintptr_t)to;
    uintptr_t from_addr = (uintptr_t)from;
    if (to_addr >= from_addr)
        return (ptrdiff_t)(to_addr - from_addr);
    else
        return -((ptrdiff_t)(from_addr - to_addr));
}

static inline void *continuation_rebase_ptr(const void *p, const void *old_base,
                                            const void *new_base) {
    if (p == NULL)
        return NULL;
    uintptr_t p_addr = (uintptr_t)p;
    uintptr_t old_addr = (uintptr_t)old_base;
    uintptr_t new_addr = (uintptr_t)new_base;
    return (void *)(new_addr + (p_addr - old_addr));
}

/** Clamp pointer to [frag_lo, frag_lo + frag_size]. Used when resuming to a
 * heap-allocated fragment so rebased pointers (e.g. from above_slack) don't
 * point past the end of the fragment. */
static inline void *clamp_ptr_to_fragment(void *p, void *frag_lo,
                                          ptrdiff_t frag_size) {
    if (p == NULL)
        return NULL;
    uintptr_t lo = (uintptr_t)frag_lo;
    uintptr_t hi = lo + (uintptr_t)frag_size;
    uintptr_t a = (uintptr_t)p;
    if (a < lo)
        return (void *)lo;
    if (a > hi)
        return (void *)hi;
    return p;
}

// False when the boundary of `label` was entered on another stack than the
// running one, so the frames up to it are not contiguous: a one-shot boundary
// was entered in between, or the caller was resumed onto a heap fragment and
// the boundary belongs to its resumer.
bool scalanative_continuation_multishot_on_current_stack(
    ContinuationBoundaryLabel label) {
    // A resume handler has no stack_btm; the boundaries above it belong to
    // the continuation being resumed, the ones below to whoever resumed it.
    bool belowResume = false;
    Handler *it = handlers_load();
    while (it != NULL && it->id != label) {
        belowResume |= it->stack_btm == NULL;
        it = it->next;
    }
    // A missing label is reported by suspend.
    if (it == NULL || it->stack_btm == NULL)
        return true;
    uintptr_t top = (uintptr_t)currentThreadInfo.stackTop;
    uintptr_t bottom = (uintptr_t)currentThreadInfo.stackBottom;
    uintptr_t boundary = (uintptr_t)it->stack_btm;
    uintptr_t sp = (uintptr_t)_lh_get_sp();
    if (top == 0 || bottom == 0)
        return true;
    // Resumed onto a heap fragment, which the bounds do not describe: only
    // its own boundaries are contiguous with the running frames.
    if (sp < top || sp > bottom)
        return !belowResume;
    return top <= boundary && boundary <= bottom;
}

#ifdef _WIN32
extern size_t scalanative_StackOverflowGuards_size(void);
#endif

// False when resuming here would copy the continuation into the guard region.
// Elsewhere such a resume runs on a heap fragment, but Windows does not unwind
// exceptions through frames outside of the stack in the TEB.
bool scalanative_continuation_multishot_fits(Continuation *continuation) {
#ifdef _WIN32
    ThreadInfo *info = scalanative_currentThreadInfo();
    uintptr_t top = (uintptr_t)info->stackTop;
    uintptr_t sp = (uintptr_t)_lh_get_sp();
    // the guard pages, then the frame of __continuation_resume_impl
    uintptr_t reserve = scalanative_StackOverflowGuards_size() + 16 * 1024;
    return top == 0 ||
           (sp > top && sp - top > (uintptr_t)continuation->size + reserve);
#else
    return true;
#endif
}

// Whether a boundary or a resume of this thread is in progress on the stack
// [low, high]. A handler is a local of the frame that pushed it, so a resume
// onto a heap fragment is found through the frame that called it.
static bool handler_in(void *low, void *high) {
    uintptr_t lo = (uintptr_t)low, hi = (uintptr_t)high;
    for (Handler *it = handlers_load(); it != NULL; it = it->next) {
        uintptr_t self = (uintptr_t)it;
        uintptr_t boundary = (uintptr_t)it->stack_btm;
        if ((lo <= self && self <= hi) || (lo <= boundary && boundary <= hi))
            return true;
    }
    return false;
}

// For the one-shot runtime, which is not always linked together with this
// one: lets it refuse to suspend a stack that holds a multi-shot boundary,
// whose handler would stay behind on this thread.
void *scalanative_continuation_multishot_boundary_probe(void) {
    return (void *)handler_in;
}

// suspend[T, R] : BoundaryLabel[T] -> T -> R
NO_SANITIZE
void *scalanative_continuation_multishot_suspend(ContinuationBoundaryLabel b,
                                                 SuspendFn *f, void *arg,
                                                 void *alloc_arg)
    __attribute__((disable_tail_calls)) {
    volatile void *suspend_arg = arg;
    volatile void *suspend_alloc_arg = alloc_arg;
    void *stack_top = _lh_get_sp();
    Handler *head, *tail;
    handler_split_at(b, &head, &tail);
    if (tail->stack_btm == NULL) {
        DELIMCC_ERROR_ABORT(
            "continuation_suspend: split tail is resume handler "
            "(label=%lu, head=%p, tail=%p)\n",
            (unsigned long)b, (void *)head, (void *)tail);
    }
    uintptr_t stack_top_addr = (uintptr_t)stack_top;
    uintptr_t stack_btm_addr = (uintptr_t)tail->stack_btm;
    if (stack_btm_addr < stack_top_addr) {
        DELIMCC_ERROR_ABORT(
            "continuation_suspend: invalid stack bounds "
            "(label=%lu, top=%p, btm=%p, head=%p, tail=%p, tls_head=%p)\n",
            (unsigned long)b, stack_top, tail->stack_btm, (void *)head,
            (void *)tail, (void *)handlers_load());
        Handler *it = handlers_load();
        int depth = 0;
        while (it != NULL && depth < 16) {
            DELIMCC_ERROR(
                "handler[%d]: id=%lu addr=%p stack_btm=%p result=%p next=%p\n",
                depth, (unsigned long)it->id, (void *)it, it->stack_btm,
                it->result, (void *)it->next);
            it = it->next;
            depth += 1;
        }
    }
    ptrdiff_t stack_size = (ptrdiff_t)(stack_btm_addr - stack_top_addr);
    // set up the continuation
#ifdef HELIX_MULTISHOT_SF
    size_t sfs_hdr_offset = (offsetof(Continuation, stack) + 15U) & ~(size_t)15U;
    size_t sfs_pay_rel = scalanative_helix_multishot_sfs_payload_offset();
    size_t sfs_buf_size =
        (stack_size > 0 && sfs_pay_rel != 0U)
            ? scalanative_helix_multishot_sfs_buffer_size((size_t)stack_size)
            : 0U;
    size_t alloc_bytes = (sfs_buf_size != 0U)
                             ? (sfs_hdr_offset + sfs_buf_size)
                             : (sizeof(Continuation) + (size_t)stack_size);
    Continuation *continuation =
        continuation_alloc_fn((unsigned long)alloc_bytes,
                              (void *)suspend_alloc_arg);
    continuation->helix_sfs_magic = 0ULL;
    continuation->helix_sfs_offset = 0U;
    continuation->helix_sfs_payload_offset =
        (sfs_buf_size != 0U) ? (sfs_hdr_offset + sfs_pay_rel) : 0U;
#elif defined(PRECISE_STACK_MULTISHOT)
    size_t sfs_hdr_offset = (offsetof(Continuation, stack) + 15U) & ~(size_t)15U;
    size_t sfs_pay_rel = StackSliceDelimccMultishot_PayloadOffset(0U);
    size_t sfs_buf_size =
        (stack_size > 0 && (size_t)stack_size <= (size_t)UINT32_MAX &&
         sfs_pay_rel != 0U)
            ? StackSliceDelimccMultishot_CalcBufferSize((uint32_t)stack_size, 0U)
            : 0U;
    size_t alloc_bytes = (sfs_buf_size != 0U)
                             ? (sfs_hdr_offset + sfs_buf_size)
                             : (sizeof(Continuation) + (size_t)stack_size);
    Continuation *continuation =
        continuation_alloc_fn((unsigned long)alloc_bytes,
                              (void *)suspend_alloc_arg);
    continuation->helix_sfs_magic = 0ULL;
    continuation->helix_sfs_offset = 0U;
    continuation->helix_sfs_payload_offset =
        (sfs_buf_size != 0U) ? (sfs_hdr_offset + sfs_pay_rel) : 0U;
#else
    Continuation *continuation = continuation_alloc_fn(
        sizeof(Continuation) + stack_size, (void *)suspend_alloc_arg);
#endif
    continuation->stack_top = stack_top;
    continuation->handlers = head;
    continuation->size = stack_size;
    continuation->heap_stack_fragment = NULL;
    continuation->heap_fragment_alloc_size = 0;
    continuation->alloc_arg = (void *)suspend_alloc_arg;
#if defined(HELIX_MULTISHOT_RETURN_BARRIERS)
    // The copy needs the return addresses, not those of traps
    scalanative_helix_on_stack_switch();
#endif
#if defined(HELIX_MULTISHOT_SF) || defined(PRECISE_STACK_MULTISHOT)
    memcpy(continuation_payload_ptr(continuation), continuation->stack_top,
           continuation->size);
#else
    memcpy(continuation->stack, continuation->stack_top, continuation->size);
#endif

    // set up return value slot
    volatile void *ret_val = NULL;
    continuation->return_slot = &ret_val;

    // we will be back...
    if (_lh_setjmp(continuation->buf) == 0) {
#ifdef HELIX_MULTISHOT_SF
        if (sfs_buf_size != 0U) {
            void *ms_sfs = (void *)((uintptr_t)continuation + sfs_hdr_offset);
            if (scalanative_helix_multishot_sfs_capture(
                    ms_sfs, continuation_payload_ptr(continuation),
                    (size_t)continuation->size, continuation->buf,
                    ASM_JMPBUF_SIZE)) {
                continuation->helix_sfs_offset = sfs_hdr_offset;
                continuation->helix_sfs_magic = HELIX_MS_SFS_MAGIC;
            }
        }
#elif defined(PRECISE_STACK_MULTISHOT)
        if (sfs_buf_size != 0U) {
            void *ms_sfs = (void *)((uintptr_t)continuation + sfs_hdr_offset);
            if (ps_multishot_sfs_capture(
                    ms_sfs, continuation_payload_ptr(continuation),
                    (size_t)continuation->size, continuation->buf,
                    ASM_JMPBUF_SIZE)) {
                continuation->helix_sfs_offset = sfs_hdr_offset;
                continuation->helix_sfs_magic = SN_MS_SFS_MAGIC;
            }
        }
#endif
        /*
         * Execute the suspend callback with the captured boundary chain
         * temporarily reinstalled. This allows nested suspend points in the
         * callback to find the boundary label instead of observing only the
         * resume handler.
         */
        handler_install(head, tail);
        // assign it to the handler's return value
        tail->result = f(continuation, (void *)suspend_arg);

        Handler *split_head = NULL;
        Handler *split_tail = NULL;
        handler_split_at(b, &split_head, &split_tail);
        if (split_head != head || split_tail != tail) {
            DELIMCC_ERROR_ABORT(
                "continuation_suspend: unexpected handler chain "
                "after callback (label=%lu, expected head=%p tail=%p, "
                "got head=%p tail=%p)\n",
                (unsigned long)b, (void *)head, (void *)tail,
                (void *)split_head, (void *)split_tail);
        }

        debug_printf("Putting result %p to slot %p, header = %p\n",
                     tail->result, tail->result, tail);
#if defined(SCALANATIVE_GC_HELIX)
        scalanative_helix_prune_stack_roots_below((uintptr_t)&tail->buf);
#if defined(HELIX_MULTISHOT_RETURN_BARRIERS)
        scalanative_helix_on_stack_switch();
#endif
#endif
        return _lh_longjmp(tail->buf, 1);
    } else {
        // We're back, ret_val should be populated.
        return (void *)ret_val;
    }
}

#ifdef _WIN32
// Frames save the registers of their callers, the frame pointer among them,
// which Windows frames with exception handlers always use. The saved ones
// that point into the fragment are moved with it. The unwind info tells where
// each frame saved them, starting from the point of suspend in `buf`, up to
// the bottom frame, which returns to `stop`. It does not tell their types: as
// in jmpbuf_fix, an integer equal to an address of the fragment moves too.
static void rebase_saved_registers(lh_jmp_buf buf, void *old_top,
                                   ptrdiff_t size, void *new_top, void *stop) {
    uintptr_t old_lo = (uintptr_t)old_top, old_hi = old_lo + size;
    uintptr_t new_lo = (uintptr_t)new_top, new_hi = new_lo + size;
    CONTEXT ctx = {0};
#if defined(__x86_64__)
    // The order of the integer registers in CONTEXT.
    enum { RBX = 3, RSP = 4, RBP = 5, RSI = 6, RDI = 7, R12 = 12 };
    DWORD64 *regs = &ctx.Rax;
    ctx.Rip = (DWORD64)buf[10];
    regs[RBX] = (DWORD64)buf[1];
    regs[RSP] = (DWORD64)buf[2];
    regs[RBP] = (DWORD64)buf[3];
    regs[RSI] = (DWORD64)buf[4];
    regs[RDI] = (DWORD64)buf[5];
    for (int i = 0; i < 4; i++)
        regs[R12 + i] = (DWORD64)buf[6 + i];
#define pc_of(ctx) ((ctx).Rip)
#define sp_of(ctx) ((ctx).Rsp)
#define saved_count 16
#define saved_slot(ptrs, i) ((ptrs).IntegerContext[i])
#define saved_reg(ctx, i) ((&(ctx).Rax)[i])
#elif defined(__aarch64__)
    for (int i = 0; i < 10; i++)
        ctx.X[19 + i] = (DWORD64)buf[1 + i];
    ctx.Fp = (DWORD64)buf[11];
    ctx.Lr = (DWORD64)buf[12];
    ctx.Sp = (DWORD64)buf[13];
    ctx.Pc = ctx.Lr;
#define pc_of(ctx) ((ctx).Pc)
#define sp_of(ctx) ((ctx).Sp)
    // X19..X28, Fp and Lr, in the same order in both structures.
#define saved_count 12
#define saved_slot(ptrs, i) ((&(ptrs).X19)[i])
#define saved_reg(ctx, i) ((&(ctx).X[19])[i])
#endif
    while (pc_of(ctx) != (DWORD64)stop && sp_of(ctx) >= new_lo &&
           sp_of(ctx) < new_hi) {
        DWORD64 image;
        PRUNTIME_FUNCTION fn = RtlLookupFunctionEntry(pc_of(ctx), &image, NULL);
        if (fn == NULL)
            DELIMCC_ERROR_ABORT("rebase_saved_registers: no unwind info for "
                                "%p\n",
                                (void *)pc_of(ctx));
        KNONVOLATILE_CONTEXT_POINTERS saved = {0};
        PVOID handlerData;
        DWORD64 establisher;
        RtlVirtualUnwind(UNW_FLAG_NHANDLER, image, pc_of(ctx), fn, &ctx,
                         &handlerData, &establisher, &saved);
        for (int i = 0; i < saved_count; i++) {
            DWORD64 *slot = saved_slot(saved, i);
            uintptr_t at = (uintptr_t)slot;
            if (slot != NULL && at >= new_lo && at < new_hi &&
                *slot >= old_lo && *slot <= old_hi) {
                *slot = *slot - old_lo + new_lo;
                saved_reg(ctx, i) = *slot;
            }
        }
    }
#undef pc_of
#undef sp_of
#undef saved_count
#undef saved_slot
#undef saved_reg
}
#endif

#if (defined(__aarch64__) || defined(__x86_64__)) && !defined(_WIN32)
// stack_btm - this is the frame record {fp, lr} of `_lh_boundary_entry`
#define BOUNDARY_FRAME_RECORD_OFFSET (BOUNDARY_LR_OFFSET + 8)
#endif

#ifdef SCALANATIVE_FRAME_POINTERS
/* Rebases the chain of copied frame records, which still link the old copy,
 * from `record` up to `bottom`. Stops at a link that does not point higher
 * into the fragment, e.g. past a frame without a frame record: frames above
 * it keep frame pointers into the old copy. Returns whether it got to
 * `bottom`. */
static bool rebase_frame_records(void **record, void *low, void **bottom,
                                 ptrdiff_t diff) {
    if ((uintptr_t)record < (uintptr_t)low)
        return false;
    while (record < bottom) {
        uintptr_t next = (uintptr_t)record[0] + diff;
        if (next <= (uintptr_t)record || next > (uintptr_t)bottom ||
            (next & (sizeof(void *) - 1)) != 0)
            return false;
        record = record[0] = (void **)next;
    }
    return record == bottom;
}
#endif

#if defined(SCALANATIVE_FRAME_POINTERS) && defined(BOUNDARY_FRAME_RECORD_OFFSET)
/* Whether the frame records from the caller's one link up to the boundary
 * `label`, so that resuming can rebase them all. Not after a frame without a
 * frame record that reuses the frame pointer register, e.g. of a library:
 * it would restore its caller's frame pointer into the old copy. */
NO_SANITIZE __attribute__((noinline)) bool
scalanative_continuation_multishot_frames_linked(
    ContinuationBoundaryLabel label) {
    Handler *it = handlers_load();
    while (it != NULL && it->id != label)
        it = it->next;
    // A missing boundary is reported by suspend
    if (it == NULL || it->stack_btm == NULL)
        return true;
    uintptr_t bottom = (uintptr_t)it->stack_btm - BOUNDARY_FRAME_RECORD_OFFSET;
    uintptr_t record = (uintptr_t)__builtin_frame_address(0);
    while (record < bottom) {
        uintptr_t next = *(uintptr_t *)record;
        if (next <= record || next > bottom ||
            (next & (sizeof(void *) - 1)) != 0)
            return false;
        record = next;
    }
    return record == bottom;
}
#else
bool scalanative_continuation_multishot_frames_linked(
    ContinuationBoundaryLabel label) {
    return true;
}
#endif

/* Extra bytes below the copied fragment when using heap fallback, so the
 * resumed code can push new frames without SIGBUS. */
#define HEAP_FRAGMENT_SLACK ((size_t)(64 * 1024))

// Resumes the continuation to [tail - size, tail), returning to `ret_addr`.
// `ret_fp`, the resumer's frame pointer, is passed on 64-bit outside Windows.
NO_SANITIZE
void __continuation_resume_impl(void *tail, Continuation *continuation,
                                void *out, void *ret_addr, void *ret_fp) {
    // Allocate all values up front so we know how many to deal with.
    Handler *h_tail, *h_head; // new handler chain
    ptrdiff_t diff;           // pointer difference and stack size
    void *target;             // our target stack
    void **new_return_slot;   // new return slot
    lh_jmp_buf return_buf;
    int use_heap = 0;

    target = (void *)((uintptr_t)tail - (uintptr_t)continuation->size);
    diff = continuation_address_diff(target, continuation->stack_top);

    /* Avoid placing the continuation fragment in the guard region. If the
     * carrier stack has no room (target < stackBottom), use a heap-allocated
     * fragment (reused from continuation->heap_stack_fragment or newly
     * allocated via continuation_alloc_fn). When we later resume on a
     * carrier with enough stack, set heap_stack_fragment = NULL so the GC
     * can reclaim it (no free; allocator is non-moving GC). */
    {
        ThreadInfo *ti = scalanative_currentThreadInfo();
        use_heap = 0;
        if (ti->stackTop != NULL && ti->stackBottom != NULL) {
            uintptr_t lo = (uintptr_t)ti->stackTop;
            uintptr_t hi = (uintptr_t)ti->stackBottom;
            if (lo > hi) {
                uintptr_t t = lo;
                lo = hi;
                hi = t;
            }
            use_heap = ((uintptr_t)target < lo || (uintptr_t)target >= hi);
        }
        if (use_heap) {
            size_t need = (size_t)continuation->size + HEAP_FRAGMENT_SLACK;
            if (continuation->heap_stack_fragment != NULL &&
                continuation->heap_fragment_alloc_size >= need) {
                target = (char *)continuation->heap_stack_fragment +
                         HEAP_FRAGMENT_SLACK;
            } else {
                /* Drop old fragment (GC will reclaim); alloc via same
                 * allocator as continuation so GC is aware. */
                continuation->heap_stack_fragment = NULL;
                continuation->heap_fragment_alloc_size = 0;
                void *block = continuation_alloc_fn((unsigned long)need,
                                                    continuation->alloc_arg);
                if (block == NULL) {
                    DELIMCC_ERROR_ABORT(
                        "__continuation_resume_impl: continuation_alloc_fn("
                        "%lu) failed for heap fallback; carrier stack "
                        "overflow\n",
                        (unsigned long)need);
                }
                continuation->heap_stack_fragment = block;
                continuation->heap_fragment_alloc_size = need;
                target = (char *)block + HEAP_FRAGMENT_SLACK;
            }
            diff = continuation_address_diff(target, continuation->stack_top);
        } else {
            continuation->heap_stack_fragment = NULL;
            continuation->heap_fragment_alloc_size = 0;
        }
    }

    // set up stuff
    memcpy(return_buf, continuation->buf, ASM_JMPBUF_SIZE);

#if !defined(__i386__) // 32 bit platforms don't have an alignment restriction?
    assert((diff & 15) == 0);
#endif
    debug_printf(
        "diff is %td, stack (size = %td) goes %p~%p -> %p~%p | original "
        "cont = %p [%p]\n",
        diff, continuation->size, continuation->stack_top,
        (void *)((uintptr_t)continuation->stack_top +
                 (uintptr_t)continuation->size),
        target, tail, continuation, continuation->stack);
#define fixed_addr(X)                                                          \
    continuation_rebase_ptr((const void *)(X), continuation->stack_top, target)
/* When resuming to a heap fragment, rebased pointers can land outside the
 * fragment (e.g. continuation_contains_stack_address uses above_slack);
 * clamp so we never store a pointer past the end of the fragment. */
#define fixed_addr_clamped(X)                                                  \
    (use_heap                                                                  \
         ? clamp_ptr_to_fragment(fixed_addr(X), target, continuation->size)    \
         : (fixed_addr(X)))
#define fix_addr(X) X = fixed_addr_clamped(X)
/**
 * Fix stack-derived registers in the saved jmp buffer.
 *
 * Besides SP/FP, some general-purpose callee-saved registers may also hold
 * stack-derived pointers (for example addresses of locals spilled across
 * calls). After stack relocation we must rebase any such values.
 */
#define jmpbuf_fix_slot_if_stack_addr(buf, offset)                             \
    do {                                                                       \
        void *saved_reg = (buf)[(offset)];                                     \
        if (saved_reg != NULL &&                                               \
            continuation_contains_stack_address(continuation, saved_reg)) {    \
            (buf)[(offset)] = fixed_addr_clamped(saved_reg);                   \
        }                                                                      \
    } while (0)

#if defined(__aarch64__)
#if defined(__APPLE__) || defined(_WIN32)
/* x18 is the platform register on Apple and Windows (per-thread TLS base).
   It must never be saved, restored, or rebased across carrier threads.
   setjmp.S keeps slot 0 reserved for layout compatibility, but leaves x18
   untouched there and stores x19 at slot 1. */
#define jmpbuf_fix_general_registers(buf)                                      \
    do {                                                                       \
        /* slot 0 = x18: intentionally skipped on Apple */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 1);  /* x19 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 2);  /* x20 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 3);  /* x21 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 4);  /* x22 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 5);  /* x23 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 6);  /* x24 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 7);  /* x25 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 8);  /* x26 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 9);  /* x27 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 10); /* x28 */                    \
    } while (0)
#else
/* Non-Apple ARM64: x18 may be a general-purpose callee-saved register. */
#define jmpbuf_fix_general_registers(buf)                                      \
    do {                                                                       \
        jmpbuf_fix_slot_if_stack_addr((buf), 0);  /* x18 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 1);  /* x19 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 2);  /* x20 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 3);  /* x21 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 4);  /* x22 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 5);  /* x23 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 6);  /* x24 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 7);  /* x25 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 8);  /* x26 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 9);  /* x27 */                    \
        jmpbuf_fix_slot_if_stack_addr((buf), 10); /* x28 */                    \
    } while (0)
#endif
#elif defined(__x86_64__) &&                                                   \
    (defined(__linux__) || defined(__APPLE__) || defined(__FreeBSD__) ||       \
     defined(__OpenBSD__) || defined(__NetBSD__))
#define jmpbuf_fix_general_registers(buf)                                      \
    do {                                                                       \
        jmpbuf_fix_slot_if_stack_addr((buf), 1); /* rbx */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 4); /* r12 */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 5); /* r13 */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 6); /* r14 */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 7); /* r15 */                     \
    } while (0)
#elif defined(__i386__) && (defined(__linux__) || defined(__APPLE__))
#define jmpbuf_fix_general_registers(buf)                                      \
    do {                                                                       \
        jmpbuf_fix_slot_if_stack_addr((buf), 1); /* ebx */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 2); /* edi */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 3); /* esi */                     \
    } while (0)
#elif defined(__x86_64__) && defined(_WIN64)
#define jmpbuf_fix_general_registers(buf)                                      \
    do {                                                                       \
        jmpbuf_fix_slot_if_stack_addr((buf), 0); /* rdx */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 1); /* rbx */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 4); /* rsi */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 5); /* rdi */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 6); /* r12 */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 7); /* r13 */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 8); /* r14 */                     \
        jmpbuf_fix_slot_if_stack_addr((buf), 9); /* r15 */                     \
    } while (0)
#else
#define jmpbuf_fix_general_registers(buf) ((void)0)
#endif

/* Rebase stack-derived values in the jmp_buf. SP and FP are always adjusted;
 * callee-saved GPRs are rebased only if they fall in the continuation stack
 * range. The LR/PC slot must NEVER be rebased (C3: it is a code address). */
#define jmpbuf_fix(buf)                                                        \
    do {                                                                       \
        fix_addr((buf)[JMPBUF_STACK_POINTER_OFFSET]);                          \
        jmpbuf_fix_slot_if_stack_addr((buf), JMPBUF_FRAME_POINTER_OFFSET);     \
        jmpbuf_fix_general_registers((buf));                                   \
    } while (0)
    // clone the handler chain, with fixes.
    h_head = h_tail = (Handler *)fixed_addr_clamped(continuation->handlers);
    jmpbuf_fix(return_buf);
    // copy and fix the remaining information in the continuation
    new_return_slot = (void **)fixed_addr_clamped(continuation->return_slot);
    // install the memory
#ifdef HELIX_MULTISHOT_SF
    {
        const void *src_payload = continuation_payload_ptr(continuation);
        void *ms_sfs = continuation_sfs_ptr(continuation);
        bool ms_copy_guarded = false;
        if (ms_sfs != NULL) {
            ms_copy_guarded = scalanative_helix_multishot_sfs_begin_resume_copy(
                ms_sfs, &src_payload, continuation->buf, return_buf,
                ASM_JMPBUF_SIZE);
            if (!ms_copy_guarded) {
                fprintf(stderr,
                        "delimcc_multishot: failed to acquire resume-copy "
                        "guard for active StackFrameSlice; aborting to avoid "
                        "torn stack copy\n");
                abort();
            }
        }
        memcpy(target, src_payload, continuation->size);
        if (ms_copy_guarded) {
            scalanative_helix_multishot_sfs_end_resume_copy(ms_sfs);
        }
    }
#elif defined(PRECISE_STACK_MULTISHOT)
    {
        const void *src_payload = continuation_payload_ptr(continuation);
        void *ms_sfs = continuation_sfs_ptr(continuation);
        bool ms_copy_guarded = false;
        if (ms_sfs != NULL) {
            uintptr_t livePayload = 0U;
            uintptr_t relocatedRegs[REFMAP_MAX_CSR_REGS];
            uint16_t csrMask = 0U;
            memset(relocatedRegs, 0, sizeof(relocatedRegs));
            if (StackSliceDelimccMultishot_BeginResumeCopy(
                    (StackFrameSlice *)ms_sfs, &livePayload, relocatedRegs,
                    REFMAP_MAX_CSR_REGS, &csrMask) == REFMAP_OK) {
                if (livePayload != 0U) {
                    src_payload = (const void *)livePayload;
                }
                const uint8_t *origJb = (const uint8_t *)continuation->buf;
                uint8_t *outJb = (uint8_t *)return_buf;
                for (uint32_t r = 0U; r < PS_MS_CSR_COUNT; ++r) {
                    if ((csrMask & (uint16_t)(1U << r)) != 0U &&
                        kPsMsCsrOffsets[r] + sizeof(uintptr_t) <=
                            ASM_JMPBUF_SIZE) {
                        uintptr_t origVal = 0U;
                        memcpy(&origVal, origJb + kPsMsCsrOffsets[r],
                               sizeof(uintptr_t));
                        if (relocatedRegs[r] != origVal) {
                            memcpy(outJb + kPsMsCsrOffsets[r],
                                   &relocatedRegs[r], sizeof(uintptr_t));
                        }
                    }
                }
                ms_copy_guarded = true;
            } else {
                fprintf(stderr,
                        "delimcc_multishot: failed to acquire resume-copy "
                        "guard for active StackFrameSlice; aborting to avoid "
                        "torn stack copy\n");
                abort();
            }
        }
        memcpy(target, src_payload, continuation->size);
        if (ms_copy_guarded) {
            (void)StackSliceDelimccMultishot_EndResumeCopy(
                (StackFrameSlice *)ms_sfs);
        }
    }
#else
    memcpy(target, continuation->stack, continuation->size);
#endif
    /* Do not rewrite arbitrary stack words here.
     * Rewriting non-pointer values that happen to look like stack addresses can
     * corrupt frame data under heavy continuation churn. */
    // fix the handlers in cont->stack (continuation_rebase_ptr preserves NULL)
    for (;;) {
        fix_addr(h_tail->result);
        if (h_tail->stack_btm != NULL) {
            if (continuation_contains_stack_address(continuation,
                                                    h_tail->stack_btm)) {
                fix_addr(h_tail->stack_btm);
            } else {
                /* stack_btm was from another stack (e.g. stale from
                 * same-carrier prior run). Rebase would produce a wrong value;
                 * clamp to the high end of the new fragment so it is in-range
                 * and won't cause SIGBUS when the resumed code uses it. */
                h_tail->stack_btm =
                    (char *)target + (uintptr_t)continuation->size;
            }
        }
        jmpbuf_fix(h_tail->buf);
        if (h_tail->next != NULL) {
            h_tail->next = (Handler *)fixed_addr_clamped(h_tail->next);
            h_tail = h_tail->next;
        } else
            break;
    }
    // install the handlers and fix the return buf
    handler_install(h_head, h_tail);

    // set return value for the return slot (must be non-null; suspend always
    // sets continuation->return_slot)
    if (new_return_slot == NULL) {
        DELIMCC_ERROR_ABORT("__continuation_resume_impl: return_slot is null "
                            "(continuation=%p)\n",
                            (void *)continuation);
    }
    *new_return_slot = out;
    // fix the return address of the bottom of our new stack fragment.
    *(void **)((char *)target + continuation->size - BOUNDARY_LR_OFFSET) =
        ret_addr;
#ifdef BOUNDARY_FRAME_RECORD_OFFSET
    // and link its frame record to the resumer's
    void **bottom = (void **)((char *)target + continuation->size -
                              BOUNDARY_FRAME_RECORD_OFFSET);
    bottom[0] = ret_fp;
#endif
#ifdef SCALANATIVE_FRAME_POINTERS
    // Only reported: foreign code in the fragment may keep no frame records
    bool rebased = rebase_frame_records(
        (void **)return_buf[JMPBUF_FRAME_POINTER_OFFSET], target, bottom, diff);
    if (!rebased)
        debug_printf("continuation %p: frame records not rebased up to the "
                     "boundary\n",
                     (void *)continuation);
    (void)rebased;
#endif
#ifdef _WIN32
    rebase_saved_registers(return_buf, continuation->stack_top,
                           continuation->size, target, ret_addr);
#endif
#if defined(HELIX_MULTISHOT_RETURN_BARRIERS)
    scalanative_helix_on_stack_switch();
#endif
    _lh_longjmp(return_buf, 1);
#undef fixed_addr
#undef fixed_addr_clamped
#undef fix_addr
#undef jmpbuf_fix_slot_if_stack_addr
#undef jmpbuf_fix_general_registers
#undef jmpbuf_fix
}

void *scalanative_continuation_multishot_resume(Continuation *continuation,
                                                void *out) {
    /*
     * Why we need a setjmp/longjmp.
     *
     * `resume` stack doesn't know which registers are changed, and so we
     * basically need to save all of them. setjmp/longjmp-ing to the same place
     * is the easiest way to do so.
     *
     * Why we need a Handler.
     *
     * Resumed computation might suspend on a parent, and mess up the setjmp
     * buffer that way.
     *
     * Exception escape: when the resumed body throws and unwinding returns
     * _URC_END_OF_STACK, the exception backend longjmps here. Handlers can nest
     * across nested resume calls, so we must restore the previous handler
     * (instead of blindly clearing TLS) on both normal and exceptional paths.
     */
    volatile Exception caught = NULL;
    jmp_buf exception_env;
    volatile Handler *saved_handlers = handlers_load();
    volatile ContinuationBoundaryLabel label = 0;
    volatile int resume_handler_pushed = 0;
    ContinuationExceptionHandler previous_exception_handler =
        scalanative_continuation_exception_handler();
    if (SN_CONTINUATION_SETJMP(exception_env) != 0) {
        if (resume_handler_pushed) {
            handlers_store((Handler *)saved_handlers);
            resume_handler_pushed = 0;
        }
        scalanative_continuation_exception_handler_set(
            previous_exception_handler);
        return scalanative_continuation_exception_to_failure(caught);
    }
#if defined(SCALANATIVE_USING_CPP_EXCEPTIONS) || defined(_WIN32)
    scalanative_terminate_handler_install();
#endif
    ContinuationExceptionHandler exception_handler = {
        .env = &exception_env, .exception_slot = (Exception *)&caught};
    scalanative_continuation_exception_handler_set(exception_handler);

    volatile void *resume_out = out;
    volatile void *result = NULL; // we need to force the compiler to re-read
    // this from stack every time.
    label = next_label_count();
    Handler h = {.id = label, .result = &result, .stack_btm = NULL};
    handler_push(&h);
    resume_handler_pushed = 1;
    if (_lh_setjmp(h.buf) == 0) {
#if defined(HELIX_MULTISHOT_RETURN_BARRIERS)
    scalanative_helix_on_stack_switch();
#endif
        result = _lh_resume_entry(continuation->size, continuation,
                                  (void *)resume_out);
        handler_head_longjmp(1, label);
    }
    handlers_store((Handler *)saved_handlers);
    resume_handler_pushed = 0;
    scalanative_continuation_exception_handler_set(
        previous_exception_handler); /* normal return path */

    return (void *)result;
}

#endif
