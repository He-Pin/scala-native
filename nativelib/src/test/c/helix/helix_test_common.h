// Shared declarations, runtime stubs, RTTIs, and barrier helpers for the
// modular Helix GC C test suite.
#ifndef HELIX_TEST_COMMON_H
#define HELIX_TEST_COMMON_H

#ifdef NDEBUG
#error "Helix GC C tests rely on assert(); build without -DNDEBUG."
#endif

#ifndef HELIX_TEST_HAS_TSAN
#if defined(__SANITIZE_THREAD__)
#define HELIX_TEST_HAS_TSAN 1
#elif defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define HELIX_TEST_HAS_TSAN 1
#endif
#endif
#endif

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#include <windows.h>
#define setenv(name, value, overwrite) _putenv_s((name), (value))
#endif

// Comprehensive unit, algorithmic, concurrency, and long-running soak test
// suite for Helix GC (Group-wise Concurrent Copying Generational GC).
//
// Build & run into target/Debug/ or target/Release/.

#define _GNU_SOURCE
#include <assert.h>
#include <errno.h>
#include <pthread.h>
#include <setjmp.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef _WIN32
#include <sys/wait.h>
#include <unistd.h>
#endif
#ifdef __linux__
#include <sched.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#if defined(__has_include)
#if __has_include(<linux/membarrier.h>)
#include <linux/membarrier.h>
#endif
#endif
#ifndef PR_SET_VMA
#define PR_SET_VMA 0x53564d41
#endif
#ifndef PR_SET_VMA_ANON_NAME
#define PR_SET_VMA_ANON_NAME 0
#endif
#ifndef MEMBARRIER_CMD_QUERY
#define MEMBARRIER_CMD_QUERY 0
#endif
#ifndef MEMBARRIER_CMD_PRIVATE_EXPEDITED
#define MEMBARRIER_CMD_PRIVATE_EXPEDITED (1 << 3)
#endif
#ifndef MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED
#define MEMBARRIER_CMD_REGISTER_PRIVATE_EXPEDITED (1 << 4)
#endif
#endif

#include "objectHeader.h"
#include "nativeThreadTLS.h"
#include "stackOverflowGuards.h"
#include "staticRoots.h"
#include "gc/shared/GCConfig.h"
#include "gc/shared/ScalaNativeGC.h"
#include "gc/shared/GCHooks.h"
#include "gc/shared/Parsing.h"
#include "gc/shared/Time.h"
#include "gc/helix/HelixConstants.h"
#include "gc/helix/HelixObject.h"
#include "gc/helix/HelixBitmap.h"
#include "gc/helix/HelixPolicy.h"
#include "gc/helix/HelixVerify.h"
#include "gc/helix/HelixCRDT.h"
#include "gc/helix/HelixRegion.h"
#include "gc/helix/HelixGrouping.h"
#include "gc/helix/HelixHeap.h"
#include "gc/helix/HelixBarrier.h"
#include "gc/helix/HelixMutator.h"
#include "gc/helix/HelixSimd.h"
#include "gc/helix/HelixSynchronizer.h"
#ifdef __APPLE__
// Ordering invariant: `<mach/task.h>` must not be included earlier in any test
// TU, and all Mach headers that reference `thread_t`/`semaphore_t`/
// `thread_create` must stay inside this rename window so they never collide
// with Scala Native's GC typedefs.
#define thread_t sn_mach_thread_t
#define semaphore_t sn_mach_semaphore_t
#define thread_create sn_mach_thread_create
#include <mach/mach_init.h>
#include <mach/mach_vm.h>
#include <mach/task.h>
#include <mach/vm_statistics.h>
#undef thread_create
#undef thread_t
#undef semaphore_t
#endif
#include "gc/helix/HelixCollector.h"
#include "gc/helix/HelixHeapDump.h"
#include "gc/helix/HelixAssist.h"
#include "gc/helix/HelixCollectorInternal.h"

// =============================================================================
// Shared runtime stubs & test harness globals
// =============================================================================
extern SN_ThreadLocal jmp_buf *oomCatchBuf;
extern SN_ThreadLocal void *oomCaughtError;
extern SN_ThreadLocal bool oomCaughtWasFallback;
extern SN_ThreadLocal bool oomCaughtWasStallTimeout;
// Runs inside the mock error constructor, after its allocation.
extern void (*oomWhileCreatingError)(void);
extern uint64_t mockFallbackOomSentinel;
extern uint64_t mockFallbackStallTimeoutOomSentinel;

extern SN_ThreadLocal void *mockCurrentThread;
extern SN_ThreadLocal void *mockCurrentNativeThread;
extern SN_ThreadLocal void *mockCurrentLockStack;

// =============================================================================
// Synthetic test object types & RTTIs
// =============================================================================
typedef struct TestNode {
    ObjectHeader header;
    HelixRef_t next;
    HelixRef_t aux;
    uint64_t magic;
    uint64_t id;
    uint64_t payload[4];
} TestNode;

typedef struct TestWeakRef {
    ObjectHeader header;
    HelixRef_t referent;
    uint64_t tag;
} TestWeakRef;

typedef struct TestQueuedRef {
    ObjectHeader header;
    HelixRef_t referent;
    HelixRef_t nextReference;
    HelixRef_t payloadNode;
    uint64_t cleanId;
} TestQueuedRef;

typedef struct TestRawPtrHolder {
    ObjectHeader header;
    void *rawPtr;
    uint64_t tag;
} TestRawPtrHolder;

typedef struct MockSuspendedStacks {
    ObjectHeader header;
    void *capturedStackBuf;
    uint64_t markedInCycle;
} MockSuspendedStacks;

typedef struct MockCapturedStack {
    uintptr_t words[16];
    _Atomic(uint_fast64_t) markedIn;
    uint_fast64_t capturedIn;
    uintptr_t *extraWords;
    size_t extraWordCount;
    bool skipScan;
    bool emptyRange;
} MockCapturedStack;

extern Rtti *nodeRtti;
extern Rtti *objArrayRtti;
extern Rtti *byteArrayRtti;
extern Rtti *blobArrayRtti;
extern Rtti *weakRefRtti;
extern Rtti *softRefRtti;
extern Rtti *phantomRefRtti;
extern Rtti *humongousWeakRefRtti;
extern Rtti *rawPtrHolderRtti;
extern Rtti *suspendedStacksRtti;
extern Rtti *emptyObjRtti;
extern Rtti *charArrayRtti;

extern atomic_int weakCallbackCount;
extern atomic_uint_fast64_t mockVThreadTracerCalls;
extern bool startupLazyInvariantsVerified;

void initTestRttis(void);
TestNode *allocNode(uint64_t id);
void verifyNode(const TestNode *n, uint64_t expectedId);
void testWeakCallback(void);
void scrubStackFrame(void);
void test61ScrubStack(void);
void mockVThreadStackTracer(void **fields, GC_ScanRangeFn *scan, void *ctx);
void quiesceBgGcBegin(void);
void quiesceBgGcEnd(void);
void dirtyAndDiscardLifecycles(void);
void verifyStartupLazyInvariantsImmediatelyAfterInit(void);

#if UINTPTR_MAX == UINT64_MAX
// Whether `enc` refers to a static object: neither to the heap nor to an entry
// of the off-heap table.
static inline bool helixTestIsStaticEnc(uint32_t enc) {
#ifdef SCALANATIVE_HELIX_COMPRESSED_ZERO_BASE
    return enc != 0U && enc < HELIX_COMPRESSED_HEAP_MIN_ENC;
#else
    return enc >= HELIX_COMPRESSED_STATIC_TAG &&
           enc < HELIX_COMPRESSED_OFFHEAP_TAG;
#endif
}
#endif

static inline void *helixTestAlignedCalloc(size_t align, size_t bytes) {
    const size_t rounded = ((bytes + align - 1U) / align) * align;
    void *p = aligned_alloc(align, rounded);
    assert(p != NULL);
    memset(p, 0, bytes);
    return p;
}

static inline HelixHeap *helixTestAllocZeroedHeap(void) {
    return (HelixHeap *)helixTestAlignedCalloc(_Alignof(HelixHeap),
                                               sizeof(HelixHeap));
}

typedef __typeof__(&scalanative_GC_helix_load_barrier) HelixTestLoadBarrier;

#ifdef HELIX_LVB_KEEPS_REGISTERS
// Calls a load barrier like the generated code does: only %rax, %r11 and the
// vector registers may change. The stack is aligned as the ABI wants it.
static inline void *helixTestCallLoadBarrier(HelixTestLoadBarrier barrier,
                                             void *ref, void *slot) {
    void *result;
    uint64_t rcx = 0x1111111111111111ULL, rdx = 0x2222222222222222ULL;
    uint64_t rsi = (uint64_t)(uintptr_t)slot, rdi = (uint64_t)(uintptr_t)ref;
    register uint64_t r8 __asm__("r8") = 0x8888888888888888ULL;
    register uint64_t r9 __asm__("r9") = 0x9999999999999999ULL;
    register uint64_t r10 __asm__("r10") = 0xAAAAAAAAAAAAAAAAULL;
    __asm__ volatile("movq %%rsp, %%r12\n\t"
                     "subq $128, %%rsp\n\t"
                     "andq $-16, %%rsp\n\t"
                     "callq *%%rax\n\t"
                     "movq %%r12, %%rsp"
                     : "=a"(result), "+c"(rcx), "+d"(rdx), "+S"(rsi), "+D"(rdi),
                       "+r"(r8), "+r"(r9), "+r"(r10)
                     : "0"(barrier)
                     : "r11", "r12", "cc", "memory", "xmm0", "xmm1", "xmm2",
                       "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9",
                       "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
    uint64_t r8After = r8, r9After = r9, r10After = r10;
    assert(rcx == 0x1111111111111111ULL && rdx == 0x2222222222222222ULL);
    assert(rsi == (uint64_t)(uintptr_t)slot);
    assert(rdi == (uint64_t)(uintptr_t)ref);
    assert(r8After == 0x8888888888888888ULL);
    assert(r9After == 0x9999999999999999ULL);
    assert(r10After == 0xAAAAAAAAAAAAAAAAULL);
    return result;
}
#else
static inline void *helixTestCallLoadBarrier(HelixTestLoadBarrier barrier,
                                             void *ref, void *slot) {
    return barrier(ref, slot);
}
#endif

// Raw (barrier-free) compressed/wide field slot helpers for STW/setup checks.
static inline void *helixRawLoadField(const void *slot) {
    return (void *)HelixSlot_Load((void *)slot, false, memory_order_acquire);
}
static inline void helixRawStoreField(void *slot, const void *val) {
    HelixSlot_Store(slot, false, (uintptr_t)val, memory_order_release);
}

// Simulated LLVM-lowered wide reference load (stack/custom root / wide field)
static inline void *helixLoadWideRef(_Atomic(uintptr_t) *slot) {
    void *val = (void *)atomic_load_explicit(slot, memory_order_acquire);
    uintptr_t off = (uintptr_t)val - scalanative_GC_helix_heap_base;
    if (off < scalanative_GC_helix_heap_size) {
        size_t rIdx = off >> scalanative_GC_helix_region_shift;
        if (atomic_load_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_cset_table[rIdx],
                memory_order_relaxed) != 0) {
            val = scalanative_GC_helix_load_barrier_wide(val, (void *)slot);
        }
    }
    return val;
}

static inline void *helixLoadWideRefNonAtomic(uintptr_t *slot) {
    return helixLoadWideRef((_Atomic(uintptr_t) *)slot);
}

// Simulated LLVM-lowered wide reference store (SATB + store + Card)
static inline void helixStoreWideRef(_Atomic(uintptr_t) *slot, void *val) {
    if (atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
            memory_order_acquire) != 0) {
        scalanative_GC_helix_satb_barrier_wide((void *)slot);
    }
    atomic_store_explicit(slot, (uintptr_t)val, memory_order_release);
    if (val != NULL) {
        uintptr_t off = (uintptr_t)slot - scalanative_GC_helix_heap_base;
        if (off < scalanative_GC_helix_heap_size) {
            size_t cardIdx = off >> HELIX_CARD_SHIFT;
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_card_table[cardIdx],
                1, memory_order_relaxed);
        }
    }
}

static inline void helixStoreWideRefNonAtomic(uintptr_t *slot, void *val) {
    helixStoreWideRef((_Atomic(uintptr_t) *)slot, val);
}

#ifdef SCALANATIVE_HELIX_COMPRESSED_REFS
static inline void *helixLoadFieldRef(_Atomic(uint32_t) *slot) {
    uint32_t enc = atomic_load_explicit(slot, memory_order_acquire);
    void *val = (void *)HelixCompressed_Decode(enc);
    uintptr_t off = (uintptr_t)val - scalanative_GC_helix_heap_base;
    if (off < scalanative_GC_helix_heap_size) {
        size_t rIdx = off >> scalanative_GC_helix_region_shift;
        if (atomic_load_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_cset_table[rIdx],
                memory_order_relaxed) != 0) {
            val = scalanative_GC_helix_load_barrier(val, (void *)slot);
        }
    }
    return val;
}

static inline void *helixLoadFieldRefNonAtomic(uint32_t *slot) {
    return helixLoadFieldRef((_Atomic(uint32_t) *)slot);
}

static inline void helixStoreFieldRef(_Atomic(uint32_t) *slot, void *val) {
    if (atomic_load_explicit(
            (_Atomic(uint8_t) *)&scalanative_GC_helix_marking_active,
            memory_order_acquire) != 0) {
        scalanative_GC_helix_satb_barrier((void *)slot);
    }
    uint32_t enc = HelixCompressed_Encode((uintptr_t)val);
    atomic_store_explicit(slot, enc, memory_order_release);
    if (val != NULL) {
        uintptr_t off = (uintptr_t)slot - scalanative_GC_helix_heap_base;
        if (off < scalanative_GC_helix_heap_size) {
            size_t cardIdx = off >> HELIX_CARD_SHIFT;
            atomic_store_explicit(
                (_Atomic(uint8_t) *)&scalanative_GC_helix_card_table[cardIdx],
                1, memory_order_relaxed);
        }
    }
}

static inline void helixStoreFieldRefNonAtomic(uint32_t *slot, void *val) {
    helixStoreFieldRef((_Atomic(uint32_t) *)slot, val);
}

#define helixLoadRef(slot)                                                     \
    _Generic((slot),                                                           \
        _Atomic(uint32_t) *: helixLoadFieldRef,                                \
        uint32_t *: helixLoadFieldRefNonAtomic,                                \
        _Atomic(uintptr_t) *: helixLoadWideRef,                                \
        uintptr_t *: helixLoadWideRefNonAtomic)(slot)

#define helixStoreRef(slot, val)                                               \
    _Generic((slot),                                                           \
        _Atomic(uint32_t) *: helixStoreFieldRef,                               \
        uint32_t *: helixStoreFieldRefNonAtomic,                               \
        _Atomic(uintptr_t) *: helixStoreWideRef,                               \
        uintptr_t *: helixStoreWideRefNonAtomic)((slot), (val))
#else
#define helixLoadRef(slot)                                                     \
    _Generic((slot),                                                           \
        _Atomic(uintptr_t) *: helixLoadWideRef,                                \
        uintptr_t *: helixLoadWideRefNonAtomic)(slot)

#define helixStoreRef(slot, val)                                               \
    _Generic((slot),                                                           \
        _Atomic(uintptr_t) *: helixStoreWideRef,                               \
        uintptr_t *: helixStoreWideRefNonAtomic)((slot), (val))
#endif

static inline void raiseTestDirtyLimit(HelixRegion *r, uintptr_t minDirty) {
    uintptr_t cur = atomic_load_explicit(&r->dirtyLimit, memory_order_relaxed);
    while (cur < minDirty) {
        if (atomic_compare_exchange_weak_explicit(
                &r->dirtyLimit, &cur, minDirty, memory_order_release,
                memory_order_relaxed)) {
            break;
        }
    }
}

// =============================================================================
// Modular test suite entrypoints (executed in order by helix_test_main.c)
// =============================================================================
void test_bitmap(void);
void test_crdt(void);
void test_grouping(void);
void test_plab_undo_retire_dirty_limit_and_active_young_verify(void);
void test_young_gc_and_pinning(void);
void test_old_group_gc_and_crdt(void);
void test_barriers_cas_and_arraycopy(void);
void test_humongous_and_weak_refs(void);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
void test_multithreaded_online_soak(void);
#endif
void test_virtual_thread_support(void);
void test_compact_object_headers(void);
void test_compact_strings_support(void);
void test_pr5082_signals_and_async_weakref_callback(void);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
void test_pr5766_lockfree_mutator_admit(void);
#endif
void test_pr5792_alignment_workstack_and_recoverable_oom(void);
void test_lazy_slice_zeroing_and_pinned_young_tenuring(void);
void test_intragroup_pinned_old_region_updates_peer_refs(void);
void test_concurrent_weak_reference_processing(void);
void test_late_weak_reference_copy(void);
void test_tenuring_pinned_region_keeps_cards(void);
void test_header_identity_hash_and_active_copy_region_packing(void);
void test_adaptive_young_pacing_and_lvb_mid_path(void);
void test_v6_fast_alloc_layout_and_exact_metrics(void);
void test_double_card_table_swap_and_pinned_young_single_pass(void);
void test_green_tea_span_marking_and_simd(void);
void test_inplace_tenured_young_anchors_only_old_mark(void);
void test_old_group_linear_predrain_and_shared_tlab_snapshot(void);
void test_parallel_deferred_reclaim_and_multitb_region_sizing(void);
void test_root_filter_young_only_and_old_group(void);
void test_old_lvb_copy_queue_and_young_mark_separation(void);
void test_lp64_atomics_and_satb_livebitmap_filter(void);
void test_stats_exit_deadlock_and_races(void);
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
void test_corunning_young_during_old_phase1_mark(void);
#endif
void test_large_crosscard_old_array_and_crdt_race(void);
#ifndef _WIN32
void test_posix_fork_after_gc_and_active_flags(void);
#endif
void test_clone_barrier_weak_reference(void);
void test_old_weakref_to_pinned_young_keeps_card_dirty(void);
#ifndef _WIN32
void test_fork_recovery_materializing_and_non_cset_0b11(void);
#endif
void test_pointer_free_leaf_bypass(void);
void test_simd_swar_cards_and_active_prefix_sweep(void);
void test_preemptive_old_phase4_fullcore_young_gc(void);
void test_two_gear_cursor_and_humongous_work_span_balance(void);
void test_resumed_vt_prune_table_shrink_and_tail_decay(void);
void test_power_of_2_work_chunks_and_medium_tlab_bypass(void);
void test_striped_active_region_pool_and_anti_orphan_race(void);
void test_lowest_address_free_bitmaps_and_humongous_run(void);
void test_dynamic_tenuring_and_adaptive_tlab(void);
void test_full_stw_pin_aware_sweep_and_recycled_gaps(void);
void test_worker_slot_skew_oracle_and_cache_line_audit(void);
void test_phase4_delta_to_rset_demotion(void);
void test_stw_parallel_root_stealing_and_vt_young_clean_skip(void);
void test_roots_of_many_threads(void);
void test_young_promo_from_young_only_card_marks_old_delta(void);
void test_chasing_mode_lifecycle_and_emergency_reserve_cas(void);
void test_asymmetric_membarrier_safepoint_handshake(void);
void test_verified_evac_live_old_filter_and_fixed_cap_decay(void);
void test_round2_satb_corun_bridge_full_oom_and_compact_pacing(void);
void test_zeroed_blob_rescue_materialize_reserve_and_skip_escalation(void);
void test_satb_stale_slot_safety_and_humongous_reserve_protection(void);
void test_vt_unpark_old_satb_snapshot_and_signal_reentrant_admit(void);
void test_compressed_references_end_to_end(void);
void test_wave1_old_leaf_pin_dirty_forkjoin_chase_lev_and_array_slices(void);
void test_wave2a_sub1ms_stw_assist_copy_pool_and_deep_stack_chunking(void);
void test_wave2b0_verify_quarantine_stress_evac_race_jitter_and_policy(void);
void test_wave2b1_memory_control_cgroup_softmax_pretouch_and_epsilon(void);
void test_wave2b2_span_ring_simd_filter_checkmark_and_histogram(void);
void test_wave2b3_preclear_coalesce_16g_granularity_and_vmtags(void);
void test_wave2b3_medium_super_regions_and_new_simd(void);
void test_pr5430_runtime_class_pool_compressed_refs_and_roots(void);
void test_wave2b4_game_loop_pcore_reservation_and_frame_hint(void);
void test_wave31_pinned_young_tenure_tams_and_phase4_young_limit(void);
void test_wave31_step1_no_corpse_resurrection_and_array_slice_drain(void);
void test_wave31_near_cap_young_reserve_decay_guard_and_medium_copy_isolation(
    void);
void test_wave32_nommu_backing_store_arena_and_playdate_realloc(void);
void test_wave32_micro_regions_16k_32k_and_odd_rset_cards(void);
void test_boxed_interior_pointers_keep_young_medium_humongous_alive(void);
void test_workqueue_lockfree_mpsc_and_free_cache(void);
void test_wave_c3_striped_pinned_pool_and_probe_rehash(void);
void test_wave_c5_simd_freq_sketch_decay_and_grouping(void);
void test_wave_c4_window_climber_young_ratio_pacing(void);
void test_wave_c6_decay_wheel_pacer_and_cyclic_simd(void);
void test_wave_c7_verify_conservation_orphans_full_and_specials(void);
void test_wave_c8_stress_modes_and_rss_plateau_soak(void);
void test_req79_ttsp_budget_trim_and_crdt_stats(void);
void test_wave_k1b_idle_weak_ref_async_wakeup(void);
void test_wave_k2_streaming_reclaim_and_ondemand_steal(void);
void test_wave_k3_ragged_satb_soft_handshake(void);
void test_wave_k4_prefetch_pause_info_and_unified_yield(void);
void test_wave_d2_hprof_dump_and_pin_forensics(void);
void test_wave_d3_lazy_metadata_publish_race(void);
void test_stream_ttsp_admit_and_zero_cset_guards(void);
void test_live_bytes_cache_lsd_grouping_and_parallel_special_prune(void);
void test_hot_free_magazine_parallel_final_mark_and_old_batch_reclaim(void);
void test_async_signal_safe_crash_stack_walker(void);
void test_scoped_pin_and_movable_stable_ref(void);
void test_idle_periodic_monotonic_trace_and_shutdown(void);
void test_green_tea_live_fifo_overflow_pack_and_muzzy_priority(void);
void test_cas_witness_card_corpse_prune_and_special_raw_ptr_pin(void);
void test_trace_close_race_shutdown_flush_and_atomic_clear_cards(void);
void test_cas_expected_in_heap_usage_and_stage2_clean_zero(void);
void test_perfetto_trace_tlab_alloc_sampler_and_retention_forensics(void);
void test_relocation_forwarding_boundaries(void);
void test_medium_burst_pacing_grouping_satb_and_oldmark_accounting(void);
void test_native_memory_footprint_accounting_and_zero_leak_guard(void);
void test_separate_lockword_evac_hash_and_lock_linearizability(void);
void test_haf_decay_mimd_stripe_contraction_and_pressure_bypass(void);

void test_weakref_callback_outside_gc_entry_stack_boundary(void);
void test_finish_group_early_reclaim_and_card_merge_safety(void);
void test_explicit_pinned_regions_ignores_sibling_cycle_pins(void);
void test_alloc_stall_telemetry_and_async_old_handoff(void);
void test_exit_diagnostics_atexit_flush_and_fork_safety(void);
void test_demand_trap_arm_sse2_filter_and_young_oom_abort(void);
void test_page_centric_edge_buf_and_span_ring_assist(void);
void test_rtti_inline_ref_bitmap(void);
void test_starved_nursery_old_escalation_and_oom_bounds(void);
void test_lockdep_detects_cycles_recursion_and_boundary_leaks(void);
void test_nocache_slow_path_direct_through_concurrent(void);
void test_super_region_quad_swar_and_reclaim_contiguity(void);
void test_weighted_young_budget_and_fast_stw_rescue_scrub(void);
void test_young_full_scan_flag_and_cold_start_budget_safety(void);
void test_pinned_vt_convergence_root_gate_and_pthread_handoff(void);
void test_sched_seed_deterministic_tape_and_concurrent_gc(void);
void test_young_edge_queue_abort_and_shared_targets(void);
void test_young_small_survivors_of_every_kind(void);
void test_dead_special_cycles_and_deferred_roots(void);
void test_numa_striping_large_heap_delta_bundle_and_root_bitmap(void);
void test_greentea_peek_simd_prune_and_full_stw_span_unification(void);
void test_vt_old_prefix_skip_final_mark_fastpath_and_multirun_preempt(void);
void test_old_region_bitmap_fastpath_sparse_lookahead_and_range_simd(void);
void test_soft_phantom_cleaner_references_and_free_heapsize_clamp(void);
void test_stw_lpt_special_batch_and_proactive_tiny_young_guard(void);
void test_satb_fallback_and_cumulative_yc_csv_telemetry(void);
void test_stall_unmanaged_assist_cap_and_deferred_special_hash_rebuild(void);
void test_span_overflow_o1_pop_stw_relaxed_mark_and_neon_masks(void);
void test_continuous_cpu_capacity_and_oversubscription_scaling(void);
void test_elastic_square_wave_pacing_membalancer_pi_and_redline_snapback(void);
void test_elastic_pulse_cross_review_container_and_proportional_redline(void);
void test_container_awareness_dynamic_quota_ilp32_v1_and_concurrency(void);
void test_destructive_stress_simd_idle_prezero_and_clock_align(void);
void test_cloud_llc_domains_and_idle_old_thp_collapse(void);
void test_vt_pin_cache_prefetcher_and_tospace_reserve_conservation(void);
void test_vt_raw_deferred_old_roots_old_pin_cache_and_skipped_burst(void);
void test_perm_pin_old_early_trigger_and_anti_thrash(void);
void test_young_full_scan_tenured_old_linear_walk_fastpath(void);
void test_precise_range_scan_pointer_free_skip_and_mixed_rtti(void);
void test_linux_psi_cloud_pressure_sensing_and_thp_gating(void);
void test_live_container_cpu_bidirectional_scaling(void);
void test_crdt_non_old_filter_and_overflow_build_rset(void);
void test_old_group_snap_1c_anti_snowball(void);
void test_1000pct_pulse_tb_grow_humongous_redline_and_256c_budget(void);
void test_stw_parallel_window_b_and_high_concurrency_scaling(void);
void test_young_leaf_segregation_and_unchecked_perm_pin_old(void);
void test_direct_buffer_pool_external_pressure_and_fast_pin(void);
void test_raw_ptr_box_keeps_pinned_leaf_region(void);
void test_direct_page_store_3tier_simd_and_purge(void);
void test_young_eager_leaf_medium_and_humongous_reclamation(void);
void test_exact_pinned_non_leaf_young_tracing(void);

typedef struct HelixTestMockFrame {
    size_t pc;
    int byIpRc;
    const char *byIpSym;
    size_t byIpOffset;
    int procNameRc;
    const char *procNameSym;
    size_t procNameOffset;
} HelixTestMockFrame;

typedef void (*HelixTestUnwindStepHookFn)(int stepIndex);

void helixTestConfigureMockUnwind(const HelixTestMockFrame *frames,
                                  int frameCount,
                                  HelixTestUnwindStepHookFn stepHook);

extern void *scalanative_GC_helix_alloc_immortal(void *info, size_t size);
extern void *scalanative_GC_helix_alloc_pinned(void *info, size_t size);
extern void *scalanative_GC_helix_alloc_raw_ptr_box(void *info, size_t size);
extern void *scalanative_GC_helix_alloc_small_8(void *info);
extern void *scalanative_GC_helix_alloc_small_16(void *info);
extern void *scalanative_GC_helix_alloc_small_24(void *info);
extern void *scalanative_GC_helix_alloc_small_32(void *info);
extern void *scalanative_GC_helix_alloc_small_40(void *info);
extern void *scalanative_GC_helix_alloc_small_48(void *info);
extern void *scalanative_GC_helix_alloc_small_56(void *info);
extern void *scalanative_GC_helix_alloc_small_64(void *info);
extern void *scalanative_GC_helix_alloc_small_72(void *info);
extern void *scalanative_GC_helix_alloc_small_80(void *info);
extern void *scalanative_GC_helix_alloc_array_1(Rtti *info, size_t length);
extern void *scalanative_GC_helix_alloc_array_2(Rtti *info, size_t length);
extern void *scalanative_GC_helix_alloc_array_4(Rtti *info, size_t length);
extern void *scalanative_GC_helix_alloc_array_8(Rtti *info, size_t length);
extern void *scalanative_GC_helix_alloc_blob_array(Rtti *info, size_t length);
extern void *scalanative_GC_helix_copy_of_prim(Rtti *arrcls, void *srcObj,
                                               size_t srcPos, size_t copyLen,
                                               size_t newLen, size_t stride);
void test_size_specialized_alloc_and_copy_of_prim(void);

void test_stacktrace_signal_safe_formatter_and_fallback(void);
void test_pool_filter_recycled_gap_fastpath_and_ttsp_policy(void);
void test_offheap_raw_ptr_pin_evacuate_and_auto_unpin(void);
void test_live_filtered_verified_card_scan_and_fast_slice_walk(void);
void test_ultra_low_surv_weighted_cset_and_alloc_pinned(void);
void test_symmetric_cas_stale_expected_and_offheap_slots(void);
void test_reactive_alloc_stall_timeout_deadline_and_self_healing(void);
void test_asan_fake_stack_root_scanning(void);
void test_recompute_perm_pin_concurrent_raw_ptr_safety(void);
void test_full_stw_cset_dekker_and_unmanaged_pin_exclusion(void);
void test_weak_slot_regions_atomic_cas_concurrent_unmanaged(void);
void test_root_filter_stays_semantics_and_raw_ptr_follow(void);
void test_post_old_relief_softmax_reanchor_and_fresh_young_grow(void);
void test_per_age_survivor_retention_guard_and_backoff(void);
void test_micro_young_stw_fastpath_and_ultra_ephemeral_runway(void);
void test_uncompacted_pinned_eden_surv_and_immutable_raw_ptr_cache(void);
void test_promotion_clean_cards_and_parallel_f2a_prune(void);
void test_weakref_young_eager_rescue_dedup_and_verify(void);
void test_offheap_immutable_raw_ptr_prune_and_young_pin_bm_dirty(void);
void test_after_fork_young_pin_bm_dirty_and_window_b_weak_slots(void);
void test_unmanaged_lvb_buffer_safety_stw_stableroot_and_slice_queue(void);

#endif // HELIX_TEST_COMMON_H
