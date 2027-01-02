// Helix GC C test suite runner.
// Supports running all suites sequentially (default) or filtering by suite /
// test name (`--suite <name>`, `--filter <substr>`, `--profile`).
#include "helix_test_common.h"
#include "helix_test_statepoint.h"

typedef struct HelixTestEntry {
    const char *suite;
    const char *name;
    void (*fn)(void);
} HelixTestEntry;

static const HelixTestEntry kHelixTests[] = {
    // Core suite (Tests 1-16)
    {"core", "test_bitmap", test_bitmap},
    {"core", "test_crdt", test_crdt},
    {"core", "test_grouping", test_grouping},
    {"core", "test_plab_undo_retire_dirty_limit_and_active_young_verify",
     test_plab_undo_retire_dirty_limit_and_active_young_verify},
    {"core", "test_young_gc_and_pinning", test_young_gc_and_pinning},
    {"core", "test_old_group_gc_and_crdt", test_old_group_gc_and_crdt},
    {"core", "test_barriers_cas_and_arraycopy",
     test_barriers_cas_and_arraycopy},
    {"core", "test_humongous_and_weak_refs", test_humongous_and_weak_refs},
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {"core", "test_multithreaded_online_soak", test_multithreaded_online_soak},
#endif
    {"core", "test_virtual_thread_support", test_virtual_thread_support},
    {"core", "test_compact_object_headers", test_compact_object_headers},
    {"core", "test_compact_strings_support", test_compact_strings_support},
    {"core", "test_pr5082_signals_and_async_weakref_callback",
     test_pr5082_signals_and_async_weakref_callback},
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {"core", "test_pr5766_lockfree_mutator_admit",
     test_pr5766_lockfree_mutator_admit},
#endif
    {"core", "test_pr5792_alignment_workstack_and_recoverable_oom",
     test_pr5792_alignment_workstack_and_recoverable_oom},
    {"core", "test_lazy_slice_zeroing_and_pinned_young_tenuring",
     test_lazy_slice_zeroing_and_pinned_young_tenuring},
    {"core", "test_intragroup_pinned_old_region_updates_peer_refs",
     test_intragroup_pinned_old_region_updates_peer_refs},

    // Concurrency suite (Tests 17-36)
    {"concurrency", "test_concurrent_weak_reference_processing",
     test_concurrent_weak_reference_processing},
    {"concurrency", "test_late_weak_reference_copy",
     test_late_weak_reference_copy},
    {"concurrency", "test_tenuring_pinned_region_keeps_cards",
     test_tenuring_pinned_region_keeps_cards},
    {"concurrency", "test_header_identity_hash_and_active_copy_region_packing",
     test_header_identity_hash_and_active_copy_region_packing},
    {"concurrency", "test_adaptive_young_pacing_and_lvb_mid_path",
     test_adaptive_young_pacing_and_lvb_mid_path},
    {"concurrency", "test_v6_fast_alloc_layout_and_exact_metrics",
     test_v6_fast_alloc_layout_and_exact_metrics},
    {"concurrency", "test_double_card_table_swap_and_pinned_young_single_pass",
     test_double_card_table_swap_and_pinned_young_single_pass},
    {"concurrency", "test_green_tea_span_marking_and_simd",
     test_green_tea_span_marking_and_simd},
    {"concurrency", "test_inplace_tenured_young_anchors_only_old_mark",
     test_inplace_tenured_young_anchors_only_old_mark},
    {"concurrency", "test_old_group_linear_predrain_and_shared_tlab_snapshot",
     test_old_group_linear_predrain_and_shared_tlab_snapshot},
    {"concurrency", "test_parallel_deferred_reclaim_and_multitb_region_sizing",
     test_parallel_deferred_reclaim_and_multitb_region_sizing},
    {"concurrency", "test_root_filter_young_only_and_old_group",
     test_root_filter_young_only_and_old_group},
    {"concurrency", "test_old_lvb_copy_queue_and_young_mark_separation",
     test_old_lvb_copy_queue_and_young_mark_separation},
    {"concurrency", "test_lp64_atomics_and_satb_livebitmap_filter",
     test_lp64_atomics_and_satb_livebitmap_filter},
    {"concurrency", "test_stats_exit_deadlock_and_races",
     test_stats_exit_deadlock_and_races},
#ifdef SCALANATIVE_MULTITHREADING_ENABLED
    {"concurrency", "test_corunning_young_during_old_phase1_mark",
     test_corunning_young_during_old_phase1_mark},
#endif
    {"concurrency", "test_large_crosscard_old_array_and_crdt_race",
     test_large_crosscard_old_array_and_crdt_race},
#ifndef _WIN32
    {"concurrency", "test_posix_fork_after_gc_and_active_flags",
     test_posix_fork_after_gc_and_active_flags},
#endif
    {"concurrency", "test_clone_barrier_weak_reference",
     test_clone_barrier_weak_reference},
    {"concurrency", "test_old_weakref_to_pinned_young_keeps_card_dirty",
     test_old_weakref_to_pinned_young_keeps_card_dirty},
#ifndef _WIN32
    {"concurrency", "test_fork_recovery_materializing_and_non_cset_0b11",
     test_fork_recovery_materializing_and_non_cset_0b11},
#endif
    {"concurrency", "test_pointer_free_leaf_bypass",
     test_pointer_free_leaf_bypass},
    {"concurrency", "test_simd_swar_cards_and_active_prefix_sweep",
     test_simd_swar_cards_and_active_prefix_sweep},
    {"concurrency", "test_preemptive_old_phase4_fullcore_young_gc",
     test_preemptive_old_phase4_fullcore_young_gc},
    {"concurrency", "test_two_gear_cursor_and_humongous_work_span_balance",
     test_two_gear_cursor_and_humongous_work_span_balance},
    {"concurrency", "test_resumed_vt_prune_table_shrink_and_tail_decay",
     test_resumed_vt_prune_table_shrink_and_tail_decay},
    {"concurrency", "test_separate_lockword_evac_hash_and_lock_linearizability",
     test_separate_lockword_evac_hash_and_lock_linearizability},
    {"concurrency", "test_weakref_callback_outside_gc_entry_stack_boundary",
     test_weakref_callback_outside_gc_entry_stack_boundary},
    {"concurrency", "test_explicit_pinned_regions_ignores_sibling_cycle_pins",
     test_explicit_pinned_regions_ignores_sibling_cycle_pins},
    {"concurrency", "test_alloc_stall_telemetry_and_async_old_handoff",
     test_alloc_stall_telemetry_and_async_old_handoff},
    {"concurrency", "test_lockdep_detects_cycles_recursion_and_boundary_leaks",
     test_lockdep_detects_cycles_recursion_and_boundary_leaks},
    {"concurrency", "test_nocache_slow_path_direct_through_concurrent",
     test_nocache_slow_path_direct_through_concurrent},
    {"concurrency", "test_sched_seed_deterministic_tape_and_concurrent_gc",
     test_sched_seed_deterministic_tape_and_concurrent_gc},

    // Scaling suite (Tests 37-54)
    {"scaling", "test_power_of_2_work_chunks_and_medium_tlab_bypass",
     test_power_of_2_work_chunks_and_medium_tlab_bypass},
    {"scaling", "test_striped_active_region_pool_and_anti_orphan_race",
     test_striped_active_region_pool_and_anti_orphan_race},
    {"scaling", "test_lowest_address_free_bitmaps_and_humongous_run",
     test_lowest_address_free_bitmaps_and_humongous_run},
    {"scaling", "test_dynamic_tenuring_and_adaptive_tlab",
     test_dynamic_tenuring_and_adaptive_tlab},
    {"scaling", "test_full_stw_pin_aware_sweep_and_recycled_gaps",
     test_full_stw_pin_aware_sweep_and_recycled_gaps},
    {"scaling", "test_worker_slot_skew_oracle_and_cache_line_audit",
     test_worker_slot_skew_oracle_and_cache_line_audit},
    {"scaling", "test_phase4_delta_to_rset_demotion",
     test_phase4_delta_to_rset_demotion},
    {"scaling", "test_stw_parallel_root_stealing_and_vt_young_clean_skip",
     test_stw_parallel_root_stealing_and_vt_young_clean_skip},
    {"scaling", "test_roots_of_many_threads", test_roots_of_many_threads},
    {"scaling", "test_young_promo_from_young_only_card_marks_old_delta",
     test_young_promo_from_young_only_card_marks_old_delta},
    {"scaling", "test_chasing_mode_lifecycle_and_emergency_reserve_cas",
     test_chasing_mode_lifecycle_and_emergency_reserve_cas},
    {"scaling", "test_asymmetric_membarrier_safepoint_handshake",
     test_asymmetric_membarrier_safepoint_handshake},
    {"scaling", "test_verified_evac_live_old_filter_and_fixed_cap_decay",
     test_verified_evac_live_old_filter_and_fixed_cap_decay},
    {"scaling", "test_round2_satb_corun_bridge_full_oom_and_compact_pacing",
     test_round2_satb_corun_bridge_full_oom_and_compact_pacing},
    {"scaling",
     "test_zeroed_blob_rescue_materialize_reserve_and_skip_escalation",
     test_zeroed_blob_rescue_materialize_reserve_and_skip_escalation},
    {"scaling", "test_satb_stale_slot_safety_and_humongous_reserve_protection",
     test_satb_stale_slot_safety_and_humongous_reserve_protection},
    {"scaling", "test_vt_unpark_old_satb_snapshot_and_signal_reentrant_admit",
     test_vt_unpark_old_satb_snapshot_and_signal_reentrant_admit},
    {"scaling", "test_compressed_references_end_to_end",
     test_compressed_references_end_to_end},
    {"scaling",
     "test_wave1_old_leaf_pin_dirty_forkjoin_chase_lev_and_array_slices",
     test_wave1_old_leaf_pin_dirty_forkjoin_chase_lev_and_array_slices},

    // Verify & Policy suite (Tests 55-65)
    {"verify_policy",
     "test_wave2a_sub1ms_stw_assist_copy_pool_and_deep_stack_chunking",
     test_wave2a_sub1ms_stw_assist_copy_pool_and_deep_stack_chunking},
    {"verify_policy",
     "test_wave2b0_verify_quarantine_stress_evac_race_jitter_and_policy",
     test_wave2b0_verify_quarantine_stress_evac_race_jitter_and_policy},
    {"verify_policy",
     "test_wave2b1_memory_control_cgroup_softmax_pretouch_and_epsilon",
     test_wave2b1_memory_control_cgroup_softmax_pretouch_and_epsilon},
    {"verify_policy",
     "test_wave2b2_span_ring_simd_filter_checkmark_and_histogram",
     test_wave2b2_span_ring_simd_filter_checkmark_and_histogram},
    {"verify_policy",
     "test_wave2b3_preclear_coalesce_16g_granularity_and_vmtags",
     test_wave2b3_preclear_coalesce_16g_granularity_and_vmtags},
    {"verify_policy", "test_wave2b3_medium_super_regions_and_new_simd",
     test_wave2b3_medium_super_regions_and_new_simd},
    {"verify_policy",
     "test_pr5430_runtime_class_pool_compressed_refs_and_roots",
     test_pr5430_runtime_class_pool_compressed_refs_and_roots},
    {"verify_policy", "test_wave2b4_game_loop_pcore_reservation_and_frame_hint",
     test_wave2b4_game_loop_pcore_reservation_and_frame_hint},
    {"verify_policy",
     "test_wave31_pinned_young_tenure_tams_and_phase4_young_limit",
     test_wave31_pinned_young_tenure_tams_and_phase4_young_limit},
    {"verify_policy",
     "test_wave31_step1_no_corpse_resurrection_and_array_slice_drain",
     test_wave31_step1_no_corpse_resurrection_and_array_slice_drain},
    {"verify_policy",
     "test_wave31_near_cap_young_reserve_decay_guard_and_medium_copy_isolation",
     test_wave31_near_cap_young_reserve_decay_guard_and_medium_copy_isolation},
    {"verify_policy", "test_relocation_forwarding_boundaries",
     test_relocation_forwarding_boundaries},
    {"verify_policy",
     "test_medium_burst_pacing_grouping_satb_and_oldmark_accounting",
     test_medium_burst_pacing_grouping_satb_and_oldmark_accounting},
    {"verify_policy", "test_finish_group_early_reclaim_and_card_merge_safety",
     test_finish_group_early_reclaim_and_card_merge_safety},

    // Embedded & Caffeine suite (Tests 66-74)
    {"embedded_caffeine",
     "test_wave32_nommu_backing_store_arena_and_playdate_realloc",
     test_wave32_nommu_backing_store_arena_and_playdate_realloc},
    {"embedded_caffeine",
     "test_wave32_micro_regions_16k_32k_and_odd_rset_cards",
     test_wave32_micro_regions_16k_32k_and_odd_rset_cards},
    {"embedded_caffeine",
     "test_boxed_interior_pointers_keep_young_medium_humongous_alive",
     test_boxed_interior_pointers_keep_young_medium_humongous_alive},
    {"embedded_caffeine", "test_workqueue_lockfree_mpsc_and_free_cache",
     test_workqueue_lockfree_mpsc_and_free_cache},
    {"embedded_caffeine", "test_wave_c3_striped_pinned_pool_and_probe_rehash",
     test_wave_c3_striped_pinned_pool_and_probe_rehash},
    {"embedded_caffeine", "test_wave_c5_simd_freq_sketch_decay_and_grouping",
     test_wave_c5_simd_freq_sketch_decay_and_grouping},
    {"embedded_caffeine", "test_wave_c4_window_climber_young_ratio_pacing",
     test_wave_c4_window_climber_young_ratio_pacing},
    {"embedded_caffeine", "test_wave_c6_decay_wheel_pacer_and_cyclic_simd",
     test_wave_c6_decay_wheel_pacer_and_cyclic_simd},
    {"embedded_caffeine",
     "test_wave_c7_verify_conservation_orphans_full_and_specials",
     test_wave_c7_verify_conservation_orphans_full_and_specials},
    {"embedded_caffeine", "test_wave_c8_stress_modes_and_rss_plateau_soak",
     test_wave_c8_stress_modes_and_rss_plateau_soak},
    {"embedded_caffeine", "test_req79_ttsp_budget_trim_and_crdt_stats",
     test_req79_ttsp_budget_trim_and_crdt_stats},
    {"embedded_caffeine", "test_wave_k1b_idle_weak_ref_async_wakeup",
     test_wave_k1b_idle_weak_ref_async_wakeup},
    {"embedded_caffeine", "test_wave_k2_streaming_reclaim_and_ondemand_steal",
     test_wave_k2_streaming_reclaim_and_ondemand_steal},
    {"embedded_caffeine", "test_wave_k3_ragged_satb_soft_handshake",
     test_wave_k3_ragged_satb_soft_handshake},
    {"embedded_caffeine", "test_wave_k4_prefetch_pause_info_and_unified_yield",
     test_wave_k4_prefetch_pause_info_and_unified_yield},
    {"embedded_caffeine", "test_wave_d2_hprof_dump_and_pin_forensics",
     test_wave_d2_hprof_dump_and_pin_forensics},
    {"embedded_caffeine", "test_wave_d3_lazy_metadata_publish_race",
     test_wave_d3_lazy_metadata_publish_race},
    {"embedded_caffeine", "test_stream_ttsp_admit_and_zero_cset_guards",
     test_stream_ttsp_admit_and_zero_cset_guards},
    {"embedded_caffeine",
     "test_live_bytes_cache_lsd_grouping_and_parallel_special_prune",
     test_live_bytes_cache_lsd_grouping_and_parallel_special_prune},

// Statepoint & precise-stack suite (helix-directbc)
#if UINTPTR_MAX == UINT64_MAX // stack map slots are 8 bytes
    {"statepoint", "test_derived_pointer_pairing_and_zero_pin_relocation",
     test_derived_pointer_pairing_and_zero_pin_relocation},
    {"statepoint", "test_stackmap_raw_stack_slot_words",
     test_stackmap_raw_stack_slot_words},
    {"statepoint", "test_stackmap_cut_section", test_stackmap_cut_section},
    {"statepoint", "test_stackmap_large_record_decoded_early",
     test_stackmap_large_record_decoded_early},
    {"statepoint", "test_stackmap_used_in_place", test_stackmap_used_in_place},
    {"statepoint", "test_stackmap_elf64_bounds_and_footprint_lifecycle",
     test_stackmap_elf64_bounds_and_footprint_lifecycle},
#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
    {"statepoint", "test_stackmap_records_decoded_in_parallel",
     test_stackmap_records_decoded_in_parallel},
#ifndef _WIN32
    {"statepoint", "test_stackmap_fork_while_decoding",
     test_stackmap_fork_while_decoding},
    {"statepoint", "test_stackmap_fork_undoes_decoding",
     test_stackmap_fork_undoes_decoding},
#endif
#endif
    {"statepoint", "test_stackmap_register_loc_has_no_slot",
     test_stackmap_register_loc_has_no_slot},
    {"statepoint", "test_stackmap_fp_indirect_relocation_and_fallback",
     test_stackmap_fp_indirect_relocation_and_fallback},
#endif
#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
    {"statepoint", "test_parallel_root_scan_cursor_stealing",
     test_parallel_root_scan_cursor_stealing},
    {"statepoint", "test_stack_root_frame_relocation_and_unwind",
     test_stack_root_frame_relocation_and_unwind},
    {"statepoint",
     "test_stack_root_frame_exception_unwind_overwrite_and_cycle_guards",
     test_stack_root_frame_exception_unwind_overwrite_and_cycle_guards},
    {"statepoint", "test_vt_stack_roots_swap", test_vt_stack_roots_swap},
    {"statepoint", "test_stack_watermark", test_stack_watermark},
    {"statepoint", "test_unmanaged_yield_preserves_anchor_and_state",
     test_unmanaged_yield_preserves_anchor_and_state},
#endif
#if defined(SCALANATIVE_HELIX_STATEPOINT)
    {"statepoint", "test_no_refs_entry_floor", test_no_refs_entry_floor},
    {"statepoint", "test_alloc_entry_records_caller",
     test_alloc_entry_records_caller},
    {"statepoint", "test_alloc_entry_floor", test_alloc_entry_floor},
    {"statepoint", "test_managed_frames_walked", test_managed_frames_walked},
    {"statepoint", "test_frame_walk_goes_on_anywhere",
     test_frame_walk_goes_on_anywhere},
    {"statepoint", "test_parked_frames_exact", test_parked_frames_exact},
    {"statepoint", "test_parked_frames_relocated_in_parallel",
     test_parked_frames_relocated_in_parallel},
    {"statepoint", "test_stack_map_loaded_outside_pause",
     test_stack_map_loaded_outside_pause},
    {"statepoint", "test_precise_stack_boxed_ptr_pins_target",
     test_precise_stack_boxed_ptr_pins_target},
    {"statepoint", "test_precise_slot_keeps_pinned_leaf_region",
     test_precise_slot_keeps_pinned_leaf_region},
    {"statepoint", "test_precise_slots_known_to_young_pause",
     test_precise_slots_known_to_young_pause},
    {"statepoint", "test_precise_slot_start_and_tagged_interior",
     test_precise_slot_start_and_tagged_interior},
    {"statepoint", "test_copies_for_two_stacks_share_no_cache_line",
     test_copies_for_two_stacks_share_no_cache_line},
#endif
    {"embedded_caffeine",
     "test_hot_free_magazine_parallel_final_mark_and_old_batch_reclaim",
     test_hot_free_magazine_parallel_final_mark_and_old_batch_reclaim},
    {"embedded_caffeine", "test_async_signal_safe_crash_stack_walker",
     test_async_signal_safe_crash_stack_walker},
    {"embedded_caffeine", "test_scoped_pin_and_movable_stable_ref",
     test_scoped_pin_and_movable_stable_ref},
    {"embedded_caffeine", "test_idle_periodic_monotonic_trace_and_shutdown",
     test_idle_periodic_monotonic_trace_and_shutdown},
    {"embedded_caffeine",
     "test_green_tea_live_fifo_overflow_pack_and_muzzy_priority",
     test_green_tea_live_fifo_overflow_pack_and_muzzy_priority},
    {"embedded_caffeine",
     "test_cas_witness_card_corpse_prune_and_special_raw_ptr_pin",
     test_cas_witness_card_corpse_prune_and_special_raw_ptr_pin},
    {"embedded_caffeine",
     "test_trace_close_race_shutdown_flush_and_atomic_clear_cards",
     test_trace_close_race_shutdown_flush_and_atomic_clear_cards},
    {"embedded_caffeine",
     "test_cas_expected_in_heap_usage_and_stage2_clean_zero",
     test_cas_expected_in_heap_usage_and_stage2_clean_zero},
    {"embedded_caffeine",
     "test_perfetto_trace_tlab_alloc_sampler_and_retention_forensics",
     test_perfetto_trace_tlab_alloc_sampler_and_retention_forensics},
    {"embedded_caffeine",
     "test_native_memory_footprint_accounting_and_zero_leak_guard",
     test_native_memory_footprint_accounting_and_zero_leak_guard},
    {"embedded_caffeine",
     "test_haf_decay_mimd_stripe_contraction_and_pressure_bypass",
     test_haf_decay_mimd_stripe_contraction_and_pressure_bypass},
    {"embedded_caffeine", "test_exit_diagnostics_atexit_flush_and_fork_safety",
     test_exit_diagnostics_atexit_flush_and_fork_safety},
    {"embedded_caffeine",
     "test_demand_trap_arm_sse2_filter_and_young_oom_abort",
     test_demand_trap_arm_sse2_filter_and_young_oom_abort},
    {"verify_policy", "test_page_centric_edge_buf_and_span_ring_assist",
     test_page_centric_edge_buf_and_span_ring_assist},
    {"verify_policy", "test_rtti_inline_ref_bitmap",
     test_rtti_inline_ref_bitmap},
    {"verify_policy", "test_starved_nursery_old_escalation_and_oom_bounds",
     test_starved_nursery_old_escalation_and_oom_bounds},
    {"verify_policy", "test_super_region_quad_swar_and_reclaim_contiguity",
     test_super_region_quad_swar_and_reclaim_contiguity},
    {"verify_policy", "test_weighted_young_budget_and_fast_stw_rescue_scrub",
     test_weighted_young_budget_and_fast_stw_rescue_scrub},
    {"verify_policy", "test_young_full_scan_flag_and_cold_start_budget_safety",
     test_young_full_scan_flag_and_cold_start_budget_safety},
    {"verify_policy",
     "test_pinned_vt_convergence_root_gate_and_pthread_handoff",
     test_pinned_vt_convergence_root_gate_and_pthread_handoff},
    {"verify_policy", "test_stacktrace_signal_safe_formatter_and_fallback",
     test_stacktrace_signal_safe_formatter_and_fallback},
    {"verify_policy", "test_pool_filter_recycled_gap_fastpath_and_ttsp_policy",
     test_pool_filter_recycled_gap_fastpath_and_ttsp_policy},
    {"verify_policy", "test_offheap_raw_ptr_pin_evacuate_and_auto_unpin",
     test_offheap_raw_ptr_pin_evacuate_and_auto_unpin},
    {"verify_policy",
     "test_live_filtered_verified_card_scan_and_fast_slice_walk",
     test_live_filtered_verified_card_scan_and_fast_slice_walk},
    {"verify_policy", "test_ultra_low_surv_weighted_cset_and_alloc_pinned",
     test_ultra_low_surv_weighted_cset_and_alloc_pinned},
    {"verify_policy",
     "test_numa_striping_large_heap_delta_bundle_and_root_bitmap",
     test_numa_striping_large_heap_delta_bundle_and_root_bitmap},
    {"verify_policy",
     "test_greentea_peek_simd_prune_and_full_stw_span_unification",
     test_greentea_peek_simd_prune_and_full_stw_span_unification},
    {"verify_policy",
     "test_vt_old_prefix_skip_final_mark_fastpath_and_multirun_preempt",
     test_vt_old_prefix_skip_final_mark_fastpath_and_multirun_preempt},
    {"verify_policy",
     "test_old_region_bitmap_fastpath_sparse_lookahead_and_range_simd",
     test_old_region_bitmap_fastpath_sparse_lookahead_and_range_simd},
    {"verify_policy",
     "test_soft_phantom_cleaner_references_and_free_heapsize_clamp",
     test_soft_phantom_cleaner_references_and_free_heapsize_clamp},
    {"verify_policy",
     "test_stw_lpt_special_batch_and_proactive_tiny_young_guard",
     test_stw_lpt_special_batch_and_proactive_tiny_young_guard},
    {"embedded_caffeine", "test_satb_fallback_and_cumulative_yc_csv_telemetry",
     test_satb_fallback_and_cumulative_yc_csv_telemetry},
    {"verify_policy",
     "test_stall_unmanaged_assist_cap_and_deferred_special_hash_rebuild",
     test_stall_unmanaged_assist_cap_and_deferred_special_hash_rebuild},
    {"verify_policy",
     "test_span_overflow_o1_pop_stw_relaxed_mark_and_neon_masks",
     test_span_overflow_o1_pop_stw_relaxed_mark_and_neon_masks},
    {"verify_policy",
     "test_continuous_cpu_capacity_and_oversubscription_scaling",
     test_continuous_cpu_capacity_and_oversubscription_scaling},
    {"verify_policy",
     "test_elastic_square_wave_pacing_membalancer_pi_and_redline_snapback",
     test_elastic_square_wave_pacing_membalancer_pi_and_redline_snapback},
    {"verify_policy",
     "test_elastic_pulse_cross_review_container_and_proportional_redline",
     test_elastic_pulse_cross_review_container_and_proportional_redline},
    {"verify_policy",
     "test_container_awareness_dynamic_quota_ilp32_v1_and_concurrency",
     test_container_awareness_dynamic_quota_ilp32_v1_and_concurrency},
    {"verify_policy",
     "test_destructive_stress_simd_idle_prezero_and_clock_align",
     test_destructive_stress_simd_idle_prezero_and_clock_align},
    {"verify_policy", "test_cloud_llc_domains_and_idle_old_thp_collapse",
     test_cloud_llc_domains_and_idle_old_thp_collapse},
    {"verify_policy",
     "test_vt_pin_cache_prefetcher_and_tospace_reserve_conservation",
     test_vt_pin_cache_prefetcher_and_tospace_reserve_conservation},
    {"verify_policy",
     "test_vt_raw_deferred_old_roots_old_pin_cache_and_skipped_burst",
     test_vt_raw_deferred_old_roots_old_pin_cache_and_skipped_burst},
    {"verify_policy", "test_perm_pin_old_early_trigger_and_anti_thrash",
     test_perm_pin_old_early_trigger_and_anti_thrash},
    {"verify_policy", "test_young_full_scan_tenured_old_linear_walk_fastpath",
     test_young_full_scan_tenured_old_linear_walk_fastpath},
    {"verify_policy",
     "test_precise_range_scan_pointer_free_skip_and_mixed_rtti",
     test_precise_range_scan_pointer_free_skip_and_mixed_rtti},
    {"verify_policy", "test_linux_psi_cloud_pressure_sensing_and_thp_gating",
     test_linux_psi_cloud_pressure_sensing_and_thp_gating},
    {"verify_policy", "test_live_container_cpu_bidirectional_scaling",
     test_live_container_cpu_bidirectional_scaling},
    {"verify_policy", "test_crdt_non_old_filter_and_overflow_build_rset",
     test_crdt_non_old_filter_and_overflow_build_rset},
    {"verify_policy", "test_old_group_snap_1c_anti_snowball",
     test_old_group_snap_1c_anti_snowball},
    {"verify_policy",
     "test_1000pct_pulse_tb_grow_humongous_redline_and_256c_budget",
     test_1000pct_pulse_tb_grow_humongous_redline_and_256c_budget},
    {"verify_policy", "test_stw_parallel_window_b_and_high_concurrency_scaling",
     test_stw_parallel_window_b_and_high_concurrency_scaling},
    {"verify_policy", "test_young_leaf_segregation_and_unchecked_perm_pin_old",
     test_young_leaf_segregation_and_unchecked_perm_pin_old},
    {"verify_policy", "test_direct_buffer_pool_external_pressure_and_fast_pin",
     test_direct_buffer_pool_external_pressure_and_fast_pin},
    {"verify_policy", "test_raw_ptr_box_keeps_pinned_leaf_region",
     test_raw_ptr_box_keeps_pinned_leaf_region},
    {"verify_policy", "test_direct_page_store_3tier_simd_and_purge",
     test_direct_page_store_3tier_simd_and_purge},
    {"verify_policy", "test_young_eager_leaf_medium_and_humongous_reclamation",
     test_young_eager_leaf_medium_and_humongous_reclamation},
    {"verify_policy", "test_exact_pinned_non_leaf_young_tracing",
     test_exact_pinned_non_leaf_young_tracing},
    {"concurrency", "test_young_small_survivors_of_every_kind",
     test_young_small_survivors_of_every_kind},
    {"concurrency", "test_dead_special_cycles_and_deferred_roots",
     test_dead_special_cycles_and_deferred_roots},
    {"core", "test_size_specialized_alloc_and_copy_of_prim",
     test_size_specialized_alloc_and_copy_of_prim},
    {"embedded_caffeine", "test_symmetric_cas_stale_expected_and_offheap_slots",
     test_symmetric_cas_stale_expected_and_offheap_slots},
    {"concurrency",
     "test_reactive_alloc_stall_timeout_deadline_and_self_healing",
     test_reactive_alloc_stall_timeout_deadline_and_self_healing},
    {"verify_policy", "test_asan_fake_stack_root_scanning",
     test_asan_fake_stack_root_scanning},
    {"verify_policy", "test_recompute_perm_pin_concurrent_raw_ptr_safety",
     test_recompute_perm_pin_concurrent_raw_ptr_safety},
    {"verify_policy", "test_full_stw_cset_dekker_and_unmanaged_pin_exclusion",
     test_full_stw_cset_dekker_and_unmanaged_pin_exclusion},
    {"verify_policy", "test_weak_slot_regions_atomic_cas_concurrent_unmanaged",
     test_weak_slot_regions_atomic_cas_concurrent_unmanaged},
    {"verify_policy", "test_root_filter_stays_semantics_and_raw_ptr_follow",
     test_root_filter_stays_semantics_and_raw_ptr_follow},
    {"verify_policy",
     "test_post_old_relief_softmax_reanchor_and_fresh_young_grow",
     test_post_old_relief_softmax_reanchor_and_fresh_young_grow},
    {"verify_policy", "test_per_age_survivor_retention_guard_and_backoff",
     test_per_age_survivor_retention_guard_and_backoff},
    {"verify_policy",
     "test_micro_young_stw_fastpath_and_ultra_ephemeral_runway",
     test_micro_young_stw_fastpath_and_ultra_ephemeral_runway},
    {"verify_policy",
     "test_uncompacted_pinned_eden_surv_and_immutable_raw_ptr_cache",
     test_uncompacted_pinned_eden_surv_and_immutable_raw_ptr_cache},
    {"verify_policy", "test_promotion_clean_cards_and_parallel_f2a_prune",
     test_promotion_clean_cards_and_parallel_f2a_prune},
    {"verify_policy", "test_weakref_young_eager_rescue_dedup_and_verify",
     test_weakref_young_eager_rescue_dedup_and_verify},
    {"verify_policy",
     "test_offheap_immutable_raw_ptr_prune_and_young_pin_bm_dirty",
     test_offheap_immutable_raw_ptr_prune_and_young_pin_bm_dirty},
    {"verify_policy",
     "test_after_fork_young_pin_bm_dirty_and_window_b_weak_slots",
     test_after_fork_young_pin_bm_dirty_and_window_b_weak_slots},
    {"verify_policy",
     "test_unmanaged_lvb_buffer_safety_stw_stableroot_and_slice_queue",
     test_unmanaged_lvb_buffer_safety_stw_stableroot_and_slice_queue},
    // Leaves the pacing with other survival rates, so it runs last.
    {"concurrency", "test_young_edge_queue_abort_and_shared_targets",
     test_young_edge_queue_abort_and_shared_targets},
};

static bool g_bootNocacheEnabled = false;
static uint64_t g_bootSchedSeed = 0ULL;

#ifndef _WIN32
static void helixTestSigabrtReplayHandler(int sig) {
    HelixSched_WriteReplayBannerFd(STDERR_FILENO);
    (void)raise(sig);
}
#endif

static void verifyInterTestCleanState(const char *testName, uintptr_t mainSp) {
    HelixLockdep_AssertNoLocksHeld(testName);
    if (atomic_load_explicit(&helixHeap.weakRefCallback,
                             memory_order_acquire) != NULL) {
        fprintf(stderr,
                "FAIL [Inter-Test Guard]: %s leaked non-NULL weakRefCallback\n",
                testName);
        abort();
    }
    if (HelixVerify_IsNocache(&helixHeap) != g_bootNocacheEnabled) {
        fprintf(stderr,
                "FAIL [Inter-Test Guard]: %s mutated nocacheEnabled "
                "(expected %d, got %d)\n",
                testName, (int)g_bootNocacheEnabled,
                (int)HelixVerify_IsNocache(&helixHeap));
        abort();
    }
    if (HelixSched_GetSeed() != g_bootSchedSeed) {
        fprintf(stderr,
                "FAIL [Inter-Test Guard]: %s mutated schedSeed "
                "(expected 0x%016llx, got 0x%016llx)\n",
                testName, (unsigned long long)g_bootSchedSeed,
                (unsigned long long)HelixSched_GetSeed());
        abort();
    }
    uint32_t committed = HelixHeap_CommittedRegions(&helixHeap);
    for (uint32_t rId = 0U; rId < committed; rId++) {
        uint32_t tpins = atomic_load_explicit(
            &helixHeap.regions[rId].transientPinCount, memory_order_acquire);
        if (tpins != 0U) {
            fprintf(stderr,
                    "FAIL [Inter-Test Guard]: %s leaked transientPinCount=%u "
                    "on region %u\n",
                    testName, (unsigned)tpins, (unsigned)rId);
            abort();
        }
    }
    uintptr_t stackHigh = (currentMutatorThread != NULL &&
                           currentMutatorThread->stackBottom != NULL)
                              ? (uintptr_t)currentMutatorThread->stackBottom
                              : (mainSp + (1U << 20U));
    uintptr_t stackLow = mainSp > (8U << 20U) ? (mainSp - (8U << 20U)) : 4096U;
    mutex_lock(&helixHeap.customRoots.lock);
    for (HelixRootNode *it = helixHeap.customRoots.head; it != NULL;
         it = it->next) {
        uintptr_t lo = (uintptr_t)it->low;
        uintptr_t hi = (uintptr_t)it->high;
        if (hi > lo && lo < stackHigh && hi > stackLow) {
            mutex_unlock(&helixHeap.customRoots.lock);
            fprintf(stderr,
                    "FAIL [Inter-Test Guard]: %s leaked stack-backed "
                    "customRoots range [%p..%p) inside stack [%p..%p)\n",
                    testName, it->low, it->high, (void *)stackLow,
                    (void *)stackHigh);
            abort();
        }
    }
    mutex_unlock(&helixHeap.customRoots.lock);
}

int main(int argc, char **argv) {
    const size_t total = sizeof(kHelixTests) / sizeof(kHelixTests[0]);
    const char *suiteFilter = NULL;
    const char *nameFilter = NULL;
    bool profile = false;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--suite") == 0 && i + 1 < argc) {
            suiteFilter = argv[++i];
        } else if (strcmp(argv[i], "--filter") == 0 && i + 1 < argc) {
            nameFilter = argv[++i];
        } else if (strcmp(argv[i], "--profile") == 0) {
            profile = true;
        } else if (strcmp(argv[i], "--list-suites") == 0) {
            for (size_t s = 0; s < total; s++) {
                bool seen = false;
                for (size_t p = 0; p < s; p++) {
                    if (strcmp(kHelixTests[p].suite, kHelixTests[s].suite) ==
                        0) {
                        seen = true;
                        break;
                    }
                }
                if (!seen) {
                    printf("%s\n", kHelixTests[s].suite);
                }
            }
            return 0;
        } else {
            fprintf(stderr,
                    "Usage: %s [--suite <name>] [--filter <substr>] "
                    "[--profile] [--list-suites]\n",
                    argv[0]);
            return 2;
        }
    }

    // Configure compact 8M..32M test heap with 256KB regions (32..128
    // regions) so young GC, old grouping, CRDT, and chasing mode trigger
    // aggressively.
    setenv("GC_INITIAL_HEAP_SIZE", "8M", 1);
    setenv("GC_MAXIMUM_HEAP_SIZE", "32M", 1);
    setenv("GC_HELIX_REGION_SIZE", "256K", 1);
    setenv("GC_NPROCS", "4", 1);

    initTestRttis();
    scalanative_GC_init();
#ifndef _MSC_VER
    // Every test frame must lie inside the scanned stack: a bottom rounded to
    // the next page left callers of the init frame unscanned whenever a page
    // boundary fell between them.
    assert((uintptr_t)currentMutatorThread->stackBottom >
           (uintptr_t)__builtin_frame_address(0));
#endif
    g_bootNocacheEnabled = HelixVerify_IsNocache(&helixHeap);
    g_bootSchedSeed = HelixSched_GetSeed();
#ifndef _WIN32
    {
        struct sigaction sa;
        memset(&sa, 0, sizeof(sa));
        sa.sa_handler = helixTestSigabrtReplayHandler;
        sa.sa_flags = SA_RESETHAND | SA_NODEFER;
        sigemptyset(&sa.sa_mask);
        (void)sigaction(SIGABRT, &sa, NULL);
    }
#endif
    if (g_bootSchedSeed != 0ULL) {
        printf("[HELIX_SCHED] Active schedule seed: "
               "GC_HELIX_SCHED_SEED=0x%016llx\n",
               (unsigned long long)g_bootSchedSeed);
    }
    verifyStartupLazyInvariantsImmediatelyAfterInit();
    currentThreadInfo.isInitialized = true;

    size_t ran = 0U;
    for (size_t i = 0; i < total; i++) {
        if (suiteFilter != NULL &&
            strcmp(kHelixTests[i].suite, suiteFilter) != 0) {
            continue;
        }
        if (nameFilter != NULL &&
            strstr(kHelixTests[i].name, nameFilter) == NULL) {
            continue;
        }
        HelixSched_BeginTest(kHelixTests[i].name);
        long long t0 = profile ? Time_current_nanos() : 0LL;
        kHelixTests[i].fn();
        // Scrub stack space below `main` between sequential tests so stale
        // words from an earlier test never land inside a later test's
        // AddressSanitizer prologue redzones during conservative stack scans.
        scrubStackFrame();
        verifyInterTestCleanState(kHelixTests[i].name,
                                  (uintptr_t)HELIX_CURRENT_FRAME_ADDRESS());
        if (profile) {
            long long dtUs = (Time_current_nanos() - t0) / 1000LL;
            printf("[PROFILE] %6lld.%03lld ms  %-17s  %s\n", dtUs / 1000LL,
                   dtUs % 1000LL, kHelixTests[i].suite, kHelixTests[i].name);
        }
        ran++;
    }
    if (ran == 0U) {
        fprintf(stderr, "ERROR: 0 tests matched (suite=%s filter=%s)\n",
                suiteFilter ? suiteFilter : "*", nameFilter ? nameFilter : "*");
        return 2;
    }

    if (getenv("HELIX_TEST_SHUTDOWN_AT_EXIT") != NULL) {
        scalanative_GC_set_mutator_thread_state(
            GC_MutatorThreadState_Unmanaged);
        HelixHeap_Shutdown(&helixHeap);
        assert(HelixFootprint_BucketCurrentBytes(
                   HELIX_FOOTPRINT_RUNTIME_BUFFERS) == 0ULL);
        assert(HelixFootprint_BucketCurrentBytes(
                   HELIX_FOOTPRINT_DIAGNOSTIC_BUFFERS) == 0ULL);
    }

    printf("=== ALL HELIX GC C TESTS PASSED (%zu tests%s%s%s%s) ===\n", ran,
           suiteFilter ? ", suite=" : "", suiteFilter ? suiteFilter : "",
           nameFilter ? ", filter=" : "", nameFilter ? nameFilter : "");
    return 0;
}
