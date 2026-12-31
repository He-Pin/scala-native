// Entry points of the statepoint / precise-stack tests of the modular Helix GC
// C test suite (see helix_test_statepoint.c).
#ifndef HELIX_TEST_STATEPOINT_H
#define HELIX_TEST_STATEPOINT_H

void test_derived_pointer_pairing_and_zero_pin_relocation(void);
void test_stackmap_raw_stack_slot_words(void);
void test_stackmap_cut_section(void);
void test_stackmap_large_record_decoded_early(void);
void test_stackmap_used_in_place(void);
void test_stackmap_elf64_bounds_and_footprint_lifecycle(void);
void test_stackmap_register_loc_and_callee_saved_relocation(void);
void test_stackmap_fp_indirect_relocation_and_fallback(void);
#if defined(SCALANATIVE_MULTITHREADING_ENABLED)
void test_stackmap_records_decoded_in_parallel(void);
#ifndef _WIN32
void test_stackmap_fork_while_decoding(void);
void test_stackmap_fork_undoes_decoding(void);
#endif
void test_parallel_root_scan_cursor_stealing(void);
void test_stack_root_frame_relocation_and_unwind(void);
void test_stack_root_frame_exception_unwind_overwrite_and_cycle_guards(void);
void test_vt_stack_roots_swap(void);
void test_stack_watermark_skips_unchanged_frames(void);
void test_unmanaged_yield_preserves_anchor_and_state(void);
#endif
#if defined(SCALANATIVE_HELIX_STATEPOINT)
void test_no_refs_entry_floor(void);
void test_alloc_entry_records_caller(void);
void test_alloc_entry_floor(void);
void test_managed_frames_walked(void);
void test_parked_frames_exact(void);
void test_parked_frames_relocated_in_parallel(void);
void test_stack_map_loaded_outside_pause(void);
void test_precise_stack_boxed_ptr_pins_target(void);
void test_precise_slot_keeps_pinned_leaf_region(void);
void test_precise_slot_start_and_tagged_interior(void);
void test_copies_for_two_stacks_share_no_cache_line(void);
#endif
#if defined(SCALANATIVE_HELIX_STACKFRAME)
void test_stage14_gc_relocate_slice_end_to_end(void);
#if defined(SCALANATIVE_HELIX_STATEPOINT)
void test_db08_vt_zero_pin_real_gc_cycle(void);
void test_db08_orchestrator_vt_zero_pin(void);
void test_db08_multishot_has_live_collector_guard(void);
#endif
#endif

#endif // HELIX_TEST_STATEPOINT_H
