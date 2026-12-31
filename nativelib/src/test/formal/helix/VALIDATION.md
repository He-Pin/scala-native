# Scala Native Helix GC — Mandatory Pre-Commit Validation Playbook

Before creating **any** `git commit` touching Helix GC C/Scala code, formal models, or scripts, read this checklist and pass every applicable verification and review gate.

---

## 1. Seven-Layer Formal, Quantitative, Microarchitecture, Weak-Memory & Zero-Drift Gates

Any change touching Helix GC concurrency protocols, barriers, card/region parallel cursors, work queues, preemption, pacing, grouping, or scheduling **must pass all 7 layers**:

### Layer 1 — Qualitative Concurrency Safety (Unbounded Lean 4 + Apalache TLA+)
- **Lean 4.19.0** (`nativelib/src/test/formal/helix/HelixConcurrentGC.lean`, `HelixPinRescue.lean`, `HelixDeltaDemotion.lean`, `HelixBarrierSoundness.lean`, `HelixSuperRegionQuads.lean`, `HelixGreenTeaFastPath.lean`, `HelixWorkSpan.lean`, `HelixElasticPacing.lean`):
  - Core/Std library only (no `Mathlib`, no external Lake network deps), zero `sorry`, verified by `#print axioms` across all 277 theorems (rejecting `sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
  - `HelixConcurrentGC.lean`: `Inv1_NoDangling`, `Inv2_CrossGenDirtyCards`, `Inv3_PreemptReclaimIsolation`, `Inv4_DualDomainIsolation`, `Inv5_NoDeadlockProgress`, plus partition-invariant WeakRef concurrent gate theorems (`weakConcurrentGate_partition_invariant`, `legacy_multi_worker_two_weakrefs_false_stw_witness`, `legacy_single_worker_old_weakrefs_missed_concurrent_witness`) and Young WeakRef LVB domain-pin agreement (`young_weak_barrier_domain_pin_agreement`).
  - `HelixPinRescue.lean`: 29-bit `lockWord` monitor identity hash ABI proofs, non-fused 4-phase dual-word `USES_SEPARATE_LOCKWORD` evacuation (`unforwarded -> forwardedSyncing -> sealedPublishing -> handoffComplete`, all 4 lock states `{0, 1, 5, 2}`, `ObjectMonitor` inflation/deflation `storeLockStatePreservingHash` redirection, and losing GC worker `HelixHeap_UndoCopy` `0x7U` rollback scrub: `separate_lockword_evac_reachable_coherent`), unbounded 512B-aligned recycled-gap disjointness & `tams == top` guard proofs, 8 pin-rescue safety & anti-thrashing invariants (`Inv1..Inv8_NoProactiveGapThrashing`), unbounded amortized progress theorem (`amortized_gaps_consumed_before_proactive_gc`), scale-invariant starved-nursery Old preference & bounded OOM escalation theorems (`starved_nursery_cap_and_active_stalls_bounds`, `starved_nursery_old_preference_scale_invariant`, `no_full_stw_before_fresh_old_gc`, `escalation_step_strictly_decreases_measure`, `escalation_reaches_full_within_measure`, `oom_escalation_bounded_zero_livelock`, `legacy_small_stalls_bypass_counterexample`), cold-start nursery-cap & proportional PLAB-fragmentation To-Space safety theorems (`cold_start_respects_nursery_and_calibration_cap`, `plab_slack_bounds_and_dual_pool_headroom`, `cold_start_near_cap_zero_evac_abort`, `legacy_12g_cold_start_and_tiny_slack_counterexample`), and off-heap `DirectPageStore` / `MaxDirectMemorySize` / `YOUNG_LEAF` / `ExternalMemoryPressure` proofs (`direct_can_reserve_no_overflow`, `direct_select_alignment_contract`, `direct_signed_abandoned_reclaim_exact_once`, `direct_idempotent_free_exact_once`, `direct_offheap_zero_region_pins`, `leaf_region_zero_scannable_cards`, `external_pressure_live_pool_zero_thrash`, `external_pressure_leak_bounded_detection`, `external_pressure_backoff_monotone_and_capped`, `external_pressure_release_ratchets_baseline`, `young_pin_probe_zero_live_leaf_reclaim_safe`, `young_pin_probe_prune_preserves_live_pins`, `young_pin_probe_dekker_no_lost_pin`, `young_eager_leaf_disjoint_from_old_gc`, `young_eager_leaf_zero_hit_reclaim_safe`, `young_eager_leaf_dekker_no_lost_pin`, `young_eager_leaf_bounded_tenure`, `young_eager_leaf_tenure_monotone`, `young_eager_leaf_feedback_bounded_and_recovers`, `probed_young_leaf_finish_tenure_safe_and_bounded`, `exact_pinned_non_leaf_sound_and_nepotism_free`, `cset_cas_latch_zero_post_disarm_leak_and_leaf_weak_safe`, `broken_no_livebitmap_mask_stale_deref_counterexample`, `broken_non_monotone_unpin_resurrection_counterexample`, `broken_unconditional_cyclepin_post_disarm_leak_counterexample`).
  - `HelixDeltaDemotion.lean`: 3-state card `CAS(0 -> 2)` mutator-write preservation, multi-group future-group RSet coverage (`Inv1_NoDanglingFutureGroup`), Old->Young preservation (`Inv2_CrossGenYoungPreserved`), idle zero-invariants (`Inv3_IdleCardTablesZero`), amortized `O(|DeltaCards|)` zero spurious Group-1 rescan (`Inv4_NoSpuriousG1YoungRescan`), O(1) Init-Young STW `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` safety, zero-STW-card-write bound, positive witnesses, `csetCount == 0` in-place tenured `OLD` skip card safety, and negative counterexamples (`young_full_scan_reachable_safe`, `young_full_scan_zero_stw_card_writes`, `young_full_scan_full_witness`, `broken_deferred_ignores_full_scan_misses_cset_edge`, `broken_young_bitmap_only_clear_leaks_tenured_flag`, `skip_cset_zero_tenured_old_card_safety`), plus live-filtered verified-start card scan & `youngOldLiveValid`/`oldLiveBitmapValid` Dekker snapshot soundness, steady-state zero-slice-walk witness, co-running quarantine witness, and TOCTOU/missing-drain counterexamples (`verified_card_scan_reachable_safe`, `verified_card_scan_steady_state_zero_walks`, `verified_card_scan_corunning_quarantine_witness`, `broken_toctou_mismatch_corrupts_interior`, `broken_unpaired_zero_without_wait_reads_zeroed_bitmap`).
  - `HelixBarrierSoundness.lean`: compiler-to-runtime mechanized CFG soundness bridge connecting the monotone worklist fixed-point `HelixBarrierVerifier.scala` (`V1..V6`, enforced post-lowering on every `Defn.Define` in `Lower.onInsts`, including non-RPO CFG convergence `cfg_fixpoint_implies_all_paths_sound`, closed universal `.forall` LVB $\phi$-merge `lvb_phi_merge_closed_sound`, raw-to-reference `Bitcast`/`Inttoptr` wide LVB, atomic intrinsics, and per-SSA-value `BoxedPtr` escape dominance) to `MutatorToSpaceInv`, `SatbOverwriteSound`, `CrossGenCardInv`, `BoxedPtrOwnerInv`, and `FreshnessSoundInv` (`verified_program_sound`), plus Section 4 strip-mined loop-versioning theorems (`combined_evac_mark_gate_elides_lvb_and_satb_sound`, `safepoint_free_call_preserves_gate_and_invariants`, `prestrip_rce_no_duplicate_writes_and_midstrip_counterexample`, `raw_compressed_eq_sound_when_not_evac`, `raw_compressed_slot_transfer_sound_when_idle`, `cluster_confined_pin_elision_sound`, `single_null_branch_decode_equiv`, `counted_ine_and_affine_strip_rce_bitvec_sound`, plus Section 5 Wave-2 theorems `lazy_sunk_compressed_decode_sound`, `sunk_nonnull_decode_on_nonzero_or_nonnull_target_sound`, `strip_hoisted_card_table_bias_sound`, `universal_interval_signed_affine_rce_bitvec_sound`, `universal_interval_invbase_affine_rce_bitvec_sound`, `counted_inclusive_and_strided_ascending_bitvec_sound`, `counted_descending_step_minus_one_bitvec_sound`, and 12 constructive negative counterexamples).
  - `HelixSuperRegionQuads.lean`: 64-bit O(1) SWAR 3-way 4-aligned quad partition (`youngPartial`, `oldPartial`, `paddedFull` with zero nibble-multiply carry), partial-first full-quad preservation, generational `OLD` vs `YOUNG` quad segregation, work-conserving zero-false-OOM single-region completeness, `TryShrinkTail` padded non-multiple-of-4 tail invariance, 4-quad-aligned deferred reclaim prefixes, and `trySuper` `waitSpan = 4` concurrent-GC escalation strictly preceding `span = 1, 2` Humongous fallback and `Full STW`.
  - `HelixGreenTeaFastPath.lean`: cache-isolated `oldRegionBitmap` + `liveBitmap` pre-TAMS short-circuit observational equivalence (`reachable_fastPath_eq_baseline`) across co-running Young GC SATB bridge, pinned `Survivor -> Old` promotion, deferred Young reclaim + metadata scrub, 2-step `activatingOld` superset window, and Full-STW unified Green-Tea spans; adversarial counterexamples (`broken_unfiltered_live_shortcircuit_counterexample`, `broken_reclaim_without_live_clear_counterexample`); `visitObjectPreciseSlotsRange` 8-lane SIMD & 4-lane `0x0F` inline-RTTI equivalence (`visitRange_simd8_eq_scalar`, `inlineRtti_fast4_eq_scalar`); flat sparse `< 32` cross-word span ordering (`sparseSpan_flat_eq_nested`); and constructive quantitative headroom proofs (`strict_duplicate_edge_load_reduction`, `strict_region_working_set_compression`, `strict_simd8_visitor_call_reduction`, `strict_sparse_cross_word_prefetch_headroom`).
- **Apalache 0.63.0** (`HelixConcurrentGC.tla`, `HelixPinRescue.tla`, `HelixDeltaDemotion.tla`, `HelixSeparateLockWord.tla`, `HelixSuperRegionQuads.tla`, `HelixGreenTeaFastPath.tla`, `HelixWorkSpan.tla`, `HelixElasticPacing.tla`, `HelixLoopVersioning.tla`, `HelixDirectMemory.tla` + `.cfg`):
  - Full Snowcat `@type:` annotations across all 5 TLA+ specs (including `HelixSeparateLockWord.tla` modeling ARMv8/RC11 delayed store-buffer visibility + non-fused 4-phase dual-word handoff + 2 mutators + loser worker `UndoCopy` across all 4 lock states); verified with `typecheck` + `check` (depth floor `>= 4`, `--quick` length `10`, full length `16`) + randomized deep `simulate` on Java 21+.

### Layer 2 — Quantitative Work-Span / Brent's Theorem Proofs (Lean 4 + Virtual-Clock TLA+)
- **Lean 4.19.0** (`nativelib/src/test/formal/helix/HelixWorkSpan.lean`):
  - Unbounded **Brent's Theorem** for Min-Time-Advance parallel dispatch (`P * Makespan <= TotalWork + (P - 1) * S` and Over-Decomposition `4 * P * Makespan <= 5 * TotalWork` whenever `TotalWork >= 4 * P * S`).
  - Proves Two-Gear Cursor span bound (`activeCards <= fineBatch`), zero empty-region card-table DRAM reads (`emptyDramReads = 0`), bounded Fast-Gear skips (`<= 1` per region, coalesced across contiguous `Inactive` runs), and constructive counterexample for legacy `cardBatch = cardsPerRegion`.
- **Quantitative Virtual-Clock TLA+** (`HelixWorkSpan.tla` + `.cfg`):
  - Ghost virtual clocks `workerTime[w]` + Min-Time-Advance scheduling over adversarial topologies (`FREE`, sparse `ACTIVE` tails, concentrated dirty `HUMONGOUS` arrays) asserting `Inv_ZeroEmptyDramReads`, `Inv_EmptyStepsBounded`, `Inv_SpanBounded`, `Inv_BrentMakespan`.

### Layer 3 — Z3 SMT Adversarial Counterexample Search & 6-Topology Simulator
- **Script**: `scripts/check-helix-workspan.py` (`target/Debug/formal-tools/z3-venv`).
- **Gate A (SMT)**: Confirms `SAT` counterexample for legacy `cardBatch = cardsPerRegion`; confirms `UNSAT` for Helix Two-Gear (`fineBatch = 64` cards = 32 KiB) across `(regionSize ∈ [128 KB .. 128 MB]) × (P ∈ [4 .. 64])`.
- **Gate B (6-Topology DES)**: `12GB_16MB_Humongous_Skew`, `128GB_Sparse_Tail_Cluster`, `8GB_Sparse_Old_Fragments`, `64GB_Pinned_Young_Burst`, `12GB_CSet_Interleaved`, `12GB_LAFF_LowAddr_Old` at `P = 8, 16`: asserts `IF <= 1.35`, efficiency `>= 75%`, `empty_dram_reads == 0`, and `fast_skips <= 2 * numRegions`.

### Layer 4 — Runtime Skew Oracle, Microarchitecture Roofline/MCA & Multi-Config C Tests
- **Full-Phase Zero-Contention `HelixWorkerMetrics` Skew Oracle**:
  - Helpers use `0..HELIX_MAX_GC_THREADS - 1`; coordinator uses `HELIX_WORKER_ID_COORDINATOR = HELIX_MAX_GC_THREADS`; lockless fallback & STW fallback paths pass `HELIX_WORKER_ID_FALLBACK = -1` (strict no-op, TSan race-free).
  - `helix_dispatchTaskLocked` aggregates `workIF` & `bytesIF` (`P * max(W_i) / sum(W_i)`) and warns on `IF > 2.5`. `Test 35` & `Test 42` verify non-vacuous fanout (`workers >= 2`, `IF <= 2.5`), fallback isolation, and cache-line `offsetof` isolation (`HelixActiveRegionPool`, `HelixWorkerMetrics`, `HelixEvacCopierStripe`, parallel cursors).
- **Roofline & Cache-Line Gate (`scripts/check-helix-roofline.py`)**: Compiled host `offsetof` cache-line isolation (with `TMPDIR` under `target/Debug/formal-runs/roofline/`), 64B fine-batch & 128B bulk clear/merge alignment, and `maxUsefulThreadsForTask` validation across `Apple_M4_10C`, `Cloud_16C_DDR4`, `Server_64C_DDR5`.
- **SIMD / MCA Gate (`scripts/check-helix-mca.sh`)**: Compiles the 20 hottest SIMD/SWAR/write-barrier kernels (including Wave 2B.2 16-slot compressed `FilterNil` & `SpanPopcount16`, Wave 2B.3 64-card `DeltaDirtyMask64`, 16-entry `CrdtNonZeroMask16`, 256-region `FindAlignedRun4In4Words`, `MergeCardLine64`, `ClearSnapAndExtractDirty64`, `StreamZero64B`, `ClearIfDirty64B`, and carry-free 64-bit SWAR `ByteNonZeroMask64`/`ByteEq1Mask64`) under `target/Debug/formal-runs/mca/`, verifies single-open/single-close MCA regions, hardware SIMD emission (ARM64 NEON; x86_64 SSE2 + AVX2), instruction-count budgets, optional `llvm-mca` IPC/`Block RThroughput` floors, and Gate 3/3 256-mask anti-cheat rotation equivalence & microbench.

### Layer 5 — Multi-Cycle Pacing & Grouping DES + Hypothesis Phase-Transition Gate
- **Script**: `scripts/check-helix-pacing.py` (pins `HYPOTHESIS_STORAGE_DIRECTORY` under `target/Debug/formal-runs/hypothesis`, `database=None`; compiles and calls production `HelixPolicy.c` + `HelixGrouping.c` directly via `ctypes` at `target/Debug/formal-runs/policy/libhelix_policy.{dylib,so}`, eliminating Python/C mirror drift).
- **Gate A (Self-Tests)**: Catches broken no-headroom pacing, missing `recycledGapMisses < 4` escape, fixed-reserve `hysteresisFloor` overshoot, missing recycled-gap suppression, legacy `yCount == 0` `committed` denominator, missing mortality-aware cohort retention, and legacy uncapped-final-group / fixed-`groupSize` bimodal grouping omissions.
- **Gate B (7 DES Scenarios)**: `8 MB .. 128 GB` adversarial multi-cycle workloads (`32M` survival jump `5% -> 75%`, `4G` http4s + mid-Phase-4 16 MB Humongous, `128G/64C` Pekko dynamic tenuring `2..8`, `16G` high-promo HOH grouping, `8M` VT pin-rescue recycled gaps + 4-miss escape, `64G` oscillating sawtooth + 32 MB Humongous, `16G` 4..32-group HOH expansion).
- **Gate C (Hypothesis Stateful Fuzzer)**: `RuleBasedStateMachine` across `32 MB .. 128 GB` (including fixed-cap & custom `minYoungRatio`/`maxYoungRatio` bounds) asserting region conservation, tenuring bounds, grouping feasibility (including strict `<= 256 MiB` per-group live-byte cap across ALL groups on `>= 2 GiB` heaps), `oldTriggerMinRegions <= committed - reserveR - 2`, zero proactive gap thrashing, zero unjustified Full-STW collapse (`<= 55%` live, `<= 25%` pinned), and non-vacuous coverage telemetry.

### Layer 6 — GenMC RC11 & ARMv8 DPOR Lock-Free Weak-Memory Verification
- **Runner**: `scripts/check-helix-genmc.sh` (`REQUIRE_GENMC=1` or `REQUIRE_ALL_FORMAL=1` fails closed in CI; auto-detects native `genmc` or Docker `genmc/genmc:latest`; mounts production Helix headers `-I.../gc/helix` for direct-`#include` data-structure kernels alongside protocol-design litmus kernels; wired as `[4c/5]` of `check-helix-formal.sh`).
- **44 Microkernels (`nativelib/src/test/formal/helix/genmc/*.c`)** (including #28 `separate_lockword_evac_dpor.c` verifying dual-word `USES_SEPARATE_LOCKWORD` `0x7U -> header CAS -> 0x3U exchange -> finalLw release` linearizability against concurrent From/To identity hashers and monitor inflation CAS, #31 `oom_old_escalation_dpor.c` verifying gap-free async Old GC handoff and `consecutiveZeroReclaimOldGcs` release-acquire publication, #32 `young_full_scan_flag_dpor.c` verifying O(1) `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` visibility, deferred retry, `oldDeltaCards` preservation, and post-join cleanup, and #33 `old_live_verified_card_dpor.c` protocol-design kernel verifying `youngGcActive`/`oldLiveBitmapValid` `seq_cst` Dekker handoff, zero-TOCTOU `filterLiveOld <-> cardVerified` coupling, and concurrent zero-RFO `allocBitmap` publication), each passing **Gate A** (negative self-test `-DHELIX_GENMC_BROKEN_MODEL=1` MUST fail, plus dedicated secondary negative self-tests wired in `scripts/check-helix-genmc.sh` including `-DHELIX_GENMC_BROKEN_RELAXED_MODEL=1` on #20 `termination_rendezvous_dpor.c`, RC11-only `-DHELIX_GENMC_BROKEN_ACQREL_MODEL=1` on #13 `assist_gate_dpor.c`, #24 `satb_ragged_handshake_dpor.c`, #33 `old_live_verified_card_dpor.c`, and #35 `racing_pin_cset_dpor.c`, `-DHELIX_GENMC_BROKEN_TARGET_MODEL=1` on #31 `oom_old_escalation_dpor.c`, `-DHELIX_GENMC_BROKEN_DEFERRED_MODEL=1` on #32 `young_full_scan_flag_dpor.c`, and `-DHELIX_GENMC_BROKEN_TOCTOU_MODEL=1` on #33 `old_live_verified_card_dpor.c`) and **Gate B** (zero errors, zero unexpected unordered-write warnings, `> 0` complete executions without `--unroll` truncation under BOTH `--rc11` and `--arm8`):
  1. `span_queue_dpor.c` (Green Tea `spanQueueState` + `liveBitmap` + Dekker re-check)
  2. `two_gear_cursor_dpor.c` (Two-Gear monotonic CAS card cursor)
  3. `bitmap_materialize_dpor.c` (`bitmapState` exclusive materialization)
  4. `futex_sync_dpor.c` (64-bucket per-CPU/per-thread `g_helixResumeBucketEpoch[]` + `g_helixResumeBucketMask` Dekker wait/wake & remote-bucket-first wakeup visibility across Linux futex / FreeBSD `_umtx_op` / OpenBSD `futex(2)` / macOS 14.4+ `os_sync_wait_on_address`)
  5. `evac_abort_dpor.c` (Dual-domain striped copier quiesce Dekker protocol)
  6. `delta_demotion_dpor.c` (3-state card `CAS(0 -> 2)` vs 2-inst barrier + `oldGroupCardSnapshot` handoff)
  7. `chasing_mode_dpor.c` (Multi-mutator `stalledMutators` + `chasingMode` lifecycle)
  8. `emergency_reserve_dpor.c` (Concurrent `RefillEmergencyReserve` CAS vs `BeginEmergencyAllocation`)
  9. `membarrier_handshake_dpor.c` (Asymmetric `Admit` + Linux `MEMBARRIER_CMD_PRIVATE_EXPEDITED` + `IsAtSafepoint`)
  10. `satb_young_corun_dpor.c` (Co-running Old Phase 1 Mark × Young GC SATB dying-CSet bridge, pre-TAMS pinned-Young marking, and mid-mark forwarding race)
  11. `forkjoin_split_dpor.c` (NUMA ForkJoin P2C work-stealing range-halving cursor & active-mask Dekker visibility)
  12. `chase_lev_chunk_dpor.c` (Chase-Lev chunk deque owner LIFO pop vs concurrent stealer FIFO CAS race)
  13. `assist_gate_dpor.c` (Mutator assist `seq_cst` Dekker gate close/drain vs concurrent assist entry & `phaseTornDown` isolation, plus RC11 `release`/`acquire` SB self-test)
  14. `stw_two_cycle_wake_dpor.c` (Two back-to-back STW cycles with wake-after-unlock `FUTEX_WAKE_PRIVATE` / `os_sync_wake_by_address_all` + `Admit` Dekker gate proving 0 lost wakeups and 0 premature Managed entries during STW #2)
  15. `lvb_slot_selfheal_dpor.c` (LVB CAS self-heal `OLD -> COPY` racing concurrent mutator store `NEW` + GC worker card scan + `oldLvbCopyQueue` To-Space payload visibility)
  16. `active_pool_tlab_dpor.c` (Concurrent `HelixActiveRegionPool` stripe `r->top` / exhausted-region replacement strong-CAS + `allocBitmap` & `youngRegionBitmap` publication order vs observer)
  17. `vt_handle_dirty_dpor.c` (`delimcc_oneshot` VT resume `release` store + re-park handle `H2` racing Carrier 2 L1 `specialBuf` compaction `acquire` load & Final-Mark `oldMarkScannedHandle` O(1) skip)
  18. `worker_spin_park_dpor.c` (OWST spin-park-to-condvar `workerSignalEpoch`/`ttspActive` transition + `runningWorkersHint` join & shutdown zero-lost-wakeup / zero use-after-finish)
  19. `span_ring_spmc_dpor.c` (zero-drift direct `#include "HelixSpanRing.h"`: delayed batch spill, owner `HelixSpanLocal_Pop` vs thief `helixSpanSpmcPopBatch` `CAS(head)` race, wraparound reuse, overflow fallback, and Dekker `spanWorkMask` clear-vs-spill completeness)
  20. `termination_rendezvous_dpor.c` (zero-drift direct `#include "HelixSpanRing.h"`: multi-queue `oldMarkWorkingWorkers` / `youngEvacWorkingWorkers` active-worker termination rendezvous across `objQueue` + per-worker `HelixSpanRing` SPMC slots + independent Gate A2 `-DHELIX_GENMC_BROKEN_RELAXED_MODEL=1` visibility self-test)
  21. `caffeine_mpsc_drain_dpor.c` (Caffeine-style lock-free MPSC Treiber push on `specialPendingHead` + 3-state `specialDrainStatus` (`IDLE -> PROCESSING <-> PROCESSING_MORE`) Drain-by-Winner flat-combining across 3 concurrent producers proving 100% lossless zero-stranded-chunk drain and race-free payload handoff under RC11 & ARMv8)
  22. `workqueue_mpsc_dpor.c` (zero-drift direct `#include "HelixWorkQueue.h"`: lock-free MPSC Treiber chunk submission on `mpscHead`, `chunkCount` pre-increment non-underflow ordering, striped monotonic `PublishedBatches`, whole-list `atomic_exchange(NULL)` consumer splice, and lock-free ABA-free `freeCache` chunk recycling across concurrent producers & consumer under RC11 & ARMv8)
  23. `ttsp_target_wake_dpor.c` (directed TTSP target safepoint wake Dekker pair across `SwitchState`/`Admit` vs `acquireCommonLocked` under RC11 & ARMv8)
  24. `satb_ragged_handshake_dpor.c` (FUGC-inspired deterministic ragged-safepoint SATB soft handshake: `satbHasPending`/`satbHandshakeEpoch` `seq_cst` Store-Buffer Dekker completeness, monotonic `PublishedBatches` zero-ABA visibility, `@blocking` `EnterUnmanaged` pre-flush `release->acquire` visibility + zero data races under RC11 & ARMv8, plus RC11 `release`/`acquire` SB self-test)
  25. `hot_free_magazine_dpor.c` (Lock-free `HelixHotFreeMag` `activePoppers`/`draining` `seq_cst` Dekker quiescence barrier + `freeRegionCount` CAS + slot exchange conservation across 2 concurrent poppers and 1 `regionLock` drainer under RC11 & ARMv8)
  26. `scoped_pin_cset_dpor.c` (Scoped transient pinning `transientPinCount`/`csetTable` `seq_cst` Store-Buffer Dekker protocol across `scalanative_GC_pin_scoped` vs Init-Young/Init-Group CSet arming under RC11 & ARMv8)
  27. `stable_ref_lifecycle_dpor.c` (Bitmap-segmented `StableRef` lock-free 2-mask `claimedMask`/`activeMask` slot lifecycle, `dispose()` vs concurrent LVB self-heal `CAS(VAL1 -> VAL1_EVAC)` vs re-`create(VAL2)` zero-resurrection & linearizable `activeCount` under RC11 & ARMv8)
  28. `separate_lockword_evac_dpor.c` (Dual-word `USES_SEPARATE_LOCKWORD` `0x7U` pre-arm -> header CAS -> `0x3U` exchange -> `finalLw` release linearizability + loser `UndoCopy` rollback against concurrent From/To identity hashers and monitor CAS under RC11 & ARMv8)
  29. `active_pool_stripe_contract_dpor.c` (Active Young region pool stripe contraction & replacement linearizability under RC11 & ARMv8)
  30. `demand_trap_arm_dpor.c` (Symmetric `seq_cst` Admit CAS & demand-armed safepoint trap page mutual exclusion under RC11 & ARMv8)
  31. `oom_old_escalation_dpor.c` (Gap-free async Old GC handoff `bgRequestOld -> bgOldRunning -> oldGcActive` reverse-order check and `consecutiveZeroReclaimOldGcs` release-before-`oldGcCount` visibility under RC11 & ARMv8)
  32. `young_full_scan_flag_dpor.c` (O(1) `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` release-set in Init-Young STW, parallel worker & `deferred[]` retry clean-card scanning + `DIRTY -> oldDeltaCards` preservation, and post-worker-join cleanup covering in-place tenured `OLD` regions under RC11 & ARMv8)
  33. `old_live_verified_card_dpor.c` (`youngGcActive`/`oldLiveBitmapValid` `seq_cst` Dekker handoff vs concurrent Old preclear, zero-TOCTOU `filterLiveOld <-> cardVerified` coupling, and concurrent zero-RFO `allocBitmap` release-acquire publication under RC11 & ARMv8)
  34. `atomic_cas_fromspace_store_dpor.c` (Symmetric From-Space/To-Space mismatch canonicalization in `scalanative_GC_helix_atomic_cas_{intptr,ref}` vs concurrent mutator store and evacuation under RC11 & ARMv8)
  35. `racing_pin_cset_dpor.c` (`scalanative_GC_helix_pin` transient-pin `seq_cst` Dekker bracket vs `Init-Young`/`Init-Group` CSet arming + zero-worker-overhead `HelixObject_SynchronizePinHeader` `acq_rel` header synchronization vs `TryInstallForwarding` -> `helix_propagateRacingPin` under RC11 & ARMv8)
  36. `inline_cmpxchg_fastpath_dpor.c` (Inline `Op.CmpXchg` fast-path vs active-GC guard & relaxed card mark under RC11 & ARMv8)
  37. `old_group_snap_1c_dpor.c` (Phase 4.3 late copy vs 1-cycle card pruning race under RC11 & ARMv8)
  38. `direct_page_store_abandon_dpor.c` (Off-heap `DirectPageStore` lock-free `remoteFreeList` CAS/exchange + signed `abandonedLive` exact-once slice reclamation under RC11 & ARMv8)
  39. `ext_pressure_and_pin_fastpath_dpor.c` (`HelixHeap_CompleteExternalMemoryGcCycle` vs concurrent `Cleaner` `add_memory_pressure(-X)` `seq_cst` Dekker baseline & backoff reset under RC11 & ARMv8)
  40. `young_pin_probe_dpor.c` (Young-generation Pin-Probe `HELIX_CSET_YOUNG_PINNED` LVB overwrite vs Card-Scan liveness + FFI `transientPinCount`/`csetTable` `seq_cst` Dekker handshake + `LEAF` WeakRef `CAS(3 -> 5)` latch + secondary `-DHELIX_GENMC_BROKEN_DEKKER_MODEL=1` and `-DHELIX_GENMC_BROKEN_LEAF_WEAK_LATCH=1` negative self-tests under RC11 & ARMv8)
  41. `young_eager_leaf_dpor.c` (Generational eager Young reclamation `HELIX_CSET_YOUNG_EAGER_LEAF` of multi-region `4x Medium LEAF` & `Humongous LEAF` spans: continuation-region LVB overwrite vs Card-Scan liveness + Init-Young/Finish-Young per-constituent `transientPin`/`csetTable` `seq_cst` Dekker handshake + secondary `-DHELIX_GENMC_BROKEN_DEKKER_MODEL=1` negative self-test under RC11 & ARMv8)
  42. `young_pinned_exact_trace_dpor.c` (Exact live-object tracing of cycle-pinned non-leaf Young regions `HELIX_CSET_YOUNG_PINNED`: non-leaf LVB 0 -> 1 `youngWorkQueue` transitive enqueue vs Old dirty-card overwrite + Unmanaged FFI `pin_scoped` `transientPinCount`/`csetTable` `seq_cst` Dekker handshake + atomic `CAS(3 -> 5)` latch & `atomic_exchange(NONE)` disarm + Phase F2a pre-`specialObjects`/pre-reclaim late rescue + dual `allocBitmap`+`liveBitmap` pruning + zero post-disarm `cyclePinYoung` leak across tenuring to `OLD` + 5 secondary negative self-tests `-DHELIX_GENMC_BROKEN_DEKKER_MODEL=1`, `-DHELIX_GENMC_BROKEN_LATE_RESCUE_MODEL=1`, `-DHELIX_GENMC_BROKEN_WEAK_LATCH_MODEL=1`, `-DHELIX_GENMC_BROKEN_OLD_TENURE_PIN_LEAK=1`, and `-DHELIX_GENMC_BROKEN_EARLY_SPECIAL_PRUNE=1` under RC11 & ARMv8)
  43. `recompute_perm_pin_dpor.c` (Incremental atomic permanent-pin recompute `atomic_fetch_and_explicit(~deadPins)` + saturating CAS subtraction on `r->permanentPinCount` vs concurrent Unmanaged FFI `scalanative_GC_helix_pin_raw_ptr` setting a live sibling bit in the exact same 64-granule `pinBitmap` word under RC11 & ARMv8)
  44. `full_stw_cset_dekker_dpor.c` (Full-STW writer-biased `fullStwPinGate` reader/writer exclusion + `seq_cst` CSet Dekker arming/disarming vs concurrent Unmanaged `pin` / `pin_raw_ptr` / `pin_scoped` calls + 2 secondary negative self-tests `-DHELIX_GENMC_BROKEN_EVAC_EXCLUSION=1` and `-DHELIX_GENMC_BROKEN_GATE_DRAIN=1` under RC11 & ARMv8)

### Layer 7 — Zero-Drift Direct-C, Mixed-Size, Runtime Verifier & Whitebox Coverage-Fuzz Gates
Directly check real production C11 source files and compiled Helix binaries (zero hand-copied mirror models; wired into `[4d/5]` of `scripts/check-helix-formal.sh`, executed in BOTH `--quick` and full modes; `REQUIRE_ALL_FORMAL=1` fails closed across ALL Layer-6/7 tools):
- **Clang `-Wthread-safety` & OS Availability Gate (`scripts/check-helix-thread-safety.sh`)**: Gate A rejects 5 injected locking defects (`helix_cond_wait` unlocked, mutex leak, `HELIX_REQUIRES`, `HELIX_EXCLUDES`, `HELIX_GUARDED_BY`); Gate B audits all `gc/helix/*.c` TUs (wide + compressed) with `-Wall -Wextra -Wthread-safety -Werror` (plus `-Wunguarded-availability-new -mmacosx-version-min=10.13` on macOS). Also enforced by default inside `scripts/test-helix-c.sh`, paired with zero-tolerance linker-warning checks (`helix_check_linker_warnings`).
- **Env Registry Drift, Compat Expiry & Benchmark Hygiene Gate (`scripts/check-helix-hygiene.py`, wired as `[Static Gate 6d]` in `scripts/check-helix-static-gates.sh`)**: tokenizes all `gc/helix/*.{c,h}` sources to enforce 1:1 registration between runtime `"GC_HELIX_*"` env vars and `REGISTERED_HELIX_ENV_VARS` in `bench/helix/lib/common.py`, fails closed on any expired or triggerless `compat: expires: YYYY-MM-DD (<concrete removal condition>)` marker, and runs Gate A/B `--self-test` covering cgroup `floor(quota/period)` vs `cpuset` `parallelism` / `burst_unbounded`, linker warnings, ambient env scrubbing, `ABBA` thermal-drift cancellation, and quiet-host `exit 3` (`BENCH_EXIT_INCONCLUSIVE`).
- **Compile-Time LLVM IR Transitive Call-Graph Gate (`scripts/check-helix-calls.py`, wired as `[Static Gate 7/7]` in `scripts/check-helix-static-gates.sh`)**: emits LLVM IR (`clang -emit-llvm -S -O1`) across all `gc/helix/*.c` TUs and enforces strictly isolated per-category transitive call-graph contracts (`SIGNAL_HANDLER_ROOTS` strict async-signal-safe allowlist + zero indirect calls + zero annotation bypass, `SWITCH_STATE_AND_BARRIER_FAST_ROOTS` zero heap/stdio/GC-cycle calls outside `HELIX_CALLS_CHECKED`-audited cold helpers, `STW_COORDINATOR_ROOTS` zero `scalanative_GC_yield`/heap/`malloc` outside `HELIX_CALLS_CHECKED`), with 4 built-in Gate A negative self-tests.
- **CBMC Real-C Bit-Precise Formal Gate (`scripts/check-helix-cbmc.sh`, `nativelib/src/test/formal/helix/cbmc/`)**: directly compiles 7 production C TUs (`HelixGrouping.c` [256 MiB cap `--64`/`--32`, 4× Medium Super-Region atomicity/pin-closure, & `trackedRegionSortKey` total-order isomorphism `--64`/`--32` proofs], `HelixAssist.c` + split `HelixLiveBytesCache` [`--64`/`--32`], `HelixPolicy.c` Core + split `WindowClimber` [`--64`/`--32`], `HelixBackingStore.c` + `HelixPolicy.c` [`--64`/`--32` No-MMU SRAM arena, Playdate `realloc`, and `16–64 KiB` micro-regions], `HelixMemoryControl.c`, `HelixPlatformPolicy.c` + `HelixFramePacing.c`) + 5 direct-header harnesses (`cbmc_simd_bitmap_refs_harness.c` Shift=3/4 including `HelixSimd_XorDiffOr64`, carry-free 64-bit SWAR card masks, `HelixSimd_ClearIfDirtyRange`, + split `HelixFreqSketch`/`SketchHalve64B`, `cbmc_decay_wheel_harness.c` Mode 1/2/3 `--64`/`--32`, `cbmc_region_conservation_harness.c` 3-way split Mode 1/2/3 `--64`/`--32` including `HelixHotFreeMag` staging/pop/drain, `DeferFreeOldBatchSTW`, & `transientPinCount` conservation/underflow-freedom, `cbmc_stable_ref_harness.c` `--64`/`--32` verifying `HelixStableRef_DecodeHandle`, `activeMask ⊆ claimedMask`, and `activeCount` bounds, and `cbmc_separate_lockword_harness.c` `--64`/`--32` directly `#include`-ing production `objectHeader.h` + `HelixObject.h` to prove `USES_SEPARATE_LOCKWORD` 16B compact-classRef & 8B 32-bit header `0x7U` pre-arm / `0x3U` seal / `UndoCopy` scrub linearizability; **53 proof configurations, each run twice = 106 LPT-parallel runs [53 Gate A SAT mutant counterexamples + 53 Gate B UNSAT proofs]** across `--64` and `--32 --arch i386`; `HelixSimd.h` verified via `-DHELIX_SIMD_TSAN=1` C11 parity + algebraic signed-bias/lane-overflow bounds, paired with `check-helix-mca.sh` Gate 3/3 hardware NEON/AVX2 256-mask parity) with `cbmc --slice-formula --bounds-check --pointer-check --signed-overflow-check --undefined-shift-check` (non-vacuous end-of-`main` Gate A + Gate B `VERIFICATION SUCCESSFUL`).
- **`herd7` Mixed-Size ARMv8 Weak-Memory Gate (`scripts/check-helix-herd7.sh`, `nativelib/src/test/formal/helix/herd7/`)**: complements GenMC by verifying 10 mixed-size ARMv8 litmus models (`5` negative / `5` positive) under `herd7 -variant mixed -variant neon` (Gate A `*_broken.litmus` -> `Sometimes`; Gate B `*_ok.litmus` -> `Never`): 1B mutator `STRB` dirty marks vs 8B SWAR `LDR X` (offset `+0` & `+3`), true 128-bit NEON `LDR Q0,[X1]` + `MOV X5,V0.D[1]` (`card_1b_offset_16b_neon_{broken,ok}.litmus`), concurrent non-STW 1B `STRB` × adjacent 1B `CASAB(0->2)` + 8B `LDR X` (`card_1b_concurrent_cas_strb_{broken,ok}.litmus`, forbidding all `byte+0 != 1` values `0/2/512/514`), and concurrent non-STW 32-bit compressed 4B `CASAL W` × adjacent 4B `STLR W` + 8B `LDAR X` (`compressed_4b_lvb_cas_store_{broken,ok}.litmus`).
- **`libFuzzer` In-Process Whitebox Swarm & Reachability Fuzzer (`scripts/check-helix-libfuzzer.sh`, `nativelib/src/test/formal/helix/fuzz/helix_state_fuzzer.c`)**: links real Helix GC runtime with `-fsanitize=fuzzer,address,undefined -DGC_ASSERTIONS` (Homebrew LLVM on macOS, Clang on Linux) in both wide and `--compressed` modes strictly inside `target/Debug/formal-runs/libfuzzer/` (`-artifact_prefix`, `-len_control=0`, `GC_HELIX_VERIFY=1`, `GC_HELIX_CHECKMARK=1`), applying deterministic 64-bit `SwarmMask` feature subsetting (`HELIX_FUZZ_SWARM_SEED` / `HELIX_FUZZ_FIXED_SWARM_MASK`) + periodic `GC_HELIX_NOCACHE` slow-path toggling and failing closed (`_Exit(86)`) via `HELIX_FUZZ_REQUIRE_REACH=1` (`[HelixFuzzReach]`) if any post-prewarm subsystem milestone (`young`, `old`, `full`, `barriers`, `large`, `weak_pin`, `nocache`, `sched`) is vacuous (`=0`).
- **Online Lock-Order Verifier, Seeded Schedule Perturbation, Slow-Path Direct-Through Stress, Shadow Checkmark, Quarantine Ring & Micro-Chaos (`HelixLockdep.{h,c}`, `HelixSched.{h,c}`, `HelixVerify.{h,c}`, `[Test 56]`, `[Test 58]`, `[Test 104]`, `[Test 105]`, `[Test 110]`)**: `GC_HELIX_LOCKDEP=0|1|strict` zero-malloc 256-bit transitive lock-order & managed-boundary lock-hold verifier (compiled in only under `-DGC_ASSERTIONS` on multithreaded MMU builds; 0 bytes/instructions/symbols in release & `NO_MMU` builds; verified by `[Test 104]`), `GC_HELIX_SCHED_SEED=<hex|dec|auto>` (`./scripts/test-helix-c.sh --sched-seed <seed|auto>`) lock/STW-safe test-name-addressed deterministic PRNG concurrency perturbation & `SIGABRT` failure-replay banner (compiled out to 0 bytes/symbols outside `-DGC_ASSERTIONS`; verified by `[Test 110]`), `GC_HELIX_NOCACHE=1` (`./scripts/test-helix-c.sh --nocache`) zero-fast-path-overhead TLAB clamping (`limit = cursor` over 512B 1-word slices) + `hotFreeMag` bypass forcing 100% of allocations through slow-path handshakes/triggers/locks (verified across all 129 C tests and `[Test 105]`), `GC_HELIX_VERIFY=1` full-phase STW invariant checker, `GC_HELIX_CHECKMARK=1` zero-extra-RAM Yuasa-SATB shadow transitive-closure verifier (reusing idle `scannedBitmap` inside Final-Mark; exempt from `< 1.0 ms` STW gate when enabled), `GC_HELIX_HISTOGRAM=1` / `GC_HELIX_HISTOGRAM_TOP=N`, `GC_HELIX_QUARANTINE=0..16` + `GC_HELIX_QUARANTINE_PROT=1`, `GC_HELIX_STRESS_EVAC=1`, and `GC_HELIX_RACE_JITTER=1`.

---

## 2. Exact Validation Command Checklist

Run all commands from the repository root (portable across macOS and Linux):

```bash
# 1. Seven-Layer Formal, Quantitative, Microarchitecture, Weak-Memory & Zero-Drift Gate (fail-closed, LPT-parallel DAG)
#    Parallelism & fail-closed contract:
#    - `FORMAL_JOBS`, `APALACHE_JOBS`, `CBMC_JOBS`, `CBMC_HEAVY_JOBS`, `GENMC_JOBS`, `PACING_JOBS`, `HERD7_JOBS`, `HELIX_TSA_JOBS`
#      accept integers in `1..256` (default: host/cgroup `cpuset` parallelism, `floor(quota/period)` CPU quota, P-core & physical/cgroup RAM
#      probed via `scripts/helix-host-resources.sh`, strictly flooring at `1` on small-RAM CI runners and scaling smoothly up to 196+ GiB servers;
#      optional `HELIX_MEM_LIMIT_GIB` cap); any empty, non-numeric, or out-of-range override fails closed immediately with `exit 2`.
#    - `--serial` or `FORMAL_SERIAL=1` forces sequential `jobs=1` execution (and rejects conflicting `--jobs` with `exit 2`).
#    - `check-helix-pacing.py` runs its 4 stateless gates (`derandomize=True, database=None`, zero mutable C globals) in parallel
#      without sharding Gate C's trajectory, guaranteeing bit-identical corpus verification between `PACING_JOBS=1` and `PACING_JOBS=N`.
#    - `--quick` runs ALL Layer-6/7 tools in parallel including TSA/CBMC/herd7/libFuzzer with RC11 GenMC + 200-run wide fuzz + length-10 TLA+ + deep simulate;
#      drop `--quick` for RC11+ARM8 GenMC + wide/compressed fuzz + length-16 TLA+ + deep simulate.
REQUIRE_ALL_FORMAL=1 ./scripts/check-helix-formal.sh --quick
./scripts/check-helix-workspan.py                            # Layer 3 Z3 + 6-topology DES
./scripts/check-helix-pacing.py                              # Layer 5 full 150-trace DES + Hypothesis (PACING_JOBS parallel)
./scripts/check-helix-roofline.py                            # Layer 4 Roofline + host offsetof isolation
./scripts/check-helix-mca.sh                                 # Layer 4 SIMD / instruction budget + llvm-mca
REQUIRE_GENMC=1 ./scripts/check-helix-genmc.sh               # Layer 6 all 44 RC11 + ARMv8 DPOR kernels (LPT-parallel)
./scripts/check-helix-thread-safety.sh                       # Layer 7 Clang -Wthread-safety + OS availability gate
./scripts/check-helix-hygiene.py --self-test                 # Layer 7 GC_HELIX_* 1:1 registry, compat expiry & benchmark hygiene self-test
./scripts/check-helix-static-gates.sh                        # Unified Static Gates 1-7 (TSA, Roofline, SIMD/MCA, NO_MMU, Playdate M7, CSA, Hygiene, LLVM IR Call-Graph)
REQUIRE_CBMC=1 ./scripts/check-helix-cbmc.sh                 # Layer 7 CBMC 53 real-C bit-precise configs (106 LPT Gate A SAT + Gate B UNSAT runs: --64 & --32 --arch i386)
REQUIRE_HERD7=1 ./scripts/check-helix-herd7.sh               # Layer 7 herd7 10 mixed-size ARMv8/NEON proofs (HERD7_JOBS parallel)
REQUIRE_LIBFUZZER=1 ./scripts/check-helix-libfuzzer.sh       # Layer 7 libFuzzer + ASan/UBSan swarm/reachability fuzzer (wide)
REQUIRE_LIBFUZZER=1 ./scripts/check-helix-libfuzzer.sh --compressed  # Layer 7 libFuzzer (32-bit compressed refs)

# 2. Host C Unit & Concurrency Test Matrix (159/159 tests: default, --compressed, --compressed-shift4, --nocache, --sched-seed, --asan --compressed, --ubsan, --tsan)
TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh
TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --compressed
TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --compressed-shift4
TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --compressed --compact-header
TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --nocache
TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --sched-seed 0x20261228
TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --asan --compressed
TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --ubsan
TMPDIR="$PWD/target/Debug" ./scripts/test-helix-c.sh --tsan

# 3. Cross-Platform 32-bit & No-MMU Syntax Audit (Apple Watch ARMv7k/ARM64_32 ILP32 MT + ST No-MMU, Host ST No-MMU)
GC_DEFS=(-DSCALANATIVE_GC_HELIX -DSCALANATIVE_GC_CONFIG_LOG_LEVEL=GC_LOG_LEVEL_WARN \
  -DSCALANATIVE_GC_CONFIG_TIME_RATIO=0.05 -DSCALANATIVE_GC_CONFIG_MAX_FREE_RATIO=0.8 \
  -DSCALANATIVE_GC_CONFIG_FREE_RATIO=0.5 -DSCALANATIVE_GC_CONFIG_SYNC_TIMEOUT_MS=60000ULL \
  -DSCALANATIVE_GC_CONFIG_SYNC_WARNING_INTERVAL_MS=10000ULL -DSCALANATIVE_GC_CONFIG_STATS_ENABLED=0 \
  -DSCALANATIVE_GC_CONFIG_METRICS_ENABLED=1)
for tgt in armv7k-apple-watchos8.0 arm64_32-apple-watchos8.0; do
  for mode in -DSCALANATIVE_MULTITHREADING_ENABLED -DSCALANATIVE_GC_HELIX_NO_MMU=1; do
    for f in nativelib/src/main/resources/scala-native/gc/helix/*.c; do
      clang -fsyntax-only -Wno-incompatible-sysroot -target "$tgt" \
        -Wall -Wextra -Wthread-safety -Werror -Wno-unused-parameter \
        "${GC_DEFS[@]}" "$mode" \
        -Inativelib/src/main/resources/scala-native/gc \
        -isystem nativelib/src/main/resources/scala-native "$f" || exit 1
    done
  done
done

# 4. Real Linux Docker Verification (64-bit x86_64 + 32-bit i386 MT + 32-bit i386 ST No-MMU symbol purity)
# 4a. Linux 6.8 x86_64 C test suite (124/124 PASS; exercises membarrier=enabled & Linux futex):
docker run --rm --platform linux/amd64 -v "$PWD:/work" -w /work genmc/genmc:latest bash -c \
  'TMPDIR=/work/target/Debug ./scripts/test-helix-c.sh && rm -rf /work/target/Debug/helix_gc_test* /work/core /work/qemu_helix_gc_test*.core'
# 4b. Real 32-bit i386/alpine Linux full C test suite (124/124 PASS) + ST No-MMU 0-mmap/0-pthread symbol audit:
docker run --rm --platform linux/386 -v "$PWD:/work" -w /work helix-i386-dev:local sh -c '
  set -e
  TMPDIR=/work/target/Debug CC=clang ./scripts/test-helix-c.sh
  rm -rf /work/target/Debug/helix_gc_test* /work/core /work/qemu_helix_gc_test*.core
  OUT=/work/target/Debug/i386_nommu_audit; mkdir -p "$OUT"; trap "rm -rf $OUT" EXIT
  for f in nativelib/src/main/resources/scala-native/gc/helix/*.c; do
    clang -std=gnu11 -O2 -Wall -Wextra -Wthread-safety -Werror -Wno-unused-parameter \
      -DSCALANATIVE_GC_HELIX -DSCALANATIVE_GC_HELIX_NO_MMU=1 \
      -DSCALANATIVE_GC_CONFIG_LOG_LEVEL=GC_LOG_LEVEL_WARN -DSCALANATIVE_GC_CONFIG_TIME_RATIO=0.05 \
      -DSCALANATIVE_GC_CONFIG_MAX_FREE_RATIO=0.8 -DSCALANATIVE_GC_CONFIG_FREE_RATIO=0.5 \
      -DSCALANATIVE_GC_CONFIG_SYNC_TIMEOUT_MS=60000ULL -DSCALANATIVE_GC_CONFIG_SYNC_WARNING_INTERVAL_MS=10000ULL \
      -DSCALANATIVE_GC_CONFIG_STATS_ENABLED=0 -DSCALANATIVE_GC_CONFIG_METRICS_ENABLED=1 \
      -Inativelib/src/main/resources/scala-native/gc -isystem nativelib/src/main/resources/scala-native \
      -c "$f" -o "$OUT/$(basename "$f" .c).o"
  done
  ! nm -u "$OUT"/*.o | grep -Eq "[[:space:]](mmap|munmap|madvise|mprotect|pthread_create|pthread_mutex_lock|pthread_cond_wait)$"
'
# 4c. Real Win32 & Win64 cross-compile (optional when touching _WIN32 code in HelixSyncPrimitives.h/HelixDecay.c/HelixHeap.c):
#     i686-w64-mingw32-gcc (Win32 -Werror + 0 symbols) & x86_64-w64-mingw32-gcc (Win64 full compile).

# 5. Formatting & Lint (portable across macOS & Linux; format ONLY modified C/H files)
CLANG_FORMAT_PATH="${CLANG_FORMAT_PATH:-$([ -x /Library/Developer/CommandLineTools/usr/bin/clang-format ] && echo /Library/Developer/CommandLineTools/usr/bin/clang-format || command -v clang-format || command -v clang-format-14 || true)}"
[ -n "$CLANG_FORMAT_PATH" ] || { echo "ERROR: clang-format not found" >&2; exit 1; }
"$CLANG_FORMAT_PATH" -i <modified_c_and_h_files>
CLANG_FORMAT_PATH="$CLANG_FORMAT_PATH" CHECK_MODIFIED_ONLY=1 ./scripts/check-lint.sh
```

---

## 3. Mandatory Pre-Push Local Performance Gate (>= 60s Sustained, Quiet-Host `exit 3`, `ABBA` Interleaving)

Before **every** push touching Helix GC C/Scala runtime, lowering, or scheduling paths, relink fresh ReleaseFast binaries and pass the local performance gates on a **100% quiet host** (enforced via `bench/helix/run.py --require-quiet-host`, which returns **`exit 3` (`BENCH_EXIT_INCONCLUSIVE`)** when 1-minute load ratio exceeds `--max-quiet-load-ratio`, scrubs ambient `GC_HELIX_*` variables unless `--preserve-helix-env` is explicitly passed, and discloses dual-metric `parallelism` vs `floor(quota/period)` `quota_cpus` + `burst_unbounded`) with **at least 60 seconds per measurement run** (10s spot-checks are too short to expose sustained drift, leaks, or rare livelocks/hangs):

- **Counterbalanced `ABBA` Paired Interleaving**: Any head-to-head baseline vs candidate (or Helix vs Commix) measurement must execute in counterbalanced `ABBA` blocks (`A, B, B, A, ...` via `build_abba_schedule` + `summarize_abba_pairs` in `bench/helix/lib/common.py`) rather than `AABB` or un-alternated `ABAB` so first-order thermal/frequency drift cancels to zero.
- **gRPC STW/TTSP Regression Gate (`scripts/check-helix-ttsp-gate.py --run-gate`)**: default `--duration 60` (`warmup=5s`, `3` rounds, `128M`, `--nprocs 2`, `--diag-us 1000`) across `echo`, `nested`, `server_stream` (`c=8, 32`), verifying zero fatal anomalies/crashes/timeouts, zero `full_stw`, zero zero-CSet storms, zero `old_crdt_stw`, and non-regression against baseline.
- **Core Sustained & Flagship Suites (`bench/helix/suites/`)**: `medium_buf.py` (`60s/tier`), `game_loop.py` (`60s` real-time frame count per tier: `3000@50fps` / `3600@60fps` / `7200@120fps`), `http4s_doubling.py` (`60s/phase`), paired with `sjsonnet.py` (`ABBA`-interleaved multi-rep flagship + 2x doubling-ladder SHA-256 bit-identical correctness & latency gate).

Whenever changing pacing, region sizing, card sweeping, work stealing, Old Mark / Phase-4 concurrency, or STW root scanning, run the full **2x heap-doubling sweep** rather than spot-checking only 1–2 heap sizes:

- **Doubling Ladder (11 Tiers)**: `16M -> 32M -> 64M -> 128M -> 256M -> 512M -> 1G -> 2G -> 4G -> 8G -> 12G` (scaling live Old-gen sessions proportionally at each step to maintain realistic ~22–44% live occupancy while exercising both Young GC and Old Mark + Group Evacuation):
  - **`16M / 32M / 64M`**: tight reserve headroom, `regionSize = 256 KB`, active-region pool `1 -> 2` stripe threshold (`64` regions).
  - **`128M / 256M / 512M`**: `256 KB` regions scaling up to the `2,048`-region cap, `2 -> 4` stripe fission (`128` regions), `youngBits` fast-path boundary.
  - **`1G / 2G / 4G / 8G / 12G`**: every `regionSize` power-of-2 step-up (`512 KB -> 1 MB -> 2 MB -> 4 MB -> 8 MB`), LAFF low-address `h = 1..3` Humongous arrays, multi-group Old HOH evacuation, and concurrent Young-during-OldMark / Phase-4 scheduling.
- **Required Diagnostics & Pass Criteria**:
  - Enable `SCALANATIVE_GC_LOG_LEVEL=WARNING` and `GC_STATS_FILE` on every tier (and `DEBUG` on any tier showing an anomaly).
  - Assert **0 HTTP/load errors**, **0 unexpected Full-STW collapses (`phase == "stw"`)**, **0 evacuation aborts**, and **0 parallel skew warnings** (`StwScanRoots`, `YoungEvac`, `OldUpdateRefs`, `OldMark`).
  - Always inspect **`STW Work`** separately from **`TTSP`** (Time-To-SafePoint): flat `STW Work` with elevated `TTSP` diagnoses concurrent GC/mutator CPU oversubscription (e.g. concurrent `OldMark` holding `taskDispatchLock` while Young GC falls back single-threaded), rather than STW root-scan slowness.
  - Always check steady-state Young GC duration **during** concurrent Old Mark & Phase 4 (flagging any >2x single-thread fallback cliff).
  - Pair with the 11-case `sjsonnet` real-world + benchmark suite verifying **11/11 SHA-256 bit-identical output** and no throughput regression vs baseline / `Commix`.

---

## 4. Pre-Commit Code Review Checklist

1. Audit the full `git diff` and every new or modified file line-by-line across all 6 review dimensions:
   - Correctness & C/Python/formal formula parity
   - Concurrency, memory ordering, lock-order DAG (`HelixLockdep`), TSan/ASan/UBSan & IEEE-754/integer overflow UB
   - GC write/load barriers, pinning, safepoints, slow-path `--nocache` handshakes, fork/shutdown/quiesce lifecycles
   - ABI (`sizeof(HelixRegion) == 64`, `HelixBarrierState`) & 32-bit compile guards (no platform header like `<intrin.h>` before the `SCALANATIVE_GC_HELIX` guard, zero linker warnings)
   - Performance regressions, skew/thrashing, and non-vacuous test/fuzzer reachability assertions (`[HelixFuzzReach]`)
   - Edge cases, `GC_HELIX_*` 1:1 registry / `compat: expires:` hygiene, error handling & doc/CLI hygiene
2. Run every applicable verification gate from Section 2 (static gates + hygiene self-test, C test matrix including `--nocache`, fuzzer reachability, cross-platform 32-bit audit, lint) and Section 3 (doubling-ladder benchmark sweep when touching performance/concurrency paths).
3. Classify every review finding as `BLOCKER`, `MAJOR`, or `MINOR` with exact `file:line` evidence. Every credible `BLOCKER` or `MAJOR` finding must be fixed (or disproved with `file:line`, test, or formal proof evidence) and re-verified across affected gates until clean (`0 BLOCKERS / 0 MAJORS`).

---

## 5. Isolated Formal Toolchain Paths (Do Not Pollute Global Environment)
- Lean `4.19.0`: `target/Debug/formal-tools/lean-extract/lean-4.19.0-*/bin/lean` (or `LEAN_BIN` / `PATH` on Linux & macOS)
- Apalache `0.63.0` (Java 21+): `target/Debug/formal-tools/apalache-extract/apalache-0.63.0/bin/apalache-mc` (or `APALACHE_BIN` / `PATH`)
- Z3 + Hypothesis Python venv: `target/Debug/formal-tools/z3-venv/bin/python`
- GenMC `0.20.0` (RC11/ARMv8 DPOR): native `genmc` (`GENMC_BIN` / `PATH`, recommended on Linux) or Docker `genmc/genmc:latest`
- CBMC `6.11.0` (real-C bounded model checker): `cbmc` on `PATH` (`macOS`: `brew install cbmc`; `Linux`: distro package or upstream release binary via `CBMC_BIN`)
- Clang with `libFuzzer` + sanitizers: `macOS`: Homebrew LLVM `/opt/homebrew/opt/llvm/bin/clang` (`brew install llvm`, since Apple Clang lacks `libclang_rt.fuzzer_osx.a` & LSan); `Linux`: system `clang` (`clang-16`/`17`/`18`/`19`)
- `herd7` / `litmus7` (`herdtools7`, mixed-size ARMv8): `~/.opam/default/bin/herd7` (`opam install herdtools7`)

---

## 6. Cross-Platform Development & Multi-OS Optimization Parity (Linux ↔ macOS ↔ Windows ↔ FreeBSD/OpenBSD/NetBSD / 32-bit / Embedded)

Because Helix GC is actively developed across **Linux and macOS** machines (from small-RAM CI containers up to 196+ GiB remote Linux servers) and targets **Linux, macOS/iOS, Windows, FreeBSD, OpenBSD, NetBSD**, 32-bit, and bare-metal embedded environments, every contributor **must** uphold the following cross-platform invariants:

1. **C/H Platform Guards, Availability & Data Models**:
   - Keep the exact file preamble order in every `gc/helix/*.c`: optional `#ifdef __linux__` / `_GNU_SOURCE` or POSIX feature-test macro -> `#include <stdint.h>` -> `#if defined(SCALANATIVE_GC_HELIX)` before any OS-specific headers (`<intrin.h>`, `<mach/...>`, `<sys/syscall.h>`, `<sys/umtx.h>`, `<sys/futex.h>`, `<os/signpost.h>`).
   - **BSD Visibility Rule**: Never force `#define _XOPEN_SOURCE` on `__FreeBSD__`, `__OpenBSD__`, `__NetBSD__`, or `__DragonFly__` — BSD libc headers expose full POSIX.1-2008 plus native BSD extensions (`<sys/umtx.h>`, `<sys/futex.h>`, `sched_getcpu`, `ucontext_t`) by default, whereas forcing `_XOPEN_SOURCE` suppresses `__BSD_VISIBLE` / `_NETBSD_SOURCE`.
   - Guard all macOS newer-SDK APIs (`os_signpost`, `os_sync_wait_on_address`) with `__builtin_available(...)` / `__has_include(...)` checks so macOS `-Wunguarded-availability-new -mmacosx-version-min=10.13` stays warning-free when code is authored on Linux.
   - Guard all OS-specific syscalls (`membarrier`, `FUTEX_*`, `UMTX_OP_*`, `MADV_HUGEPAGE`, `sched_getcpu`) with explicit OS + version/header feature guards (`#if defined(__linux__)`, `#if defined(__FreeBSD__) && __has_include(<sys/umtx.h>)`, `#if defined(__FreeBSD_version) && (__FreeBSD_version >= 1301000)`, `#if defined(__OpenBSD__) && __has_include(<sys/futex.h>)`) so glibc, musl (`i386/alpine`), macOS, FreeBSD, OpenBSD, NetBSD, and Windows stay warning-free.
   - Never assume `sizeof(void *) == 8` (32-bit ILP32 Linux/WatchOS/Cortex-M7) or `sizeof(long) == 8` (Win64 LLP64): use `size_t`/`uintptr_t`/`uint64_t`/`PRIu64`/`%zu`, and cast `size_t` to `(uint64_t)` before comparing against `UINT32_MAX` to avoid 32-bit GCC `-Wtype-limits`.
2. **Multi-OS Optimization Parity Mandate**:
   - Whenever optimizing an OS-level primitive — STW synchronization/wakeup, TTSP event waits, current-CPU / NUMA probing, virtual-memory decay/decommit syscalls, thread naming/QoS, or profiling/tracing — **never leave non-Linux platforms behind with a degraded path** when an equivalent public OS API exists. Every optimization must be evaluated and landed consistently across all Scala Native target OSes (public SDK APIs only, zero private/undocumented SPIs):
     - **Linux (glibc & musl, 64/32-bit)**: `sched_getcpu()` (lazy-probed vDSO) + 64-bucket `SYS_futex` (`FUTEX_WAIT_PRIVATE`/`FUTEX_WAKE_PRIVATE`) remote-CPU-first wakeup + Target-One-Straggler TTSP + `ftrace` / Perfetto / `madvise` cgroup protection.
     - **macOS / iOS (14.4+ & `<14.4`, arm64/x86_64/watchOS)**: 64-bucket `os_sync_wait_on_address` / `os_sync_wake_by_address_all` remote-bucket-first wakeup (deferring `helixCurLastStraggler` last) + Target-One-Straggler TTSP; runtime `<14.4` fallback uses 2-pass remote-first `wakeupCond` + `os_signpost` / Mach VM tags.
     - **Windows (`_WIN32`, Win64/Win32)**: zero-syscall `GetCurrentProcessorNumberEx` / `GetCurrentProcessorNumber` (`HelixHeap_CurrentCpuId` + `parkedCpu`) + 2-pass remote-core-first `SetEvent` (`parkedCpu != myCpu` first, coordinator core last).
     - **FreeBSD (CI FreeBSD 14.4, 13.1+)**: `sched_getcpu()` (`__FreeBSD_version >= 1301000`) + 64-bucket `_umtx_op` (`UMTX_OP_WAIT_UINT_PRIVATE`/`UMTX_OP_WAKE_PRIVATE`) true per-CPU remote-core-first wakeup + Target-One-Straggler TTSP (async-signal-safe).
     - **OpenBSD (6.2+)**: 64-bucket `futex(2)` (`<sys/futex.h>`, `FUTEX_WAIT`/`FUTEX_WAKE`) remote-bucket-first wakeup (deferring `helixCurLastStraggler` last) + Target-One-Straggler TTSP (async-signal-safe).
     - **NetBSD (CI NetBSD 10.1) & other POSIX**: per-thread `wakeupCond` with 2-pass remote-first `resumeThreads` (waking non-straggler mutators before `helixCurLastStraggler`), keeping zero unverified non-standard syscalls.
     - **32-bit & Freestanding / Embedded (`NO_MMU`, Playdate Cortex-M7)**: zero OS-VM / pthread symbols, 0-overhead compile-out of MMU/multithreaded wait queues, strict 64B/128B struct ABI & stack-frame budgets.
3. **Mach-O vs ELF Symbol & LLVM IR Parity**:
   - Clang on macOS emits Darwin Mach-O alias symbols (`@"\01_write"`, `$NOCANCEL`, `$UNIX2003`, `$DARWIN_EXTSN`, `$INODE64`) and leading underscores (`_mmap`), whereas Linux ELF emits plain `@write` / `mmap`.
   - Any script parsing LLVM IR or `nm` output (such as `scripts/check-helix-calls.py` and Static Gate 4 ST NO_MMU symbol purity) **must** normalize/match both ELF and Mach-O forms and be tested on both OSes when modified.
4. **Portable Shell & Python Tooling (GNU Linux ↔ BSD macOS)**:
   - Never use GNU-only (`sed -i`, `stat -c`, `readlink -f`, `grep -P`, `xargs -r`, `date +%s%N`, `nproc`-only) or macOS-only (`sysctl`-only, `/usr/bin/time -l`, `/Library/Developer/...`, `codesign`-only) commands in `scripts/` without cross-OS fallbacks.
   - Keep all temporary artifacts, compiled binaries, and caches strictly under `target/Debug/` (never `/tmp` or `/var/folders`), and pass `TMPDIR="$PWD/target/Debug"`.
   - Always probe CPU & RAM portably via `scripts/helix-host-resources.sh` (or `probe_host_cpu_budget()` in `bench/helix/lib/common.py`), which read `sysctl hw.memsize` (macOS/BSD) or `/proc/meminfo` (Linux), clamp to cgroup v2 (`memory.max`, `cpu.max`) / cgroup v1 (`memory.limit_in_bytes`, `cpu.cfs_quota_us`) using integer `floor(quota / period)`, track `cpuset` `parallelism` and `burst_unbounded` separately, and compute MiB via `awk` (32/64-bit shell safe). Concurrency must strictly floor at `1` on small-RAM CI (2–7 GiB) and scale smoothly up to `196+ GiB` servers (with optional `HELIX_MEM_LIMIT_GIB` cap).
5. **Formal & Sanitizer Parity Across OSes**:
   - **GenMC Direct-Header Discipline**: Headers directly `#include`d by Layer-6 GenMC kernels (`HelixSpanRing.h`, `HelixWorkQueue.h`, etc.) must avoid GenMC-unsupported LLVM intrinsics (e.g., variable-length `memcpy`) and update all DPOR kernel call sites when helper signatures change. Always verify with real `REQUIRE_GENMC=1 ./scripts/check-helix-genmc.sh` (native on Linux or Docker on macOS), not just host C/TSan compilation.
   - **Sanitizers & Architecture Coverage**: On Linux, TSan runs under `setarch x86_64 -R` (ASLR disabled, handled automatically by `scripts/test-helix-c.sh`) and ASan enables LSan by default; on macOS, use `--lsan` (Homebrew LLVM) for leak checks and verify Linux `x86_64` + 32-bit `i386/alpine` via Docker (Section 2 Step 4). Conversely, Linux developers modifying SIMD (`HelixSimd.h`), sync primitives (`HelixSyncPrimitives.h`), decay (`HelixDecay.c`), or LLVM IR/call-graph scripts should verify both SSE2/AVX2 and ARM64/NEON + macOS/BSD/Windows availability and symbol compatibility before pushing.
