/-
  HelixBarrierSoundness.lean
  Lean 4.19.0 Mechanized Compiler-to-Runtime Barrier Soundness Bridge (Zero `sorry`)

  Bridges `HelixBarrierVerifier.scala` (`V1..V6`) on lowered Scala Native NIR to
  Helix GC's concurrent collector invariants across all 5 execution phases:
    - `Idle`
    - `OldMarking`
    - `YoungEvac`
    - `OldGroupEvac`
    - `CoRunMarkAndYoungEvac`

  Proves (with zero `sorry` and zero `Classical.choice`):
    1. `lvb_preserves_tospace`
    2. `verified_step_preserves_invariants`
    3. `verified_program_sound`
    4. `missing_raw_to_ref_lvb_violates_tospace_counterexample`
    5. `post_safepoint_fresh_elision_loses_card_and_satb_counterexample`
    6. `cfg_fixpoint_implies_all_paths_sound` (Arbitrary-CFG Monotone Worklist
       Fixed-Point Abstract Interpretation Soundness for V2/V3/V4/V6 across
       arbitrary non-RPO / looping CFGs)
    7. `broken_non_rpo_single_pass_misses_card_counterexample` (Witnesses why
       single-pass `Graph.all` traversal without fixed-point iteration misses
       pending card marks on `entry -> elseL -> doneL -> thenL` diamonds)
    8. `lvb_phi_merge_closed_sound` & `broken_open_phi_merge_violates_tospace_counterexample`
       (Closed universal `.forall` LVB `doneL` block-parameter merge soundness vs
       unsound existential `.exists` merge)
    9. `combined_evac_mark_gate_elides_lvb_and_satb_sound`,
       `safepoint_free_call_preserves_gate_and_invariants`,
       `evac_only_gate_unsound_for_satb_elision_counterexample`,
       `prestrip_rce_no_duplicate_writes_and_midstrip_counterexample`
       (Dual `(evacActive | markingActive) == 0` write-loop & `SafepointFreeCallee`
       soundness + pre-strip RCE non-duplication + counterexamples)
   10. `raw_compressed_eq_sound_when_not_evac`,
       `raw_compressed_slot_transfer_sound_when_idle`,
       `raw_compressed_eq_and_transfer_unsound_during_evac_counterexample`
       (Generalized `Fieldload` & `Arrayload` raw 32-bit equality and raw 32-bit
       compressed slot-to-slot transfer soundness + evacuation counterexamples)
   11. `cluster_confined_pin_elision_sound` &
       `unpinned_loop_carried_enc_across_strip_safepoint_stale_counterexample`
       (Intra-cluster multi-block control-flow confined `GCHelixPinRefReg` elision
       vs strip-safepoint root scanning counterexample)
   12. `single_null_branch_decode_equiv`,
       `counted_ine_and_affine_strip_rce_bitvec_sound`,
       `affine_rce_32bit_guard_overflow_counterexample`
       (Single-branch null-checked decode equivalence + `BitVec 32`/`BitVec 64`
       `!=` counted-loop and 64-bit widened affine RCE overflow-freedom + 32-bit
       overflow counterexample)
   13. `lazy_sunk_compressed_decode_sound`,
       `sunk_nonnull_decode_on_nonzero_or_nonnull_target_sound`,
       `sunk_nonnull_decode_unsound_when_target_nullable_counterexample`,
       `sunk_decode_across_safepoint_unsound_counterexample`
       (Dominated hit/exit-branch sunk compressed decode soundness, non-null
       target precondition, nullable-target & post-safepoint counterexamples)
   14. `strip_hoisted_card_table_bias_sound` &
       `hoisted_card_table_bias_across_stw_swap_unsound_counterexample`
       (Safepoint-free strip-hoisted `cardTableBias` double-card-table epoch
       invariance vs STW card-table swap counterexample)
   15. `bitvec32_sub_toInt_no_underflow`,
       `universal_interval_signed_affine_rce_bitvec_sound`,
       `counted_inclusive_and_strided_ascending_bitvec_sound`,
       `counted_descending_step_minus_one_bitvec_sound`,
       `inclusive_int32_max_overflow_counterexample`,
       `descending_int32_min_underflow_counterexample`
       (Generalized `BitVec 32`/`BitVec 64` inclusive `<=`, positive stride `k`,
       descending `step = -1` (`>`, `>=`, `!=`), and signed-offset `i + c (signed c)`
       pre-strip RCE proofs + `Int32.MaxValue`/`Int32.MinValue` counterexamples)
-/

namespace HelixBarrierSoundness

inductive GCPhase where
  | Idle
  | OldMarking
  | YoungEvac
  | OldGroupEvac
  | CoRunMarkAndYoungEvac
  deriving DecidableEq, Repr

def evacActive (p : GCPhase) : Bool :=
  match p with
  | .YoungEvac | .OldGroupEvac | .CoRunMarkAndYoungEvac => true
  | .Idle | .OldMarking => false

def markingActive (p : GCPhase) : Bool :=
  match p with
  | .OldMarking | .CoRunMarkAndYoungEvac => true
  | .Idle | .YoungEvac | .OldGroupEvac => false

inductive SpaceKind where
  | NullOrOffHeap
  | ImmortalPinned
  | YoungFromCSet (toCopy : Nat)
  | YoungToOrNonCSet
  | OldFromCSet (toCopy : Nat)
  | OldNonCSet
  deriving DecidableEq, Repr

structure ObjMeta where
  space : SpaceKind
  preTamsLive : Bool
  marked : Bool
  isBoxedPtrWithHeapTarget : Bool
  deriving DecidableEq, Repr

def isInActiveCSet (p : GCPhase) (sp : SpaceKind) : Bool :=
  match p, sp with
  | .YoungEvac, .YoungFromCSet _ => true
  | .CoRunMarkAndYoungEvac, .YoungFromCSet _ => true
  | .OldGroupEvac, .OldFromCSet _ => true
  | _, _ => false

def forwardTarget (p : GCPhase) (oid : Nat) (m : ObjMeta) : Nat :=
  match p, m.space with
  | .YoungEvac, .YoungFromCSet copy => copy
  | .CoRunMarkAndYoungEvac, .YoungFromCSet copy => copy
  | .OldGroupEvac, .OldFromCSet copy => copy
  | _, _ => oid

def isYoungTarget (sp : SpaceKind) : Bool :=
  match sp with
  | .YoungFromCSet _ | .YoungToOrNonCSet => true
  | _ => false

def isOldOrNonFreshHolder (sp : SpaceKind) : Bool :=
  match sp with
  | .ImmortalPinned | .OldFromCSet _ | .OldNonCSet => true
  | _ => false

/-- Abstract runtime state connecting mutator SSA registers and heap slots to GC metadata. -/
structure RuntimeState where
  phase : GCPhase
  objMeta : Nat → ObjMeta
  heapSlotVal : Nat → Nat
  slotHolderObj : Nat → Nat
  slotIsStack : Nat → Bool
  cardDirty : Nat → Bool
  satbLogged : Nat → Bool
  rawPtrOwnerRegistered : Nat → Bool
  regVal : Nat → Nat
  freshSatbSet : Nat → Bool
  freshYoungSet : Nat → Bool
  fwdWellFormed :
    ∀ oid copy,
      (((phase = .YoungEvac ∨ phase = .CoRunMarkAndYoungEvac) ∧
        (objMeta oid).space = .YoungFromCSet copy) →
        (objMeta copy).space = .YoungToOrNonCSet ∧
        (objMeta copy).isBoxedPtrWithHeapTarget = (objMeta oid).isBoxedPtrWithHeapTarget) ∧
      ((phase = .OldGroupEvac ∧ (objMeta oid).space = .OldFromCSet copy) →
        (objMeta copy).space = .OldNonCSet ∧
        (objMeta copy).isBoxedPtrWithHeapTarget = (objMeta oid).isBoxedPtrWithHeapTarget)

def ToSpaceValid (s : RuntimeState) (oid : Nat) : Prop :=
  isInActiveCSet s.phase (s.objMeta oid).space = false

/-- Invariant 1 (To-Space Invariant): No mutator SSA register holds an unforwarded active-CSet reference. -/
def MutatorToSpaceInv (s : RuntimeState) : Prop :=
  ∀ r, ToSpaceValid s (s.regVal r)

/-- Yuasa-SATB overwrite obligation: every pre-TAMS (`t_0` snapshot) holder slot overwritten during active
    marking captures any pre-TAMS live target in `marked ∨ satbLogged`. -/
def SatbOverwriteSound (s' : RuntimeState) (slot : Nat) (oldVal : Nat) : Prop :=
  s'.slotIsStack slot = false →
  markingActive s'.phase = true →
  (s'.objMeta (s'.slotHolderObj slot)).preTamsLive = true →
  (s'.objMeta oldVal).preTamsLive = true →
  (s'.objMeta oldVal).marked = true ∨ s'.satbLogged oldVal = true

/-- Invariant 2 (Generational Card Completeness): Every non-stack Old/Immortal slot holding a Young
    reference has its card marked dirty before the next safepoint. -/
def CrossGenCardInv (s : RuntimeState) : Prop :=
  ∀ slot,
    s.slotIsStack slot = false →
    isOldOrNonFreshHolder (s.objMeta (s.slotHolderObj slot)).space = true →
    isYoungTarget (s.objMeta (s.heapSlotVal slot)).space = true →
    s.cardDirty slot = true

/-- Invariant 3 (`BoxedPtr` Escape Registration Completeness): Every non-stack heap slot holding a
    `BoxedPtr` with an in-heap target has its owner registered in `rawPtrOwnerRegistered`. -/
def BoxedPtrOwnerInv (s : RuntimeState) : Prop :=
  ∀ slot,
    s.slotIsStack slot = false →
    (s.objMeta (s.heapSlotVal slot)).isBoxedPtrWithHeapTarget = true →
    s.rawPtrOwnerRegistered (s.heapSlotVal slot) = true

/-- Invariant 4 (Compiler Freshness Tracking Soundness):
    - `freshSatbSet` contains only post-TAMS (`preTamsLive = false`) allocations.
    - `freshYoungSet` contains only non-Old/pre-dirtied (`isOldOrNonFreshHolder = false`) allocations. -/
def FreshnessSoundInv (s : RuntimeState) : Prop :=
  (∀ oid, s.freshSatbSet oid = true → (s.objMeta oid).preTamsLive = false) ∧
  (∀ oid, s.freshYoungSet oid = true → isOldOrNonFreshHolder (s.objMeta oid).space = false)

def AllBridgeInvariants (s : RuntimeState) : Prop :=
  MutatorToSpaceInv s ∧
  CrossGenCardInv s ∧
  BoxedPtrOwnerInv s ∧
  FreshnessSoundInv s

/-- Semantics of Helix LVB (`genLoadBarrier` / `scalanative_GC_helix_load_barrier{_wide}`). -/
def evalLvb (s : RuntimeState) (oid : Nat) : Nat :=
  if evacActive s.phase then forwardTarget s.phase oid (s.objMeta oid)
  else oid

theorem lvb_preserves_tospace (s : RuntimeState) (oid : Nat) :
    ToSpaceValid s (evalLvb s oid) := by
  unfold ToSpaceValid evalLvb
  cases hp : s.phase
  · simp [evacActive, isInActiveCSet]
  · simp [evacActive, isInActiveCSet]
  · simp [evacActive, forwardTarget]
    cases hsp : (s.objMeta oid).space
    · simp [isInActiveCSet, hsp]
    · simp [isInActiveCSet, hsp]
    · next copy =>
        have hwf := (s.fwdWellFormed oid copy).1 ⟨Or.inl hp, hsp⟩
        simp [isInActiveCSet, hwf.1]
    · simp [isInActiveCSet, hsp]
    · simp [isInActiveCSet, hsp]
    · simp [isInActiveCSet, hsp]
  · simp [evacActive, forwardTarget]
    cases hsp : (s.objMeta oid).space
    · simp [isInActiveCSet, hsp]
    · simp [isInActiveCSet, hsp]
    · simp [isInActiveCSet, hsp]
    · simp [isInActiveCSet, hsp]
    · next copy =>
        have hwf := (s.fwdWellFormed oid copy).2 ⟨hp, hsp⟩
        simp [isInActiveCSet, hwf.1]
    · simp [isInActiveCSet, hsp]
  · simp [evacActive, forwardTarget]
    cases hsp : (s.objMeta oid).space
    · simp [isInActiveCSet, hsp]
    · simp [isInActiveCSet, hsp]
    · next copy =>
        have hwf := (s.fwdWellFormed oid copy).1 ⟨Or.inr hp, hsp⟩
        simp [isInActiveCSet, hwf.1]
    · simp [isInActiveCSet, hsp]
    · simp [isInActiveCSet, hsp]
    · simp [isInActiveCSet, hsp]

def SafepointPostValid (postSp : RuntimeState) : Prop :=
  MutatorToSpaceInv postSp ∧
  CrossGenCardInv postSp ∧
  BoxedPtrOwnerInv postSp

/-- Lowered NIR instruction model checked by `HelixBarrierVerifier.scala` (`V1..V6`). -/
inductive LoweredInst where
  | AllocFresh (dstReg : Nat) (freshOid : Nat)
  | HeapLoad (dstReg : Nat) (slot : Nat) (hasLvb : Bool) (isElidableImmortalOrStack : Bool)
  | RawToRefConv (dstReg : Nat) (rawOid : Nat) (hasWideLvb : Bool) (isElidableConstOrStack : Bool)
  | DirectSafeRefCast (dstReg : Nat) (srcReg : Nat)
  | HeapStore
      (slot : Nat)
      (valReg : Nat)
      (hasSatb : Bool)
      (hasCardMark : Bool)
      (hasAtomicOrder : Bool)
      (hasBoxedPtrReg : Bool)
  | SafepointPoll (postSp : RuntimeState) (clearCompilerFresh : Bool)

/-- Verification predicate enforced by `HelixBarrierVerifier.verify` (`V1..V6`). -/
def VerifierAccepts (s : RuntimeState) (inst : LoweredInst) : Prop :=
  match inst with
  | .AllocFresh _ freshOid =>
      ToSpaceValid s freshOid ∧
      (s.objMeta freshOid).preTamsLive = false ∧
      isOldOrNonFreshHolder (s.objMeta freshOid).space = false
  | .HeapLoad _ slot hasLvb isElidable =>
      hasLvb = true ∨ (isElidable = true ∧ ToSpaceValid s (s.heapSlotVal slot))
  | .RawToRefConv _ rawOid hasWideLvb isElidable =>
      hasWideLvb = true ∨ (isElidable = true ∧ ToSpaceValid s rawOid)
  | .DirectSafeRefCast _ _ =>
      True
  | .HeapStore slot valReg hasSatb hasCardMark hasAtomicOrder hasBoxedPtrReg =>
      s.slotIsStack slot = true ∨
      (hasAtomicOrder = true ∧
       (s.freshSatbSet (s.slotHolderObj slot) = true ∨ hasSatb = true) ∧
       (s.freshYoungSet (s.slotHolderObj slot) = true ∨
        isYoungTarget (s.objMeta (s.regVal valReg)).space = false ∨
        hasCardMark = true) ∧
       ((s.objMeta (s.regVal valReg)).isBoxedPtrWithHeapTarget = false ∨ hasBoxedPtrReg = true))
  | .SafepointPoll postSp clearCompilerFresh =>
      SafepointPostValid postSp ∧ clearCompilerFresh = true

def stepState (s : RuntimeState) (inst : LoweredInst) : RuntimeState :=
  match inst with
  | .AllocFresh dstReg freshOid =>
      { s with
        regVal := fun r => if r = dstReg then freshOid else s.regVal r
        freshSatbSet := fun oid => if oid = freshOid then true else s.freshSatbSet oid
        freshYoungSet := fun oid => if oid = freshOid then true else s.freshYoungSet oid }
  | .HeapLoad dstReg slot hasLvb _ =>
      let raw := s.heapSlotVal slot
      let resolved := if hasLvb then evalLvb s raw else raw
      { s with regVal := fun r => if r = dstReg then resolved else s.regVal r }
  | .RawToRefConv dstReg rawOid hasWideLvb _ =>
      let resolved := if hasWideLvb then evalLvb s rawOid else rawOid
      { s with regVal := fun r => if r = dstReg then resolved else s.regVal r }
  | .DirectSafeRefCast dstReg srcReg =>
      { s with regVal := fun r => if r = dstReg then s.regVal srcReg else s.regVal r }
  | .HeapStore slot valReg hasSatb hasCardMark _ hasBoxedPtrReg =>
      let oldVal := s.heapSlotVal slot
      let newVal := s.regVal valReg
      { s with
        heapSlotVal := fun sl => if sl = slot then newVal else s.heapSlotVal sl
        satbLogged := fun oid =>
          if hasSatb then
            if markingActive s.phase then
              if oid = oldVal then true else s.satbLogged oid
            else s.satbLogged oid
          else s.satbLogged oid
        cardDirty := fun sl =>
          if hasCardMark then
            if sl = slot then true else s.cardDirty sl
          else s.cardDirty sl
        rawPtrOwnerRegistered := fun oid =>
          if hasBoxedPtrReg then
            if oid = newVal then true else s.rawPtrOwnerRegistered oid
          else s.rawPtrOwnerRegistered oid }
  | .SafepointPoll postSp clearCompilerFresh =>
      { postSp with
        freshSatbSet := if clearCompilerFresh then (fun _ => false) else s.freshSatbSet
        freshYoungSet := if clearCompilerFresh then (fun _ => false) else s.freshYoungSet }

def stepObligation (s : RuntimeState) (inst : LoweredInst) : Prop :=
  match inst with
  | .HeapStore slot _ _ _ _ _ =>
      SatbOverwriteSound (stepState s inst) slot (s.heapSlotVal slot)
  | _ => True

theorem verified_step_preserves_invariants
    (s : RuntimeState)
    (inst : LoweredInst)
    (hInv : AllBridgeInvariants s)
    (hVer : VerifierAccepts s inst) :
    AllBridgeInvariants (stepState s inst) ∧ stepObligation s inst := by
  rcases hInv with ⟨hToSpace, hCard, hOwner, hFreshSatb, hFreshYoung⟩
  cases inst with
  | AllocFresh dstReg freshOid =>
      rcases hVer with ⟨hFreshValid, hNotPreTams, hNotOld⟩
      refine ⟨⟨?_, hCard, hOwner, ?_, ?_⟩, trivial⟩
      · intro r
        dsimp [ToSpaceValid, stepState]
        cases Nat.decEq r dstReg with
        | isTrue hEq =>
            rw [if_pos hEq]
            exact hFreshValid
        | isFalse hNe =>
            rw [if_neg hNe]
            exact hToSpace r
      · intro oid hFs
        dsimp [stepState] at hFs ⊢
        cases Nat.decEq oid freshOid with
        | isTrue hEq =>
            rw [hEq]
            exact hNotPreTams
        | isFalse hNe =>
            rw [if_neg hNe] at hFs
            exact hFreshSatb oid hFs
      · intro oid hFy
        dsimp [stepState] at hFy ⊢
        cases Nat.decEq oid freshOid with
        | isTrue hEq =>
            rw [hEq]
            exact hNotOld
        | isFalse hNe =>
            rw [if_neg hNe] at hFy
            exact hFreshYoung oid hFy
  | HeapLoad dstReg slot hasLvb isElidable =>
      refine ⟨⟨?_, hCard, hOwner, hFreshSatb, hFreshYoung⟩, trivial⟩
      intro r
      dsimp [ToSpaceValid, stepState]
      cases Nat.decEq r dstReg with
      | isTrue hEq =>
          rw [if_pos hEq]
          cases hL : hasLvb
          · simp
            rcases hVer with hTrue | ⟨_, hValid⟩
            · rw [hL] at hTrue; cases hTrue
            · exact hValid
          · simp
            exact lvb_preserves_tospace s (s.heapSlotVal slot)
      | isFalse hNe =>
          rw [if_neg hNe]
          exact hToSpace r
  | RawToRefConv dstReg rawOid hasWideLvb isElidable =>
      refine ⟨⟨?_, hCard, hOwner, hFreshSatb, hFreshYoung⟩, trivial⟩
      intro r
      dsimp [ToSpaceValid, stepState]
      cases Nat.decEq r dstReg with
      | isTrue hEq =>
          rw [if_pos hEq]
          cases hL : hasWideLvb
          · simp
            rcases hVer with hTrue | ⟨_, hValid⟩
            · rw [hL] at hTrue; cases hTrue
            · exact hValid
          · simp
            exact lvb_preserves_tospace s rawOid
      | isFalse hNe =>
          rw [if_neg hNe]
          exact hToSpace r
  | DirectSafeRefCast dstReg srcReg =>
      refine ⟨⟨?_, hCard, hOwner, hFreshSatb, hFreshYoung⟩, trivial⟩
      intro r
      dsimp [ToSpaceValid, stepState]
      cases Nat.decEq r dstReg with
      | isTrue hEq =>
          rw [if_pos hEq]
          exact hToSpace srcReg
      | isFalse hNe =>
          rw [if_neg hNe]
          exact hToSpace r
  | HeapStore slot valReg hasSatb hasCardMark hasAtomicOrder hasBoxedPtrReg =>
      rcases hVer with hIsStack | ⟨_, hSatbRule, hCardRule, hBoxRule⟩
      · refine ⟨⟨hToSpace, ?_, ?_, hFreshSatb, hFreshYoung⟩, ?_⟩
        · intro sl hNotStack hOldHolder hYoungVal
          dsimp [stepState] at hNotStack hOldHolder hYoungVal ⊢
          cases Nat.decEq sl slot with
          | isTrue hEq =>
              rw [hEq, hIsStack] at hNotStack
              cases hNotStack
          | isFalse hNe =>
              rw [if_neg hNe] at hYoungVal
              have hPrev := hCard sl hNotStack hOldHolder hYoungVal
              cases hcm : hasCardMark <;> simp [hNe, hPrev]
        · intro sl hNotStack hBox
          dsimp [stepState] at hNotStack hBox ⊢
          cases Nat.decEq sl slot with
          | isTrue hEq =>
              rw [hEq, hIsStack] at hNotStack
              cases hNotStack
          | isFalse hNe =>
              rw [if_neg hNe] at hBox ⊢
              have hPrev := hOwner sl hNotStack hBox
              cases hbr : hasBoxedPtrReg
              · exact hPrev
              · dsimp
                cases Nat.decEq (s.heapSlotVal sl) (s.regVal valReg) with
                | isTrue hV => rw [if_pos hV]
                | isFalse hV => rw [if_neg hV]; exact hPrev
        · intro hNotStack
          dsimp [stepState] at hNotStack
          rw [hIsStack] at hNotStack
          cases hNotStack
      · refine ⟨⟨hToSpace, ?_, ?_, hFreshSatb, hFreshYoung⟩, ?_⟩
        · intro sl hNotStack hOldHolder hYoungVal
          dsimp [stepState] at hNotStack hOldHolder hYoungVal ⊢
          cases Nat.decEq sl slot with
          | isTrue hEq =>
              rw [if_pos hEq] at hYoungVal
              rcases hCardRule with hFy | hNotY | hCm
              · have hNo := hFreshYoung (s.slotHolderObj slot) hFy
                rw [hEq, hNo] at hOldHolder
                cases hOldHolder
              · rw [hNotY] at hYoungVal
                cases hYoungVal
              · simp [hCm, hEq]
          | isFalse hNe =>
              rw [if_neg hNe] at hYoungVal
              have hPrev := hCard sl hNotStack hOldHolder hYoungVal
              cases hcm : hasCardMark <;> simp [hNe, hPrev]
        · intro sl hNotStack hBox
          dsimp [stepState] at hNotStack hBox ⊢
          cases Nat.decEq sl slot with
          | isTrue hEq =>
              rw [if_pos hEq] at hBox
              rcases hBoxRule with hNotBox | hBr
              · rw [hNotBox] at hBox
                cases hBox
              · simp [hBr, hEq]
          | isFalse hNe =>
              rw [if_neg hNe] at hBox ⊢
              have hPrev := hOwner sl hNotStack hBox
              cases hbr : hasBoxedPtrReg
              · exact hPrev
              · dsimp
                cases Nat.decEq (s.heapSlotVal sl) (s.regVal valReg) with
                | isTrue hV => rw [if_pos hV]
                | isFalse hV => rw [if_neg hV]; exact hPrev
        · intro _ hMark hHolderPre _
          dsimp [stepState] at hMark hHolderPre ⊢
          rcases hSatbRule with hFs | hSb
          · have hNo := hFreshSatb (s.slotHolderObj slot) hFs
            rw [hNo] at hHolderPre
            cases hHolderPre
          · right
            simp [hSb, hMark]
  | SafepointPoll postSp clearCompilerFresh =>
      rcases hVer with ⟨⟨hPostTo, hPostCard, hPostOwner⟩, hClear⟩
      subst hClear
      refine ⟨⟨hPostTo, hPostCard, hPostOwner, ?_, ?_⟩, trivial⟩
      · intro _ hFs
        dsimp [stepState] at hFs
        cases hFs
      · intro _ hFy
        dsimp [stepState] at hFy
        cases hFy

inductive ValidVerifiedTrace : RuntimeState → List LoweredInst → RuntimeState → Prop where
  | nil (s : RuntimeState) : ValidVerifiedTrace s [] s
  | cons (s : RuntimeState) (inst : LoweredInst) (rest : List LoweredInst) (sEnd : RuntimeState) :
      VerifierAccepts s inst →
      ValidVerifiedTrace (stepState s inst) rest sEnd →
      ValidVerifiedTrace s (inst :: rest) sEnd

theorem verified_program_sound
    (s sEnd : RuntimeState)
    (trace : List LoweredInst)
    (hInit : AllBridgeInvariants s)
    (hTrace : ValidVerifiedTrace s trace sEnd) :
    AllBridgeInvariants sEnd := by
  induction hTrace with
  | nil _ => exact hInit
  | cons s0 inst _ _ hAcc _ ih =>
      exact ih (verified_step_preserves_invariants s0 inst hInit hAcc).1

/-- Constructive Counterexample 1 (Missing V2 on Raw-to-Ref `Tag.Class.load` / `Inttoptr`):
    During `YoungEvac`, object `1` is in `YoungFromCSet` forwarded to To-Space copy `2`.
    Executing `RawToRefConv` with `hasWideLvb = false` leaves unforwarded From-Space object `1`
    in register `0`, violating `MutatorToSpaceInv`. -/
def sampleEvacMeta (oid : Nat) : ObjMeta :=
  if oid = 1 then
    { space := .YoungFromCSet 2, preTamsLive := false, marked := false, isBoxedPtrWithHeapTarget := false }
  else if oid = 2 then
    { space := .YoungToOrNonCSet, preTamsLive := false, marked := false, isBoxedPtrWithHeapTarget := false }
  else
    { space := .NullOrOffHeap, preTamsLive := false, marked := false, isBoxedPtrWithHeapTarget := false }

def sampleEvacState : RuntimeState where
  phase := .YoungEvac
  objMeta := sampleEvacMeta
  heapSlotVal := fun _ => 0
  slotHolderObj := fun _ => 0
  slotIsStack := fun _ => false
  cardDirty := fun _ => false
  satbLogged := fun _ => false
  rawPtrOwnerRegistered := fun _ => false
  regVal := fun _ => 0
  freshSatbSet := fun _ => false
  freshYoungSet := fun _ => false
  fwdWellFormed := by
    intro oid copy
    constructor
    · intro ⟨_, hsp⟩
      dsimp [sampleEvacMeta] at hsp ⊢
      cases Nat.decEq oid 1 with
      | isTrue h1 =>
          rw [if_pos h1] at hsp
          injection hsp with hCopy
          subst hCopy
          simp [h1]
      | isFalse h1 =>
          rw [if_neg h1] at hsp
          cases Nat.decEq oid 2 with
          | isTrue h2 => rw [if_pos h2] at hsp; cases hsp
          | isFalse h2 => rw [if_neg h2] at hsp; cases hsp
    · intro ⟨hp, _⟩
      cases hp

theorem missing_raw_to_ref_lvb_violates_tospace_counterexample :
    AllBridgeInvariants sampleEvacState ∧
    ¬ MutatorToSpaceInv (stepState sampleEvacState (.RawToRefConv 0 1 false false)) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro _; rfl
    · intro _ _ hOld _; cases hOld
    · intro _ _ hBox; cases hBox
    · intro _ h; cases h
    · intro _ h; cases h
  · intro hMut
    have h0 := hMut 0
    dsimp [ToSpaceValid, stepState, sampleEvacState, sampleEvacMeta, isInActiveCSet] at h0
    cases h0

/-- Constructive Counterexample 2 (Missing V6 Post-Safepoint Fresh Invalidation):
    Object `10` is freshly allocated (`freshSatbSet 10 = true`, `freshYoungSet 10 = true`), then a safepoint
    promotes `10` to `OldNonCSet`, starts `OldMarking` (`preTamsLive = true` on `10` and old value `20`),
    and places Young object `30` in register `1`. If the compiler fails to clear freshness across the
    safepoint (`clearCompilerFresh = false`, violating V6), a subsequent barrier-elided store into slot `0`
    (holder `10`) violates BOTH `CrossGenCardInv` and `SatbOverwriteSound`. -/
def postSpMeta (oid : Nat) : ObjMeta :=
  if oid = 10 then
    { space := .OldNonCSet, preTamsLive := true, marked := false, isBoxedPtrWithHeapTarget := false }
  else if oid = 20 then
    { space := .OldNonCSet, preTamsLive := true, marked := false, isBoxedPtrWithHeapTarget := false }
  else if oid = 30 then
    { space := .YoungToOrNonCSet, preTamsLive := false, marked := false, isBoxedPtrWithHeapTarget := false }
  else
    { space := .NullOrOffHeap, preTamsLive := false, marked := false, isBoxedPtrWithHeapTarget := false }

def preSpFreshState : RuntimeState :=
  { sampleEvacState with
    phase := .Idle
    freshSatbSet := fun oid => oid == 10
    freshYoungSet := fun oid => oid == 10
    fwdWellFormed := by
      intro _ _
      constructor
      · intro ⟨h, _⟩; rcases h with h | h <;> cases h
      · intro ⟨h, _⟩; cases h }

def postSpPromotedState : RuntimeState where
  phase := .OldMarking
  objMeta := postSpMeta
  heapSlotVal := fun sl => if sl = 0 then 20 else 0
  slotHolderObj := fun sl => if sl = 0 then 10 else 0
  slotIsStack := fun _ => false
  cardDirty := fun _ => false
  satbLogged := fun _ => false
  rawPtrOwnerRegistered := fun _ => false
  regVal := fun r => if r = 1 then 30 else 0
  freshSatbSet := fun _ => false
  freshYoungSet := fun _ => false
  fwdWellFormed := by
    intro _ _
    constructor
    · intro ⟨h, _⟩; rcases h with h | h <;> cases h
    · intro ⟨h, _⟩; cases h

theorem post_safepoint_fresh_elision_loses_card_and_satb_counterexample :
    let sBrokenSp := stepState preSpFreshState (.SafepointPoll postSpPromotedState false)
    let storeInst := LoweredInst.HeapStore 0 1 false false true false
    ¬ CrossGenCardInv (stepState sBrokenSp storeInst) ∧
    ¬ SatbOverwriteSound (stepState sBrokenSp storeInst) 0 20 := by
  dsimp
  constructor
  · intro hCard
    have h0 := hCard 0 rfl rfl rfl
    cases h0
  · intro hSatb
    have hRes := hSatb rfl rfl rfl rfl
    rcases hRes with hMarked | hLogged
    · cases hMarked
    · cases hLogged

-- =============================================================================
-- Section 2: Arbitrary-CFG Monotone Worklist Fixed-Point Soundness (V2/V3/V4/V6)
-- =============================================================================
-- Proves that once `HelixBarrierVerifier.scala`'s worklist dataflow reaches a
-- post-fixpoint `inFlow` over an arbitrary (possibly non-RPO, irreducible, or
-- multi-backedge looping) CFG, `inFlow b` conservatively over-approximates the
-- exact path transfer composition along EVERY finite execution path from `entry`
-- to `b` (`cfg_fixpoint_implies_all_paths_sound`), whereas single-pass non-RPO
-- `Graph.all` traversal misses pending card obligations (`Counterexample 3`).

structure AbsFlow where
  freshSatb : Nat → Bool
  freshYoung : Nat → Bool
  satbGuarded : Nat → Bool
  inEvac : Bool
  pendingCards : Nat → Bool
  rawTainted : Nat → Bool

/-- `absSound exact approx` holds iff `approx` is a conservative (sound) abstract
    state for `exact`:
    - Every Must-fact (`freshSatb`, `freshYoung`, `satbGuarded`, `inEvac`) present
      in `approx` holds in `exact`;
    - Every May-obligation (`pendingCards`, `rawTainted`) present in `exact` is
      retained in `approx`. -/
def absSound (exact approx : AbsFlow) : Prop :=
  (∀ x, approx.freshSatb x = true → exact.freshSatb x = true) ∧
  (∀ x, approx.freshYoung x = true → exact.freshYoung x = true) ∧
  (∀ x, approx.satbGuarded x = true → exact.satbGuarded x = true) ∧
  (approx.inEvac = true → exact.inEvac = true) ∧
  (∀ x, exact.pendingCards x = true → approx.pendingCards x = true) ∧
  (∀ x, exact.rawTainted x = true → approx.rawTainted x = true)

theorem absSound_refl (a : AbsFlow) : absSound a a :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun h => h, fun _ h => h, fun _ h => h⟩

theorem absSound_trans {a b c : AbsFlow} (hab : absSound a b) (hbc : absSound b c) :
    absSound a c := by
  rcases hab with ⟨hs1, hy1, hg1, he1, hp1, hr1⟩
  rcases hbc with ⟨hs2, hy2, hg2, he2, hp2, hr2⟩
  exact ⟨
    fun x h => hs1 x (hs2 x h),
    fun x h => hy1 x (hy2 x h),
    fun x h => hg1 x (hg2 x h),
    fun h => he1 (he2 h),
    fun x h => hp2 x (hp1 x h),
    fun x h => hr2 x (hr1 x h)
  ⟩

def TransferMonotone (transfer : Nat → AbsFlow → AbsFlow) : Prop :=
  ∀ blk x y, absSound x y → absSound (transfer blk x) (transfer blk y)

def IsCfgFixpoint
    (entry : Nat)
    (entryInit : AbsFlow)
    (succ : Nat → Nat → Prop)
    (transfer : Nat → AbsFlow → AbsFlow)
    (inFlow : Nat → AbsFlow) : Prop :=
  absSound entryInit (inFlow entry) ∧
  ∀ p q, succ p q → absSound (transfer p (inFlow p)) (inFlow q)

inductive CfgPath
    (succ : Nat → Nat → Prop)
    (transfer : Nat → AbsFlow → AbsFlow)
    (entry : Nat)
    (init : AbsFlow) :
    Nat → AbsFlow → Prop where
  | start :
      CfgPath succ transfer entry init entry init
  | edge {mid dst : Nat} {flMid : AbsFlow} :
      CfgPath succ transfer entry init mid flMid →
      succ mid dst →
      CfgPath succ transfer entry init dst (transfer mid flMid)

theorem cfg_fixpoint_implies_all_paths_sound
    {entry dst : Nat}
    {entryInit exactIn : AbsFlow}
    {succ : Nat → Nat → Prop}
    {transfer : Nat → AbsFlow → AbsFlow}
    {inFlow : Nat → AbsFlow}
    (hMono : TransferMonotone transfer)
    (hFix : IsCfgFixpoint entry entryInit succ transfer inFlow)
    (hPath : CfgPath succ transfer entry entryInit dst exactIn) :
    absSound exactIn (inFlow dst) ∧
    absSound (transfer dst exactIn) (transfer dst (inFlow dst)) := by
  induction hPath with
  | start =>
      exact ⟨hFix.1, hMono entry entryInit (inFlow entry) hFix.1⟩
  | @edge mid nextBlk flMid _ hEdge ih =>
      have hToNext : absSound (transfer mid flMid) (inFlow nextBlk) :=
        absSound_trans ih.2 (hFix.2 mid nextBlk hEdge)
      exact ⟨hToNext, hMono nextBlk (transfer mid flMid) (inFlow nextBlk) hToNext⟩

/-- Constructive Counterexample 3 (Single-Pass Non-RPO `Graph.all` Misses Pending Card):
    Consider a 4-block diamond `entry(0) -> {elseL(1), thenL(3)}` merging into `doneL(2)` (`ret`):
    LIFO DFS (`Graph.all`) visits `[0, 1, 2, 3]` so `doneL(2)` is checked BEFORE `thenL(3)`
    (which performs an un-card-marked heap reference store on slot `0`). Single-pass `Graph.all`
    falsely sees `pendingCards 0 = false` at `doneL(2)`, whereas EVERY converged fixed-point
    `IsCfgFixpoint` forces `(inFlow 2).pendingCards 0 = true`! -/
def emptyAbsFlow : AbsFlow where
  freshSatb := fun _ => false
  freshYoung := fun _ => false
  satbGuarded := fun _ => false
  inEvac := false
  pendingCards := fun _ => false
  rawTainted := fun _ => false

def diamondSucc (p q : Nat) : Prop :=
  (p = 0 ∧ q = 1) ∨ (p = 0 ∧ q = 3) ∨ (p = 1 ∧ q = 2) ∨ (p = 3 ∧ q = 2)

def diamondTransfer (blk : Nat) (fl : AbsFlow) : AbsFlow :=
  if blk = 3 then
    { fl with pendingCards := fun sl => if sl = 0 then true else fl.pendingCards sl }
  else fl

def nonRpoSinglePassInFlow (blk : Nat) : AbsFlow :=
  -- Visited in LIFO order [0, 1, 2, 3]: when block 2 is visited, only pred 1 has `outFlow`!
  if blk = 2 then diamondTransfer 1 emptyAbsFlow
  else emptyAbsFlow

theorem broken_non_rpo_single_pass_misses_card_counterexample :
    (nonRpoSinglePassInFlow 2).pendingCards 0 = false ∧
    ∀ inFlow : Nat → AbsFlow,
      IsCfgFixpoint 0 emptyAbsFlow diamondSucc diamondTransfer inFlow →
      (inFlow 2).pendingCards 0 = true := by
  constructor
  · rfl
  · intro inFlow hFix
    have hMono : TransferMonotone diamondTransfer := by
      intro blk x y hxy
      cases Nat.decEq blk 3 with
      | isTrue h3 =>
          simp only [diamondTransfer, if_pos h3]
          rcases hxy with ⟨hs, hy, hg, he, hp, hr⟩
          refine ⟨hs, hy, hg, he, ?_, hr⟩
          intro sl hsl
          dsimp at hsl ⊢
          cases Nat.decEq sl 0 with
          | isTrue h0 => rw [if_pos h0]
          | isFalse h0 =>
              rw [if_neg h0] at hsl ⊢
              exact hp sl hsl
      | isFalse h3 =>
          simp only [diamondTransfer, if_neg h3]
          exact hxy
    have hPath :
        CfgPath diamondSucc diamondTransfer 0 emptyAbsFlow 2
          (diamondTransfer 3 (diamondTransfer 0 emptyAbsFlow)) := by
      apply CfgPath.edge
      · apply CfgPath.edge
        · exact CfgPath.start
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hSound := (cfg_fixpoint_implies_all_paths_sound hMono hFix hPath).1
    rcases hSound with ⟨_, _, _, _, hPend, _⟩
    apply hPend 0
    rfl

-- =============================================================================
-- Section 3: Closed Universal Phi-Merge LVB Dominance Soundness (V2)
-- =============================================================================
-- Proves that `doneL(merged)` preserves `ToSpaceValid` iff EVERY incoming CFG
-- edge (`∀ v ∈ inEdgeVals`, closed universal quantification) carries a valid
-- LVB discharge certificate (`PhiEdgeCert`), whereas existential `.exists`
-- (`∃ v ∈ inEdgeVals`) fails whenever an unguarded raw edge merges into `doneL`.

inductive PhiEdgeCert (s : RuntimeState) (edgeVal : Nat) : Prop where
  | fromResolvedLvb (raw : Nat) (hEq : edgeVal = evalLvb s raw)
  | fromConstNonCSet (hValid : ToSpaceValid s edgeVal)
  | fromNotEvacEdge (hNoEvac : evacActive s.phase = false)
  | fromNotInCSetEdge (hNotCSet : isInActiveCSet s.phase (s.objMeta edgeVal).space = false)

theorem lvb_phi_merge_closed_sound
    (s : RuntimeState)
    (inEdgeVals : List Nat)
    (chosenVal : Nat)
    (hClosed : ∀ v, v ∈ inEdgeVals → PhiEdgeCert s v)
    (hIn : chosenVal ∈ inEdgeVals) :
    ToSpaceValid s chosenVal := by
  have hCert := hClosed chosenVal hIn
  cases hCert with
  | fromResolvedLvb raw hEq =>
      rw [hEq]
      exact lvb_preserves_tospace s raw
  | fromConstNonCSet hValid =>
      exact hValid
  | fromNotEvacEdge hNoEvac =>
      unfold ToSpaceValid
      cases hp : s.phase <;> simp [evacActive, hp] at hNoEvac <;> simp [isInActiveCSet]
  | fromNotInCSetEdge hNotCSet =>
      exact hNotCSet

theorem broken_open_phi_merge_violates_tospace_counterexample :
    let edges := [evalLvb sampleEvacState 1, 1]
    (∃ v, v ∈ edges ∧ ToSpaceValid sampleEvacState v) ∧
    (1 ∈ edges ∧ ¬ ToSpaceValid sampleEvacState 1) := by
  dsimp
  refine ⟨⟨evalLvb sampleEvacState 1, List.Mem.head _, lvb_preserves_tospace sampleEvacState 1⟩, ?_⟩
  refine ⟨List.Mem.tail _ (List.Mem.head _), ?_⟩
  intro hValid
  dsimp [ToSpaceValid, sampleEvacState, sampleEvacMeta, isInActiveCSet] at hValid
  cases hValid

-- =============================================================================
-- Section 4: HelixLoopVersioning Read/Write Barrier, Raw Compressed Ref,
--            Cluster-Confined Pin Elision & 64-Bit Affine RCE Soundness
-- =============================================================================

/-- When `evacActive = false`, every heap object ID satisfies `ToSpaceValid`. -/
theorem tospace_valid_when_not_evac
    (s : RuntimeState)
    (oid : Nat)
    (hNoEvac : evacActive s.phase = false) :
    ToSpaceValid s oid := by
  unfold ToSpaceValid
  cases hp : s.phase <;> simp [evacActive, hp] at hNoEvac <;> simp [isInActiveCSet]

/-- Pillar 1a: Under the dual `(evacActive || markingActive) = false` loop gate,
    (1) an LVB-elided `HeapLoad` produces the exact same `RuntimeState` as a full
        LVB-guarded `HeapLoad` and preserves `AllBridgeInvariants`; and
    (2) an SATB-elided, card-marked, atomic-ordered `HeapStore` of a non-`BoxedPtr`
        value produces the exact same `RuntimeState` as a full SATB-guarded store,
        preserving `AllBridgeInvariants` and `SatbOverwriteSound`. -/
theorem combined_evac_mark_gate_elides_lvb_and_satb_sound
    (s : RuntimeState)
    (dstReg srcSlot dstSlot valReg : Nat)
    (hGate : (evacActive s.phase || markingActive s.phase) = false)
    (hNoBox : (s.objMeta (s.regVal valReg)).isBoxedPtrWithHeapTarget = false)
    (hInv : AllBridgeInvariants s) :
    (stepState s (.HeapLoad dstReg srcSlot false true) =
       stepState s (.HeapLoad dstReg srcSlot true false) ∧
     AllBridgeInvariants (stepState s (.HeapLoad dstReg srcSlot false true))) ∧
    (stepState s (.HeapStore dstSlot valReg false true true false) =
       stepState s (.HeapStore dstSlot valReg true true true false) ∧
     AllBridgeInvariants (stepState s (.HeapStore dstSlot valReg false true true false)) ∧
     SatbOverwriteSound (stepState s (.HeapStore dstSlot valReg false true true false))
       dstSlot (s.heapSlotVal dstSlot)) := by
  have hNoEvac : evacActive s.phase = false := by
    cases he : evacActive s.phase
    · rfl
    · simp [he] at hGate
  have hNoMark : markingActive s.phase = false := by
    cases hm : markingActive s.phase
    · rfl
    · simp [hNoEvac, hm] at hGate
  constructor
  · have hEqLoad :
        stepState s (.HeapLoad dstReg srcSlot false true) =
          stepState s (.HeapLoad dstReg srcSlot true false) := by
      simp [stepState, evalLvb, hNoEvac]
    refine ⟨hEqLoad, ?_⟩
    rw [hEqLoad]
    exact (verified_step_preserves_invariants s (.HeapLoad dstReg srcSlot true false) hInv
      (Or.inl rfl)).1
  · have hEqStore :
        stepState s (.HeapStore dstSlot valReg false true true false) =
          stepState s (.HeapStore dstSlot valReg true true true false) := by
      simp [stepState, hNoMark]
    refine ⟨hEqStore, ?_, ?_⟩
    · rw [hEqStore]
      have hVer : VerifierAccepts s (.HeapStore dstSlot valReg true true true false) := by
        right
        exact ⟨rfl, Or.inr rfl, Or.inr (Or.inr rfl), Or.inl hNoBox⟩
      exact (verified_step_preserves_invariants s
        (.HeapStore dstSlot valReg true true true false) hInv hVer).1
    · intro _ hMarkActive _ _
      dsimp [stepState] at hMarkActive
      rw [hNoMark] at hMarkActive
      cases hMarkActive

/-- Pillar 1b: Any finite sequence of `SafepointFreeCallee` invocations inside a
    versioned loop body (each executing zero safepoints so `phase` cannot flip,
    and each preserving `AllBridgeInvariants` via its own verified lowering)
    preserves both the loop gate `(evacActive || markingActive) = false` and
    `AllBridgeInvariants`. -/
def IsSafepointFreeCalleeStep (f : RuntimeState → RuntimeState) : Prop :=
  ∀ s, (f s).phase = s.phase ∧ (AllBridgeInvariants s → AllBridgeInvariants (f s))

def runCalleeSeq : List (RuntimeState → RuntimeState) → RuntimeState → RuntimeState
  | [], s => s
  | f :: fs, s => runCalleeSeq fs (f s)

theorem safepoint_free_call_preserves_gate_and_invariants
    (callees : List (RuntimeState → RuntimeState))
    (s : RuntimeState)
    (hAllSf : ∀ f, f ∈ callees → IsSafepointFreeCalleeStep f)
    (hGate : (evacActive s.phase || markingActive s.phase) = false)
    (hInv : AllBridgeInvariants s) :
    (evacActive (runCalleeSeq callees s).phase ||
       markingActive (runCalleeSeq callees s).phase) = false ∧
    AllBridgeInvariants (runCalleeSeq callees s) := by
  induction callees generalizing s with
  | nil =>
      exact ⟨hGate, hInv⟩
  | cons f fs ih =>
      have hf : IsSafepointFreeCalleeStep f := hAllSf f (List.Mem.head _)
      have ⟨hPhaseEq, hStepInv⟩ := hf s
      have hGate' : (evacActive (f s).phase || markingActive (f s).phase) = false := by
        rw [hPhaseEq]
        exact hGate
      exact ih (f s) (fun g hg => hAllSf g (List.Mem.tail _ hg)) hGate' (hStepInv hInv)

/-- Constructive Counterexample 4a (`evacActive == 0` Alone Is Unsound for Reference Write Loops):
    In `GCPhase.OldMarking`, `evacActive = false` holds (`postSpPromotedState`), so an `EvacZero`-only
    gate would enter the fast loop! Eliding SATB on overwriting slot `0` (pre-TAMS live holder `10`
    holding unmarked pre-TAMS live target `20`) violates `SatbOverwriteSound`. -/
theorem evac_only_gate_unsound_for_satb_elision_counterexample :
    evacActive postSpPromotedState.phase = false ∧
    ¬ SatbOverwriteSound
        (stepState postSpPromotedState (.HeapStore 0 1 false true true false)) 0 20 := by
  constructor
  · rfl
  · intro hSatb
    have hRes := hSatb rfl rfl rfl rfl
    rcases hRes with hMarked | hLogged
    · cases hMarked
    · cases hLogged

/-- Pillar 1c & Counterexample 4b (Pre-Strip RCE vs Mid-Strip Fallback on Mutating Loops):
    Proves that pre-checking ALL RCE array guards before entering `fastHeader` (`k = 0` mutations
    before fallback) is observationally identical to the slow loop, whereas branching back to
    `slowHeader(0)` after `k = 1` mutating iteration duplicates non-idempotent side effects. -/
def mutLoopIter (step : Nat → (Nat → Int) → (Nat → Int)) : Nat → Nat → (Nat → Int) → (Nat → Int)
  | 0, _, mem => mem
  | n + 1, idx, mem => mutLoopIter step n (idx + 1) (step idx mem)

def slowCheckedMutLoopIter
    (arrLen : Nat)
    (step : Nat → (Nat → Int) → (Nat → Int)) :
    Nat → Nat → (Nat → Int) → (Nat → Int) × Bool
  | 0, _, mem => (mem, false)
  | n + 1, idx, mem =>
      if idx < arrLen then slowCheckedMutLoopIter arrLen step n (idx + 1) (step idx mem)
      else (mem, true)

def preStripVersionedRun
    (arrLen : Nat)
    (step : Nat → (Nat → Int) → (Nat → Int))
    (n : Nat)
    (mem : Nat → Int) : (Nat → Int) × Bool :=
  if n ≤ arrLen then (mutLoopIter step n 0 mem, false)
  else slowCheckedMutLoopIter arrLen step n 0 mem

theorem mutLoopIter_eq_slowChecked_when_in_bounds
    (arrLen : Nat)
    (step : Nat → (Nat → Int) → (Nat → Int))
    (rem idx : Nat)
    (mem : Nat → Int)
    (hBound : idx + rem ≤ arrLen) :
    (mutLoopIter step rem idx mem, false) = slowCheckedMutLoopIter arrLen step rem idx mem := by
  induction rem generalizing idx mem with
  | zero => rfl
  | succ r ih =>
      have hLt : idx < arrLen := by omega
      simp only [mutLoopIter, slowCheckedMutLoopIter, if_pos hLt]
      exact ih (idx + 1) (step idx mem) (by omega)

def brokenMidStripFallbackAfterOneIter
    (step : Nat → (Nat → Int) → (Nat → Int))
    (n : Nat)
    (mem : Nat → Int) : Nat → Int :=
  let afterIter0 := step 0 mem
  -- Faulty mid-strip fallback jumps to `slowHeader(stripStart = 0)` instead of pre-checking!
  mutLoopIter step n 0 afterIter0

theorem prestrip_rce_no_duplicate_writes_and_midstrip_counterexample :
    (∀ (arrLen : Nat) (step : Nat → (Nat → Int) → (Nat → Int)) (n : Nat) (mem : Nat → Int),
      preStripVersionedRun arrLen step n mem = slowCheckedMutLoopIter arrLen step n 0 mem) ∧
    (let incStep : Nat → (Nat → Int) → (Nat → Int) :=
       fun i m => fun j => if j = i then m j + 1 else m j
     let initMem : Nat → Int := fun _ => 0
     brokenMidStripFallbackAfterOneIter incStep 2 initMem 0 = 2 ∧
     mutLoopIter incStep 2 0 initMem 0 = 1) := by
  constructor
  · intro arrLen step n mem
    unfold preStripVersionedRun
    cases Nat.decLe n arrLen with
    | isTrue hLe =>
        rw [if_pos hLe]
        exact mutLoopIter_eq_slowChecked_when_in_bounds arrLen step n 0 mem (by omega)
    | isFalse hGt =>
        rw [if_neg hGt]
  · exact ⟨rfl, rfl⟩

/-- Pillar 2: 32-Bit Compressed Reference Codec Bijection Model (`Shift=3` / `Shift=4`). -/
structure CompressedCodec where
  encode : Nat → UInt32
  decode : UInt32 → Nat
  validOid : Nat → Prop
  validEnc : UInt32 → Prop
  null_enc : encode 0 = 0 ∧ decode 0 = 0 ∧ validOid 0 ∧ validEnc 0
  decode_encode : ∀ oid, validOid oid → decode (encode oid) = oid ∧ validEnc (encode oid)
  encode_decode : ∀ enc, validEnc enc → encode (decode enc) = enc ∧ validOid (decode enc)

/-- Pillar 2a: Generalized Raw 32-Bit Compressed Reference Equality Soundness.
    Covers `Fieldload == preEncodedTarget`, `Arrayload == preEncodedTarget`,
    `Fieldload == Fieldload`, `Fieldload == Arrayload`, and `slot == 0` (`null`).
    Whenever `evacActive s.phase = false`, comparing raw 32-bit `UInt32` words
    without 64-bit decode or LVB decides exact LVB-resolved reference identity! -/
theorem raw_compressed_eq_sound_when_not_evac
    (s : RuntimeState)
    (codec : CompressedCodec)
    (enc₁ enc₂ : UInt32)
    (hValid₁ : codec.validEnc enc₁)
    (hValid₂ : codec.validEnc enc₂)
    (hNoEvac : evacActive s.phase = false) :
    (enc₁ == enc₂) =
      decide (evalLvb s (codec.decode enc₁) = evalLvb s (codec.decode enc₂)) := by
  simp only [evalLvb, hNoEvac]
  cases hEq : (enc₁ == enc₂)
  · have hNeEnc : enc₁ ≠ enc₂ := by
      intro hSame
      subst hSame
      have hRefl : (enc₁ == enc₁) = true := beq_self_eq_true enc₁
      rw [hRefl] at hEq
      cases hEq
    have hNeDec : codec.decode enc₁ ≠ codec.decode enc₂ := by
      intro hDecEq
      have h1 := (codec.encode_decode enc₁ hValid₁).1
      have h2 := (codec.encode_decode enc₂ hValid₂).1
      apply hNeEnc
      rw [← h1, ← h2, hDecEq]
    exact (decide_eq_false hNeDec).symm
  · have hSameEnc : enc₁ = enc₂ := LawfulBEq.eq_of_beq hEq
    subst hSameEnc
    exact (decide_eq_true rfl).symm

/-- Pillar 2b: Direct Raw 32-Bit Compressed Slot-to-Slot Copy / Pre-Encoded Store Soundness.
    Under `(evacActive || markingActive) = false`, copying raw 32-bit `enc` from a compressed
    heap slot (`s.heapSlotVal srcSlot = codec.decode enc`) directly into `dstSlot` with a
    post-write card mark yields the exact bit-identical 32-bit encoding as full
    `decode -> LVB -> encode` AND preserves `AllBridgeInvariants` + `SatbOverwriteSound`. -/
def stepRawCompressedSlotCopy
    (s : RuntimeState)
    (codec : CompressedCodec)
    (enc : UInt32)
    (dstSlot : Nat) : RuntimeState :=
  let decodedOid := codec.decode enc
  { s with
    heapSlotVal := fun sl => if sl = dstSlot then decodedOid else s.heapSlotVal sl
    cardDirty := fun sl => if sl = dstSlot then true else s.cardDirty sl }

theorem raw_compressed_slot_transfer_sound_when_idle
    (s : RuntimeState)
    (codec : CompressedCodec)
    (enc : UInt32)
    (dstSlot : Nat)
    (hValidEnc : codec.validEnc enc)
    (hGate : (evacActive s.phase || markingActive s.phase) = false)
    (hNoBox : (s.objMeta (codec.decode enc)).isBoxedPtrWithHeapTarget = false)
    (hInv : AllBridgeInvariants s) :
    codec.encode (evalLvb s (codec.decode enc)) = enc ∧
    AllBridgeInvariants (stepRawCompressedSlotCopy s codec enc dstSlot) ∧
    SatbOverwriteSound (stepRawCompressedSlotCopy s codec enc dstSlot)
      dstSlot (s.heapSlotVal dstSlot) := by
  have hNoEvac : evacActive s.phase = false := by
    cases he : evacActive s.phase
    · rfl
    · simp [he] at hGate
  have hNoMark : markingActive s.phase = false := by
    cases hm : markingActive s.phase
    · rfl
    · simp [hNoEvac, hm] at hGate
  refine ⟨?_, ?_, ?_⟩
  · simp [evalLvb, hNoEvac, (codec.encode_decode enc hValidEnc).1]
  · rcases hInv with ⟨hToSpace, hCard, hOwner, hFreshSatb, hFreshYoung⟩
    refine ⟨hToSpace, ?_, ?_, hFreshSatb, hFreshYoung⟩
    · intro sl hNotStack hOldHolder hYoungVal
      dsimp [stepRawCompressedSlotCopy] at hNotStack hOldHolder hYoungVal ⊢
      cases Nat.decEq sl dstSlot with
      | isTrue hEq => rw [if_pos hEq]
      | isFalse hNe =>
          rw [if_neg hNe] at hYoungVal ⊢
          exact hCard sl hNotStack hOldHolder hYoungVal
    · intro sl hNotStack hBox
      dsimp [stepRawCompressedSlotCopy] at hNotStack hBox ⊢
      cases Nat.decEq sl dstSlot with
      | isTrue hEq =>
          rw [if_pos hEq] at hBox
          rw [hNoBox] at hBox
          cases hBox
      | isFalse hNe =>
          rw [if_neg hNe] at hBox ⊢
          exact hOwner sl hNotStack hBox
  · intro _ hMarkActive _ _
    dsimp [stepRawCompressedSlotCopy] at hMarkActive
    rw [hNoMark] at hMarkActive
    cases hMarkActive

/-- Constructive Counterexample 5 (Raw Compressed Equality & Copy Unsound During Evacuation):
    With identity small-index codec (`encode oid = oid.toUInt32`, `decode enc = enc.toNat`),
    during `YoungEvac` (`sampleEvacState`, where From-Space `1` forwards to To-Space `2`):
      1. Raw 32-bit comparison `(1 == 2) = false` even though `evalLvb 1 = evalLvb 2 = 2`!
      2. Raw 32-bit transfer of `enc = 1` leaves unforwarded From-Space `1` in the target slot! -/
def smallIdentityCodec : CompressedCodec where
  encode := fun oid => UInt32.ofNat oid
  decode := fun enc => enc.toNat
  validOid := fun oid => oid < UInt32.size
  validEnc := fun _ => True
  null_enc := ⟨rfl, rfl, by decide, trivial⟩
  decode_encode := fun oid hLt => ⟨Nat.mod_eq_of_lt hLt, trivial⟩
  encode_decode := fun enc _ => ⟨UInt32.ofNat_toNat, enc.toNat_lt_size⟩

theorem raw_compressed_eq_and_transfer_unsound_during_evac_counterexample :
    let encFrom : UInt32 := 1
    let encTo : UInt32 := 2
    (encFrom == encTo) = false ∧
    evalLvb sampleEvacState (smallIdentityCodec.decode encFrom) =
      evalLvb sampleEvacState (smallIdentityCodec.decode encTo) ∧
    ¬ ToSpaceValid sampleEvacState
        ((stepRawCompressedSlotCopy sampleEvacState smallIdentityCodec encFrom 0).heapSlotVal 0) := by
  refine ⟨rfl, rfl, ?_⟩
  intro hValid
  dsimp [ToSpaceValid, stepRawCompressedSlotCopy, smallIdentityCodec,
    sampleEvacState, sampleEvacMeta, isInActiveCSet] at hValid
  cases hValid

/-- Pillar 3: Intra-Cluster Multi-Block Control-Flow Confined `GCHelixPinRefReg` Elision.
    Models CFG execution steps where safepoints occur ONLY outside `fastCluster`
    (e.g. `stripRefillL -> outerHeaderL` or external exits). While a compressed load's
    liveness is confined to `fastCluster` (including multi-block `If` diamonds and
    intra-cluster block parameters), zero safepoints can intervene between load and
    rematerialized/sunk decode, so unpinned `codec.decode enc` always equals the
    exact live To-Space pointer `evalLvb sCur (codec.decode enc)`. -/
structure ClusterTransition where
  srcBlk : Nat
  dstBlk : Nat
  isSafepoint : Bool
  nextState : RuntimeState → RuntimeState
  nonSpPreservesPhaseAndMeta :
    isSafepoint = false →
    ∀ s, (nextState s).phase = s.phase ∧ (nextState s).objMeta = s.objMeta

inductive ClusterPath (fastCluster : Nat → Bool) :
    Nat → RuntimeState → List ClusterTransition → Nat → RuntimeState → Prop where
  | refl (b : Nat) (s : RuntimeState) :
      fastCluster b = true →
      ClusterPath fastCluster b s [] b s
  | step {b0 b1 b2 : Nat} {s0 : RuntimeState} {tr : ClusterTransition} {trs : List ClusterTransition} {s2 : RuntimeState} :
      fastCluster b0 = true →
      fastCluster b1 = true →
      tr.srcBlk = b0 →
      tr.dstBlk = b1 →
      ClusterPath fastCluster b1 (tr.nextState s0) trs b2 s2 →
      ClusterPath fastCluster b0 s0 (tr :: trs) b2 s2

theorem cluster_confined_pin_elision_sound
    (fastCluster : Nat → Bool)
    (bDef bUse : Nat)
    (sDef sUse : RuntimeState)
    (path : List ClusterTransition)
    (codec : CompressedCodec)
    (enc : UInt32)
    (hClusterNoSp : ∀ tr, tr ∈ path → fastCluster tr.srcBlk = true → tr.isSafepoint = false)
    (hNoEvacAtDef : evacActive sDef.phase = false)
    (hPath : ClusterPath fastCluster bDef sDef path bUse sUse) :
    evacActive sUse.phase = false ∧
    ToSpaceValid sUse (codec.decode enc) ∧
    codec.decode enc = evalLvb sUse (codec.decode enc) := by
  induction hPath with
  | refl b s _ =>
      refine ⟨hNoEvacAtDef, tospace_valid_when_not_evac s (codec.decode enc) hNoEvacAtDef, ?_⟩
      simp [evalLvb, hNoEvacAtDef]
  | @step b0 b1 b2 s0 tr trs s2 hC0 _ hSrc _ _ ih =>
      have hNoSp : tr.isSafepoint = false := by
        apply hClusterNoSp tr (List.Mem.head _)
        rw [hSrc]
        exact hC0
      have ⟨hPhaseEq, _⟩ := tr.nonSpPreservesPhaseAndMeta hNoSp s0
      have hNoEvacNext : evacActive (tr.nextState s0).phase = false := by
        rw [hPhaseEq]
        exact hNoEvacAtDef
      exact ih (fun t ht => hClusterNoSp t (List.Mem.tail _ ht)) hNoEvacNext

/-- Constructive Counterexample 6 (Unpinned Loop-Carried Compressed `enc` Across Strip Safepoint):
    If a loop-carried reference (`oid = 1`, `enc = 1`) escapes `fastCluster` across the
    `stripRefillL -> outerHeaderL` safepoint (`isSafepoint = true`), conservative root scanning
    updates pinned 64-bit registers (`pinnedRoot' = forwardTarget ... = 2`) without updating
    unpinned 32-bit `enc = 1`, leaving `decode enc = 1` pointing to reclaimed From-Space! -/
def postStripSafepointPinnedvsUnpinned (enc : UInt32) (pinnedPtr : Nat) : Nat × Nat :=
  let pinnedUpdated := evalLvb sampleEvacState pinnedPtr
  let unpinnedRemat := smallIdentityCodec.decode enc
  (pinnedUpdated, unpinnedRemat)

theorem unpinned_loop_carried_enc_across_strip_safepoint_stale_counterexample :
    let (pinnedAfterSp, unpinnedAfterSp) := postStripSafepointPinnedvsUnpinned 1 1
    ToSpaceValid sampleEvacState pinnedAfterSp ∧
    pinnedAfterSp = 2 ∧
    unpinnedAfterSp = 1 ∧
    ¬ ToSpaceValid sampleEvacState unpinnedAfterSp := by
  refine ⟨lvb_preserves_tospace sampleEvacState 1, rfl, rfl, ?_⟩
  intro hValid
  dsimp [ToSpaceValid, postStripSafepointPinnedvsUnpinned, smallIdentityCodec,
    sampleEvacState, sampleEvacMeta, isInActiveCSet] at hValid
  cases hValid

/-- Pillar 4: Immediate Null-Guarded Deref / Unbox / TypeTest Single-Branch Compressed Decode.
    Proves on exact `BitVec 32` / `BitVec 64` words that branching once on `enc == 0#32` and
    using 1-op `knownNonNull` decode `heapBase + (enc.zeroExtend 64 <<< shift)` on the non-null
    edge is 100% bit-exact equivalent to 4-op branchless `cmove` decode followed by a 64-bit
    `ptr == 0#64` null check. -/
def branchlessDecode64 (heapBase : BitVec 64) (shift : Nat) (enc : BitVec 32) : BitVec 64 :=
  if enc == 0#32 then 0#64
  else heapBase + (enc.zeroExtend 64 <<< shift)

theorem single_null_branch_decode_equiv
    {α : Type}
    (heapBase : BitVec 64)
    (shift : Nat)
    (enc : BitVec 32)
    (onNull : α)
    (onNonNull : BitVec 64 → α)
    (hNonZeroDecode : ∀ e : BitVec 32, (e == 0#32) = false →
      (heapBase + (e.zeroExtend 64 <<< shift) == 0#64) = false) :
    (if enc == 0#32 then onNull
     else onNonNull (heapBase + (enc.zeroExtend 64 <<< shift))) =
    (let ptr := branchlessDecode64 heapBase shift enc
     if ptr == 0#64 then onNull else onNonNull ptr) := by
  dsimp [branchlessDecode64]
  cases hZero : (enc == 0#32)
  · simp [hNonZeroDecode enc hZero]
  · rfl

/-- Pillar 5: `!=` (`Comp.Ine`) Counted Loop Exit & 64-Bit Overflow-Free Affine Strip RCE (`arr(i + c)`).
    Proves on machine `BitVec 32` / `BitVec 64` signed two's-complement arithmetic (`toInt`) that
    under:
      - `curIdx.slt bound = true` (outer strip entry check `curIdx < bound`),
      - `0 ≤ curIdx.toInt` (`curIdx >= 0`),
      - `0 ≤ c.toInt ∧ c.toInt ≤ maxOff.toInt ∧ maxOff.toInt ≤ 1024`,
      - `stripEnd64.toInt = min (curIdx.toInt + 1024) bound.toInt`,
      - `stripEnd64.toInt + maxOff.toInt ≤ arrLen.toInt` (64-bit widened RCE check),
    every 32-bit iteration index `i` in `[curIdx, stripEnd64)` satisfies:
      1. `i ≠ bound` and `i.slt bound = true` (`Comp.Ine` exit equivalence),
      2. `(i + 1#32).toInt = i.toInt + 1` (zero 32-bit signed increment overflow),
      3. `(i + c).toInt = i.toInt + c.toInt` (zero 32-bit signed affine offset overflow),
      4. `0 ≤ (i + c).toInt ∧ (i + c).toInt < arrLen.toInt` (exact in-bounds array access). -/
theorem bitvec32_add_toInt_no_overflow
    (a b : BitVec 32)
    (hLo : -2147483648 ≤ a.toInt + b.toInt)
    (hHi : a.toInt + b.toInt < 2147483648) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  unfold Int.bmod
  dsimp
  omega

theorem counted_ine_and_affine_strip_rce_bitvec_sound
    (curIdx bound arrLen i c maxOff : BitVec 32)
    (stripEnd64 : BitVec 64)
    (hEntryLt : curIdx.toInt < bound.toInt)
    (hNonNegStart : 0 ≤ curIdx.toInt)
    (hOffBounds : 0 ≤ c.toInt ∧ c.toInt ≤ maxOff.toInt ∧ maxOff.toInt ≤ 1024)
    (hStripEnd : stripEnd64.toInt ≤ curIdx.toInt + 1024 ∧ stripEnd64.toInt ≤ bound.toInt)
    (hRce64 : stripEnd64.toInt + maxOff.toInt ≤ arrLen.toInt)
    (hInStrip : curIdx.toInt ≤ i.toInt ∧ i.toInt < stripEnd64.toInt) :
    i ≠ bound ∧
    i.toInt < bound.toInt ∧
    (i + 1#32).toInt = i.toInt + 1 ∧
    (i + c).toInt = i.toInt + c.toInt ∧
    0 ≤ (i + c).toInt ∧
    (i + c).toInt < arrLen.toInt := by
  have hiBound : bound.toInt < 2147483648 := by
    unfold BitVec.toInt
    have hNat : bound.toNat < 4294967296 := bound.isLt
    cases Nat.decLt (2 * bound.toNat) 4294967296 with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega
  have hiArr : arrLen.toInt < 2147483648 := by
    unfold BitVec.toInt
    have hNat : arrLen.toNat < 4294967296 := arrLen.isLt
    cases Nat.decLt (2 * arrLen.toNat) 4294967296 with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega
  have hOne : (1#32 : BitVec 32).toInt = 1 := rfl
  have hNeBound : i ≠ bound := by
    intro hEq
    subst hEq
    omega
  have hIncNoOv : (i + 1#32).toInt = i.toInt + 1 := by
    have h1 := bitvec32_add_toInt_no_overflow i 1#32 (by omega) (by omega)
    omega
  have hAffNoOv : (i + c).toInt = i.toInt + c.toInt :=
    bitvec32_add_toInt_no_overflow i c (by omega) (by omega)
  refine ⟨hNeBound, by omega, hIncNoOv, hAffNoOv, by omega, by omega⟩

/-- Constructive Counterexample 7 (Naive 32-Bit Affine RCE Guard Overflows `Int32.MaxValue`):
    At `endBound = 2147483647` (`0x7fffffff#32`), `c = 1#32`, `arrLen = 10#32`, `i = 2147483646`:
      1. Naive 32-bit guard `(endBound + 1#32).toInt ≤ arrLen.toInt` evaluates `-2147483648 ≤ 10` (`True`!),
      2. Yet `(i + c).toInt = 2147483647 ≥ arrLen.toInt` (out-of-bounds array access!),
      3. Whereas the 64-bit widened guard `¬ ((endBound.signExtend 64 + c.signExtend 64).toInt ≤ (arrLen.signExtend 64).toInt)`
         rejects the overflowing strip! -/
theorem affine_rce_32bit_guard_overflow_counterexample :
    let endBound : BitVec 32 := 0x7fffffff#32
    let c : BitVec 32 := 1#32
    let arrLen : BitVec 32 := 10#32
    let i : BitVec 32 := 0x7ffffffe#32
    (endBound + c).toInt ≤ arrLen.toInt ∧
    ¬ ((i + c).toInt < arrLen.toInt) ∧
    ¬ (((endBound.signExtend 64) + (c.signExtend 64)).toInt ≤ (arrLen.signExtend 64).toInt) := by
  dsimp
  refine ⟨by decide, by decide, by decide⟩


-- ============================================================================
-- Section 5: Wave 2 — Dominated Hit-Branch Sunk Compressed Decode,
-- Safepoint-Free Strip-Hoisted `cardTableBias`, and Generalized Signed/Strided
-- Counted Strip-Mining & 64-Bit Widened RCE Proofs
-- ============================================================================

/-- Pillar 6a: Dominated Cold/Hit-Branch Sunk Compressed Decode Soundness.
    When `enc` is loaded in `bDef` under `evacActive sDef.phase = false`, compared
    in raw 32-bit against `targetEnc`, and NEVER decoded on the hot miss branch while
    decoded lazily in `bHit` along a safepoint-free cluster/trampoline path:
      1. The 32-bit branch condition `(enc == targetEnc)` decides exact LVB-resolved
         reference identity at `sDef`.
      2. Every execution reaching `bHit` observes `evacActive sHit.phase = false`,
         `ToSpaceValid sHit (codec.decode enc)`, and `codec.decode enc = evalLvb sHit (codec.decode enc)`.
      3. Evaluating `onMiss` on the miss branch vs `onHit (codec.decode enc)` on the hit
         branch is observationally identical to eager LVB-resolved 64-bit evaluation! -/
theorem lazy_sunk_compressed_decode_sound
    {α : Type}
    (fastCluster : Nat → Bool)
    (bDef bHit : Nat)
    (sDef sHit : RuntimeState)
    (pathToHit : List ClusterTransition)
    (codec : CompressedCodec)
    (enc targetEnc : UInt32)
    (onMiss : α)
    (onHit : Nat → α)
    (hValidEnc : codec.validEnc enc)
    (hValidTgt : codec.validEnc targetEnc)
    (hNoEvacAtDef : evacActive sDef.phase = false)
    (hNoSpToHit : ∀ tr, tr ∈ pathToHit → fastCluster tr.srcBlk = true → tr.isSafepoint = false)
    (hHitPath : ClusterPath fastCluster bDef sDef pathToHit bHit sHit) :
    (enc == targetEnc) =
      decide (evalLvb sDef (codec.decode enc) = evalLvb sDef (codec.decode targetEnc)) ∧
    evacActive sHit.phase = false ∧
    ToSpaceValid sHit (codec.decode enc) ∧
    codec.decode enc = evalLvb sHit (codec.decode enc) ∧
    (if enc == targetEnc then onHit (codec.decode enc) else onMiss) =
      (if evalLvb sDef (codec.decode enc) = evalLvb sDef (codec.decode targetEnc)
       then onHit (evalLvb sHit (codec.decode enc))
       else onMiss) := by
  have hEqSound :=
    raw_compressed_eq_sound_when_not_evac sDef codec enc targetEnc hValidEnc hValidTgt hNoEvacAtDef
  have ⟨hNoEvacHit, hToSpaceHit, hLvbHit⟩ :=
    cluster_confined_pin_elision_sound fastCluster bDef bHit sDef sHit pathToHit codec enc
      hNoSpToHit hNoEvacAtDef hHitPath
  refine ⟨hEqSound, hNoEvacHit, hToSpaceHit, hLvbHit, ?_⟩
  cases Nat.decEq (evalLvb sDef (codec.decode enc)) (evalLvb sDef (codec.decode targetEnc)) with
  | isTrue hSame =>
      have hDecTrue : decide (evalLvb sDef (codec.decode enc) = evalLvb sDef (codec.decode targetEnc)) = true :=
        decide_eq_true hSame
      have hCmpTrue : (enc == targetEnc) = true := hEqSound.trans hDecTrue
      rw [hCmpTrue, if_pos rfl, if_pos hSame, ← hLvbHit]
  | isFalse hDiff =>
      have hDecFalse : decide (evalLvb sDef (codec.decode enc) = evalLvb sDef (codec.decode targetEnc)) = false :=
        decide_eq_false hDiff
      have hCmpFalse : (enc == targetEnc) = false := hEqSound.trans hDecFalse
      rw [hCmpFalse, if_neg hDiff]
      rfl

/-- Pillar 6b: Exact Non-Null Precondition for 1-Instruction `knownNonNull` Sunk Decode.
    Proves on `BitVec 32` / `BitVec 64` that:
      1. On the non-zero branch (`(enc == 0#32) = false`), 1-op `heapBase + (enc.zeroExtend 64 <<< shift)`
         equals `branchlessDecode64 heapBase shift enc`.
      2. On an equality hit branch (`(enc == targetEnc) = true`) where `(targetEnc == 0#32) = false`,
         1-op `heapBase + (enc.zeroExtend 64 <<< shift)` ALSO equals `branchlessDecode64 heapBase shift enc`. -/
theorem sunk_nonnull_decode_on_nonzero_or_nonnull_target_sound
    (heapBase : BitVec 64)
    (shift : Nat)
    (enc targetEnc : BitVec 32) :
    ((enc == 0#32) = false →
      heapBase + (enc.zeroExtend 64 <<< shift) = branchlessDecode64 heapBase shift enc) ∧
    ((enc == targetEnc) = true → (targetEnc == 0#32) = false →
      heapBase + (enc.zeroExtend 64 <<< shift) = branchlessDecode64 heapBase shift enc) := by
  constructor
  · intro hNonZero
    simp [branchlessDecode64, hNonZero]
  · intro hEqTgt hTgtNonZero
    have hSame : enc = targetEnc := LawfulBEq.eq_of_beq hEqTgt
    subst hSame
    simp [branchlessDecode64, hTgtNonZero]

/-- Constructive Counterexample 8a (Nullable Target on `enc == targetEnc` Forbids `knownNonNull` Decode):
    If `target == null` (`targetEnc = 0#32`) and `arr(i) == null` (`enc = 0#32`) with non-zero
    `heapBase = 0x100000000#64`, `(enc == targetEnc) = true` enters the hit branch! Using
    `knownNonNull = true` (`heapBase + (enc.zeroExtend 64 <<< 3)`) fabricates bogus non-null
    pointer `heapBase` instead of `0#64` (`null`)! -/
theorem sunk_nonnull_decode_unsound_when_target_nullable_counterexample :
    let heapBase : BitVec 64 := 0x100000000#64
    let enc : BitVec 32 := 0#32
    let targetEnc : BitVec 32 := 0#32
    (enc == targetEnc) = true ∧
    branchlessDecode64 heapBase 3 enc = 0#64 ∧
    heapBase + (enc.zeroExtend 64 <<< 3) ≠ branchlessDecode64 heapBase 3 enc := by
  dsimp [branchlessDecode64]
  refine ⟨by decide, by decide, by decide⟩

/-- Constructive Counterexample 8b (Sunk Decode Across an Intervening Safepoint Is Unsound):
    If `enc = 1` is loaded while `evacActive = false` (`GCPhase.Idle`), then a safepoint
    transitions to `sampleEvacState` (`GCPhase.YoungEvac`, forwarding `1 -> 2`), executing the
    sunk decode after the safepoint yields stale From-Space pointer `1` (`¬ ToSpaceValid`).
    Justifies `HelixBarrierVerifier` clearing `liveSafeCompressedEncLoads` at every safepoint! -/
theorem sunk_decode_across_safepoint_unsound_counterexample :
    let preSpPhase : GCPhase := .Idle
    let enc : UInt32 := 1
    evacActive preSpPhase = false ∧
    ¬ ToSpaceValid sampleEvacState (smallIdentityCodec.decode enc) := by
  refine ⟨rfl, ?_⟩
  intro hValid
  dsimp [ToSpaceValid, smallIdentityCodec, sampleEvacState, sampleEvacMeta, isInActiveCSet] at hValid
  cases hValid

/-- Pillar 7: Safepoint-Free Strip-Hoisted `cardTableBias` Double-Card-Table Epoch Invariance.
    Models Helix GC's STW-swapped double card table (`activeCardTableEpoch : Bool`, swapped
    exclusively inside STW safepoints by `helixPublishActiveCardTableSTW`). Across any
    safepoint-free fast strip path, a `hoistedEpoch` preloaded in `fastSetupL` equals the
    live `activeCardTableEpoch` at every store in the strip, marking the exact active table! -/
structure CardEpochStep where
  isSafepoint : Bool
  swapCardTable : Bool

def applyCardEpochStep (epoch : Bool) (st : CardEpochStep) : Bool :=
  if st.isSafepoint && st.swapCardTable then !epoch else epoch

def runCardEpochSteps : Bool → List CardEpochStep → Bool
  | epoch, [] => epoch
  | epoch, st :: sts => runCardEpochSteps (applyCardEpochStep epoch st) sts

def markCardInEpoch
    (tables : Bool → Nat → Bool)
    (biasEpoch : Bool)
    (slot : Nat) : Bool → Nat → Bool :=
  fun ep sl => if ep == biasEpoch && sl = slot then true else tables ep sl

theorem runCardEpochSteps_safepointFree
    (steps : List CardEpochStep)
    (ep : Bool)
    (hSf : ∀ st, st ∈ steps → st.isSafepoint = false) :
    runCardEpochSteps ep steps = ep := by
  induction steps generalizing ep with
  | nil =>
      rfl
  | cons st sts ih =>
      have hNoSp : st.isSafepoint = false := hSf st (List.Mem.head _)
      dsimp [runCardEpochSteps, applyCardEpochStep]
      rw [hNoSp]
      exact ih ep (fun t ht => hSf t (List.Mem.tail _ ht))

theorem strip_hoisted_card_table_bias_sound
    (initEpoch : Bool)
    (steps : List CardEpochStep)
    (tables : Bool → Nat → Bool)
    (slot : Nat)
    (hSafepointFree : ∀ st, st ∈ steps → st.isSafepoint = false) :
    let hoistedBiasEpoch := initEpoch
    let curActiveEpoch := runCardEpochSteps initEpoch steps
    hoistedBiasEpoch = curActiveEpoch ∧
    (markCardInEpoch tables hoistedBiasEpoch slot) curActiveEpoch slot = true := by
  dsimp
  have hEq : initEpoch = runCardEpochSteps initEpoch steps :=
    (runCardEpochSteps_safepointFree steps initEpoch hSafepointFree).symm
  refine ⟨hEq, ?_⟩
  unfold markCardInEpoch
  rw [← hEq]
  simp

/-- Constructive Counterexample 9 (Hoisting `cardTableBias` Across an STW Swap Loses Dirty Card):
    If `hoistedBiasEpoch = false` is cached before an STW safepoint (`isSafepoint = true`,
    `swapCardTable = true`) that swaps `activeEpoch` from `false` to `true` (freshly cleared
    active table), marking with stale `hoistedBiasEpoch = false` leaves the active card table
    `true` clean (`false`)! Justifies `HelixBarrierVerifier` clearing `liveCardTableLoads` at
    every safepoint (`V4`). -/
theorem hoisted_card_table_bias_across_stw_swap_unsound_counterexample :
    let cleanTables : Bool → Nat → Bool := fun _ _ => false
    let initEpoch : Bool := false
    let hoistedBiasEpoch := initEpoch
    let stwSwap : CardEpochStep := { isSafepoint := true, swapCardTable := true }
    let postSpEpoch := applyCardEpochStep initEpoch stwSwap
    let afterStoreTables := markCardInEpoch cleanTables hoistedBiasEpoch 42
    postSpEpoch = true ∧
    afterStoreTables postSpEpoch 42 = false := by
  exact ⟨rfl, rfl⟩

/-- Pillar 8: Generalized `BitVec 32` / `BitVec 64` Counted Loops (Inclusive `<=`, Positive
    Constant Strides `1 <= k <= 64`, Descending `step = -1` for `>`, `>=`, `!=`) & Universal
    Signed-Offset Interval RCE (`arr(i + c)` with `-1024 <= c <= 1024`). -/
theorem bitvec32_sub_toInt_no_underflow
    (a b : BitVec 32)
    (hLo : -2147483648 ≤ a.toInt - b.toInt)
    (hHi : a.toInt - b.toInt < 2147483648) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  unfold Int.bmod
  dsimp
  omega

/-- Universal 64-Bit Widened Interval RCE Theorem for Arbitrary Signed Offsets `c` (`i + c`,
    including negative `c` such as `arr(i - 1)`):
    Whenever 64-bit widened guards confirm `minIdx64 ≤ maxIdx64`, `0 ≤ minIdx64 + minOff`,
    and `maxIdx64 + maxOff < arrLen`, every 32-bit index `i ∈ [minIdx64, maxIdx64]` and
    signed offset `c ∈ [minOff, maxOff]` undergoes ZERO 32-bit signed overflow/underflow
    and accesses `0 ≤ (i + c).toInt < arrLen.toInt`. -/
theorem universal_interval_signed_affine_rce_bitvec_sound
    (arrLen i c minOff maxOff : BitVec 32)
    (minIdx64 maxIdx64 : BitVec 64)
    (hOffRange : minOff.toInt ≤ c.toInt ∧ c.toInt ≤ maxOff.toInt)
    (hRceLo64 : 0 ≤ minIdx64.toInt + minOff.toInt)
    (hRceHi64 : maxIdx64.toInt + maxOff.toInt < arrLen.toInt)
    (hInInterval : minIdx64.toInt ≤ i.toInt ∧ i.toInt ≤ maxIdx64.toInt) :
    (i + c).toInt = i.toInt + c.toInt ∧
    0 ≤ (i + c).toInt ∧
    (i + c).toInt < arrLen.toInt := by
  have hiArr : arrLen.toInt < 2147483648 := by
    unfold BitVec.toInt
    have hNat : arrLen.toNat < 4294967296 := arrLen.isLt
    cases Nat.decLt (2 * arrLen.toNat) 4294967296 with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega
  have hNoOv : (i + c).toInt = i.toInt + c.toInt :=
    bitvec32_add_toInt_no_overflow i c (by omega) (by omega)
  exact ⟨hNoOv, by omega, by omega⟩

/-- Ascending Inclusive (`i <=s hi`) & Strided (`i += k`, `1 ≤ k ≤ 64`) Strip-Mining Soundness:
    Under `hi.toInt ≤ 2147483647 - k.toInt` (for inclusive `i <=s hi`, so `effBound = hi + 1#32`
    satisfies `effBound.toInt = hi.toInt + 1 ≤ 2147483648 - k.toInt`) or
    `effBound.toInt ≤ 2147483647 - (k.toInt - 1)` (for strict `i <s effBound`), every `i` in
    `[curIdx, stripEnd64)` with `stripEnd64 ≤ effBound` satisfies:
      1. Zero 32-bit signed increment overflow: `(i + k).toInt = i.toInt + k.toInt`,
      2. Exact inclusive/exclusive equivalence: `i.toInt ≤ hi.toInt ↔ i.toInt < (hi + 1#32).toInt`. -/
theorem counted_inclusive_and_strided_ascending_bitvec_sound
    (curIdx hi effBound k i : BitVec 32)
    (stripEnd64 : BitVec 64)
    (hStrideRange : 1 ≤ k.toInt ∧ k.toInt ≤ 64)
    (hHiGuard : hi.toInt ≤ 2147483647 - k.toInt)
    (hEffBoundGuard : effBound.toInt ≤ 2147483647 - (k.toInt - 1))
    (hStripLeBound : stripEnd64.toInt ≤ effBound.toInt)
    (hInStrip : curIdx.toInt ≤ i.toInt ∧ i.toInt < stripEnd64.toInt) :
    (hi + 1#32).toInt = hi.toInt + 1 ∧
    (i.toInt ≤ hi.toInt ↔ i.toInt < (hi + 1#32).toInt) ∧
    (i + k).toInt = i.toInt + k.toInt ∧
    i.toInt < effBound.toInt := by
  have loHi : -2147483648 ≤ hi.toInt := by
    unfold BitVec.toInt
    have hNat : hi.toNat < 4294967296 := hi.isLt
    cases Nat.decLt (2 * hi.toNat) 4294967296 with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega
  have loI : -2147483648 ≤ i.toInt := by
    unfold BitVec.toInt
    have hNat : i.toNat < 4294967296 := i.isLt
    cases Nat.decLt (2 * i.toNat) 4294967296 with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega
  have hOne : (1#32 : BitVec 32).toInt = 1 := rfl
  have hHiPlus1 : (hi + 1#32).toInt = hi.toInt + 1 := by
    have h := bitvec32_add_toInt_no_overflow hi 1#32 (by omega) (by omega)
    omega
  have hStrideAdd : (i + k).toInt = i.toInt + k.toInt :=
    bitvec32_add_toInt_no_overflow i k (by omega) (by omega)
  refine ⟨hHiPlus1, ?_, hStrideAdd, by omega⟩
  rw [hHiPlus1]
  exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- Descending `step = -1` (`i -= 1`) Counted Strip-Mining & Signed-Offset RCE Soundness:
    Covers `i >s lo` (`effFloor = lo`), `i != lo` when `curIdx >s lo` (`effFloor = lo`), and
    `i >=s lo` when `lo ≠ Int32.MinValue` (`effFloor = lo - 1#32`). For any `stripFloor64`
    with `effFloor.toInt ≤ stripFloor64.toInt` and `curIdx.toInt - 1024 ≤ stripFloor64.toInt`,
    every 32-bit index `i` in `(stripFloor64, curIdx]` satisfies:
      1. `i ≠ effFloor` and `effFloor.toInt < i.toInt`,
      2. Zero 32-bit signed decrement underflow: `(i - 1#32).toInt = i.toInt - 1`,
      3. For inclusive `lo > -2147483648`, `(lo - 1#32).toInt = lo.toInt - 1` and
         `(lo.toInt ≤ i.toInt ↔ (lo - 1#32).toInt < i.toInt)`,
      4. With 64-bit interval RCE `(stripFloor64 + 1) + minOff ≥ 0` and `curIdx + maxOff < arrLen`,
         every signed-offset `arr(i + c)` (`minOff ≤ c ≤ maxOff`) is overflow-free and in-bounds! -/
theorem counted_descending_step_minus_one_bitvec_sound
    (curIdx lo effFloor arrLen i c minOff maxOff : BitVec 32)
    (stripFloor64 : BitVec 64)
    (hLoNotMin : -2147483648 < lo.toInt)
    (hFloorGe : effFloor.toInt ≤ stripFloor64.toInt)
    (hInStrip : stripFloor64.toInt < i.toInt ∧ i.toInt ≤ curIdx.toInt)
    (hOffRange : minOff.toInt ≤ c.toInt ∧ c.toInt ≤ maxOff.toInt)
    (hRceLo64 : 0 ≤ (stripFloor64.toInt + 1) + minOff.toInt)
    (hRceHi64 : curIdx.toInt + maxOff.toInt < arrLen.toInt) :
    i ≠ effFloor ∧
    effFloor.toInt < i.toInt ∧
    (i - 1#32).toInt = i.toInt - 1 ∧
    (lo - 1#32).toInt = lo.toInt - 1 ∧
    (lo.toInt ≤ i.toInt ↔ (lo - 1#32).toInt < i.toInt) ∧
    (i + c).toInt = i.toInt + c.toInt ∧
    0 ≤ (i + c).toInt ∧
    (i + c).toInt < arrLen.toInt := by
  have loEff : -2147483648 ≤ effFloor.toInt := by
    unfold BitVec.toInt
    have hNat : effFloor.toNat < 4294967296 := effFloor.isLt
    cases Nat.decLt (2 * effFloor.toNat) 4294967296 with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega
  have hiI : i.toInt < 2147483648 := by
    unfold BitVec.toInt
    have hNat : i.toNat < 4294967296 := i.isLt
    cases Nat.decLt (2 * i.toNat) 4294967296 with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega
  have hiLo : lo.toInt < 2147483648 := by
    unfold BitVec.toInt
    have hNat : lo.toNat < 4294967296 := lo.isLt
    cases Nat.decLt (2 * lo.toNat) 4294967296 with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega
  have hiArr : arrLen.toInt < 2147483648 := by
    unfold BitVec.toInt
    have hNat : arrLen.toNat < 4294967296 := arrLen.isLt
    cases Nat.decLt (2 * arrLen.toNat) 4294967296 with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega
  have hOne : (1#32 : BitVec 32).toInt = 1 := rfl
  have hNeFloor : i ≠ effFloor := by
    intro hEq
    subst hEq
    omega
  have hDecI : (i - 1#32).toInt = i.toInt - 1 := by
    have h := bitvec32_sub_toInt_no_underflow i 1#32 (by omega) (by omega)
    omega
  have hDecLo : (lo - 1#32).toInt = lo.toInt - 1 := by
    have h := bitvec32_sub_toInt_no_underflow lo 1#32 (by omega) (by omega)
    omega
  have hAff : (i + c).toInt = i.toInt + c.toInt :=
    bitvec32_add_toInt_no_overflow i c (by omega) (by omega)
  refine ⟨hNeFloor, by omega, hDecI, hDecLo, ?_, hAff, by omega, by omega⟩
  rw [hDecLo]
  exact ⟨fun _ => by omega, fun _ => by omega⟩

/-- Constructive Counterexample 10a (Unchecked `hi = Int32.MaxValue` Wraps `hi + 1` on `i <= hi`):
    At `hi = 0x7fffffff#32` (`2147483647`), naive `effBound = hi + 1#32` wraps to `-2147483648`,
    turning `0 < effBound` into `false` (skipping a 2147483648-iteration loop!) while
    `(hi + 1#32).toInt ≤ hi.toInt` stays `true` (infinite wrap in original loop). Proves why
    entry check MUST fallback to `slowHeader` when `hi == Int32.MaxValue`! -/
theorem inclusive_int32_max_overflow_counterexample :
    let hi : BitVec 32 := 0x7fffffff#32
    let i0 : BitVec 32 := 0#32
    i0.toInt ≤ hi.toInt ∧
    ¬ (i0.toInt < (hi + 1#32).toInt) ∧
    (hi + 1#32).toInt ≤ hi.toInt := by
  dsimp
  refine ⟨by decide, by decide, by decide⟩

/-- Constructive Counterexample 10b (Unchecked `lo = Int32.MinValue` Wraps `lo - 1` on `i >= lo`):
    At `lo = 0x80000000#32` (`-2147483648`), naive `effFloor = lo - 1#32` wraps to `+2147483647`,
    turning `0 > effFloor` into `false` (skipping the loop!) while `(lo - 1#32).toInt ≥ lo.toInt`
    stays `true`. Proves why entry check MUST fallback to `slowHeader` when `lo == Int32.MinValue`! -/
theorem descending_int32_min_underflow_counterexample :
    let lo : BitVec 32 := 0x80000000#32
    let i0 : BitVec 32 := 0#32
    lo.toInt ≤ i0.toInt ∧
    ¬ ((lo - 1#32).toInt < i0.toInt) ∧
    lo.toInt ≤ (lo - 1#32).toInt := by
  dsimp
  refine ⟨by decide, by decide, by decide⟩

/-- Universal 64-Bit Widened Loop-Invariant Runtime Base RCE Theorem (`invBase + i + c`):
    Whenever 64-bit widened pre-strip guards confirm `0 ≤ minIdx64 + invBase + minOff` and
    `maxIdx64 + invBase + maxOff < arrLen` (in exact `Int` / 64-bit signed arithmetic where
    `|minIdx64 + invBase + minOff| ≤ 4.3e9 ≪ 2^63`), EVERY 32-bit index `i ∈ [minIdx64, maxIdx64]`
    and signed offset `c ∈ [minOff, maxOff]` satisfies:
      1. All three `BitVec 32` parenthesizations `(invBase + i) + c`, `invBase + (i + c)`, and
         `(invBase + c) + i` are bit-identical,
      2. Their signed value equals `invBase.toInt + i.toInt + c.toInt` with ZERO 32-bit wraparound
         error even when an intermediate 32-bit sub-sum wraps,
      3. Their zero-extended unsigned value (`Lower.checkedElemPath` `Conv.Zext`) equals the exact
         same index `invBase.toInt + i.toInt + c.toInt`,
      4. The index lies strictly within `[0, arrLen.toInt)`. -/
theorem universal_interval_invbase_affine_rce_bitvec_sound
    (arrLen invBase i c minOff maxOff : BitVec 32)
    (minIdx64 maxIdx64 : BitVec 64)
    (hOffRange : minOff.toInt ≤ c.toInt ∧ c.toInt ≤ maxOff.toInt)
    (hRceLo64 : 0 ≤ minIdx64.toInt + invBase.toInt + minOff.toInt)
    (hRceHi64 : maxIdx64.toInt + invBase.toInt + maxOff.toInt < arrLen.toInt)
    (hInInterval : minIdx64.toInt ≤ i.toInt ∧ i.toInt ≤ maxIdx64.toInt) :
    (invBase + i) + c = invBase + (i + c) ∧
    (invBase + i) + c = (invBase + c) + i ∧
    ((invBase + i) + c).toInt = invBase.toInt + i.toInt + c.toInt ∧
    (((invBase + i) + c).toNat : Int) = invBase.toInt + i.toInt + c.toInt ∧
    0 ≤ ((invBase + i) + c).toInt ∧
    ((invBase + i) + c).toInt < arrLen.toInt := by
  have hiArr : arrLen.toInt < 2147483648 := by
    unfold BitVec.toInt
    have hNat : arrLen.toNat < 4294967296 := arrLen.isLt
    cases Nat.decLt (2 * arrLen.toNat) 4294967296 with
    | isTrue h => rw [if_pos h]; omega
    | isFalse h => rw [if_neg h]; omega
  have hAssoc : (invBase + i) + c = invBase + (i + c) := BitVec.add_assoc invBase i c
  have hSwap : (invBase + i) + c = (invBase + c) + i := by
    rw [BitVec.add_assoc, BitVec.add_comm i c, ← BitVec.add_assoc]
  have hSumLo : 0 ≤ invBase.toInt + i.toInt + c.toInt := by omega
  have hSumHi : invBase.toInt + i.toInt + c.toInt < 2147483648 := by omega
  have toNat_cases : ∀ x : BitVec 32,
      (x.toNat : Int) = x.toInt ∨ (x.toNat : Int) = x.toInt + 4294967296 := by
    intro x
    unfold BitVec.toInt
    cases Nat.decLt (2 * x.toNat) 4294967296 with
    | isTrue h => left; rw [if_pos h]
    | isFalse h => right; rw [if_neg h]; omega
  have hToNat : (((invBase + i) + c).toNat : Int) = invBase.toInt + i.toInt + c.toInt := by
    have hNatAdd :
        ((invBase + i) + c).toNat = (invBase.toNat + i.toNat + c.toNat) % 4294967296 := by
      rw [BitVec.toNat_add, BitVec.toNat_add]
      have hPow : (2 ^ 32 : Nat) = 4294967296 := by decide
      rw [hPow]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hNatAdd]
    clear hNatAdd
    let s : Nat := (invBase.toInt + i.toInt + c.toInt).toNat
    have hsInt : (s : Int) = invBase.toInt + i.toInt + c.toInt := by omega
    have hsLt : s < 4294967296 := by omega
    have hModEq : (invBase.toNat + i.toNat + c.toNat) % 4294967296 = s := by
      rcases toNat_cases invBase with hB | hB <;>
        rcases toNat_cases i with hI | hI <;>
        rcases toNat_cases c with hC | hC
      · have hEq : invBase.toNat + i.toNat + c.toNat = s := by omega
        rw [hEq, Nat.mod_eq_of_lt hsLt]
      · have hEq : invBase.toNat + i.toNat + c.toNat = s + 1 * 4294967296 := by omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsLt]
      · have hEq : invBase.toNat + i.toNat + c.toNat = s + 1 * 4294967296 := by omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsLt]
      · have hEq : invBase.toNat + i.toNat + c.toNat = s + 2 * 4294967296 := by omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsLt]
      · have hEq : invBase.toNat + i.toNat + c.toNat = s + 1 * 4294967296 := by omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsLt]
      · have hEq : invBase.toNat + i.toNat + c.toNat = s + 2 * 4294967296 := by omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsLt]
      · have hEq : invBase.toNat + i.toNat + c.toNat = s + 2 * 4294967296 := by omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsLt]
      · have hEq : invBase.toNat + i.toNat + c.toNat = s + 3 * 4294967296 := by omega
        rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsLt]
    rw [hModEq]
    exact hsInt
  have hToInt : ((invBase + i) + c).toInt = invBase.toInt + i.toInt + c.toInt := by
    have aux : ∀ (x : BitVec 32) (z : Int), (x.toNat : Int) = z → z < 2147483648 → x.toInt = z := by
      intro x z h1 h2
      unfold BitVec.toInt
      have hLt : 2 * x.toNat < 4294967296 := by omega
      rw [if_pos hLt]
      exact h1
    exact aux ((invBase + i) + c) (invBase.toInt + i.toInt + c.toInt) hToNat hSumHi
  have hGe : 0 ≤ ((invBase + i) + c).toInt := by
    rw [hToInt]
    exact hSumLo
  have hLtArr : ((invBase + i) + c).toInt < arrLen.toInt := by
    rw [hToInt]
    clear hAssoc hSwap hToInt hToNat toNat_cases
    omega
  exact ⟨hAssoc, hSwap, hToInt, hToNat, hGe, hLtArr⟩

/-- Constructive Counterexample 10c (Unwidened 32-Bit `invBase + i < arrLen` Wraps Unsoundly):
    With `invBase = Int32.MaxValue` (`0x7fffffff#32`), `i = 1#32`, and `arrLen = 10#32`, an
    unwidened 32-bit check `(invBase + i).toInt < arrLen.toInt` evaluates to `-2147483648 < 10`
    (`True`), whereas the actual 64-bit sum `2147483648 < 10` is `False` and `(invBase + i).toInt < 0`
    triggers `ArrayIndexOutOfBoundsException`. Proves why `emitRceGuardsAndLaunch` MUST widen
    `invBase` and `idx`/`bound` to 64-bit signed `Long`. -/
theorem invbase_int32_wraparound_guard_counterexample :
    let invBase : BitVec 32 := 0x7fffffff#32
    let i : BitVec 32 := 1#32
    let arrLen : BitVec 32 := 10#32
    (invBase + i).toInt < arrLen.toInt ∧
    (invBase + i).toInt < 0 ∧
    ¬ (invBase.toInt + i.toInt < arrLen.toInt) := by
  dsimp
  refine ⟨by decide, by decide, by decide⟩

/-- Constructive Counterexample 10d (Unsigned `<u` Strip Compare Unsound with Positive `invBase`):
    With `invBase = 10#32`, `curIdx = -5#32`, and `stripBound = 5#32`, the based RCE guard
    `0 ≤ curIdx.toInt + invBase.toInt` holds (`5 ≥ 0`) and signed `curIdx.toInt < stripBound.toInt`
    holds (`-5 < 5`), yet unsigned `curIdx.toNat < stripBound.toNat` evaluates to `4294967291 < 5`
    (`False`), silently skipping the loop! Proves why `canUseUnsignedAscComp` MUST require
    `invBaseOpt.isEmpty`. -/
theorem invbase_negative_idx_unsigned_cmp_unsound_counterexample :
    let invBase : BitVec 32 := 10#32
    let curIdx : BitVec 32 := (-5 : Int)
    let stripBound : BitVec 32 := 5#32
    0 ≤ curIdx.toInt + invBase.toInt ∧
    curIdx.toInt < stripBound.toInt ∧
    ¬ (curIdx.toNat < stripBound.toNat) := by
  dsimp
  refine ⟨by decide, by decide, by decide⟩

end HelixBarrierSoundness
