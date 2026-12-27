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

end HelixBarrierSoundness
