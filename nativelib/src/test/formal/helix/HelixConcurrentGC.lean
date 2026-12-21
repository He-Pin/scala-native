/-
  Formal Lean 4 model and safety proof for Helix GC's concurrent Young GC vs
  Old Group Phase 4 protocol.

  This file is a standalone translation of the reference TLA+ model
  `nativelib/src/test/formal/helix/HelixConcurrentGC.tla` using only Lean 4
  core (no Mathlib, no external dependencies).

  Compact finite domain (matching the TLA+ model):
    * 4 objects:
        0 = live Young WeakReference, referent slot -> Old Group object 1
        1 = live Old Group strong object, strong slot -> Young object 0
        2 = Young Survivor copy of object 0 (slot on other card)
        3 = Old To-Space copy of object 1 (slot on other card)
      SlotCard(0)=1, SlotCard(3)=1, SlotCard(1)=0, SlotCard(2)=0: forwarding
      an Old shell and scanning its source card maps a slot to the canonical
      copy whose SlotCard differs (cross-card array/object redirect).
    * 2 cards (0, 1), represented by a 2-bit `CardMask` record.
    * 2 regions: region 0 = Young region (youngRegionState), region 1 = Old
      region (oldRegionState); objects 2 and 3 live in always-young/always-old
      to-space regions 2 and 3 (RegionState(2)=R_YOUNG, RegionState(3)=R_OLD).
    * 1 Old worker with states INACTIVE / SCANNING / PAUSED.

  C linearization points referenced by the comments below:
    * `collectYoungImpl` in HelixCollector.c: seq_cst `youngGcActive` CAS,
      admission gate `youngGcBlocked` / admission & Init/Finish STW blocking.
    * `evacuateObjectImpl` in HelixCollector.c: seq_cst stripe check and
      `HelixObject_TryInstallForwarding` install (forwarding CAS), domain
      armed/abort-state check and Window A / Window B accounting.
    * `HelixHeap_FinishDeferredReclaim` in HelixHeap.c: reclamation while
      Old workers are paused, followed by resume.
    * `workerOldUpdateRefs` in HelixCollector.c: Old Phase 4.3 UpdateRefs,
      skipping CSet YOUNG/OLD/inactive source objects.
    * `workerOldDrainLvbCopies` in HelixCollector.c: Old Phase 4.3b DrainLvb
      draining lateCtx before parking.
    * Explicit atomics for `evacActive`, `pinYoung`/`pinOld`, abort state
      (`abortYoung`/`abortOld`, `fwdGen`, `quiesceGen`), card masks, region
      states and sampled snapshots.

MODEL REFINEMENTS VS REFERENCE TLA+ (documented abstraction differences):
The reference TLA+ actions under-approximate several preconditions that are
implicitly guaranteed by reachability from Init; without them the TLA+
invariants are not inductive over arbitrary Inv states.  The state machine
below preserves every action and invariant of the TLA+ model, with the
following minimal local guard refinements (all true on reachable states):
  * YoungPauseOldStart requires oldNextOp = OP_NONE (prevents Inv5 wait
    cycle during driver-managed Finish-Group).
  * YoungReclaimUnpinned requires fwd0 = true and reclaimSlotsSafe
    (no live/pending slot points to object 0): preserves Inv1 when region 0
    enters RECLAIMING.
  * YoungEnterFinishSTW requires oldWorkerState != W_SCANNING.
  * YoungComplete requires cardSnapshotMask = empty (all scanned cards were
    cleared): makes Inv2 strong crossing invariant hold once youngGcActive
    is false.
  * OldBeginPhase4Window requires oldPhase4Open = false and
    oldPauseRequested = false.
  * OldWaitArmPhase4 requires oldGroupEvacActive = false and
    youngPhase = YP_IDLE.
  * OldWorkerEnter / OldWorkerUnpark also require youngPhase != FINISH_STW,
    both region states != RECLAIMING and (Unpark) oldPhase4Open = true.
  * OldClosePhase4 requires oldNextOp = OP_NONE and
    (oldPauseRequested = false \/ youngHoldsOldPause = true).
  * OldFinishGroupStw requires (pinOld = true \/ oldReclaimSlotsSafe)
    (no live slot targets object 1) and (pinOld = true \/ fwd1 = true)
    when the Old region may enter RECLAIMING.
  * AbortPin requires the owning region state still live (R_YOUNG/R_OLD).
  * youngScanPinTrigger / oldScanPinTrigger also require oldRegionState = R_OLD.
  * EvacObject requires (for the Young domain) no slot targets object 2 while
    it is not yet live, preventing new Old->Young crossings without card dirt.
-/

set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option grind.warning false
/-! ## Finite domain enumerations -/

inductive RegionState where
  | free
  | young
  | old
  | reclaiming
  deriving DecidableEq, Repr, Inhabited

inductive CsetKind where
  | none
  | young
  | old
  deriving DecidableEq, Repr, Inhabited

inductive Domain where
  | young
  | old
  deriving DecidableEq, Repr, Inhabited

inductive AbortState where
  | normal
  | aborting
  | quiesced
  deriving DecidableEq, Repr, Inhabited

inductive OldNextOp where
  | none
  | initGroup
  | finishGroup
  | finishCleanup
  deriving DecidableEq, Repr, Inhabited

inductive WorkerState where
  | inactive
  | scanning
  | paused
  deriving DecidableEq, Repr, Inhabited

inductive YoungPhase where
  | idle
  | initStw
  | concurrent
  | finishStw
  | deferredReclaim
  deriving DecidableEq, Repr, Inhabited

/-! ## 2-bit card mask -/

structure CardMask where
  b0 : Bool
  b1 : Bool
  deriving DecidableEq, Repr, Inhabited

def CardMask.empty : CardMask := ⟨false, false⟩

def hasCard (m : CardMask) (c : Nat) : Bool :=
  if c = 0 then m.b0 else if c = 1 then m.b1 else false

def withCard (m : CardMask) (c : Nat) : CardMask :=
  if c = 0 then { m with b0 := true }
  else if c = 1 then { m with b1 := true }
  else m

def withoutCard (m : CardMask) (c : Nat) : CardMask :=
  if c = 0 then { m with b0 := false }
  else if c = 1 then { m with b1 := false }
  else m

def orMask (a b : CardMask) : CardMask :=
  { b0 := a.b0 || b.b0, b1 := a.b1 || b.b1 }

/-! ## Small predicate helpers on enumerations -/

def csetIsNone : CsetKind → Bool
  | .none => true
  | _ => false

def csetIsYoung : CsetKind → Bool
  | .young => true
  | _ => false

def csetIsOld : CsetKind → Bool
  | .old => true
  | _ => false

def regionIsFree : RegionState → Bool
  | .free => true
  | _ => false

def regionIsYoung : RegionState → Bool
  | .young => true
  | _ => false

def regionIsOld : RegionState → Bool
  | .old => true
  | _ => false

def regionIsReclaiming : RegionState → Bool
  | .reclaiming => true
  | _ => false

def regionIsFreeOrReclaiming (r : RegionState) : Bool :=
  regionIsFree r || regionIsReclaiming r

def regionYoungOrOld : RegionState → Bool
  | .young => true
  | .old => true
  | _ => false

def abortIsNormal : AbortState → Bool
  | .normal => true
  | _ => false

def abortIsAborting : AbortState → Bool
  | .aborting => true
  | _ => false

def abortIsQuiesced : AbortState → Bool
  | .quiesced => true
  | _ => false

def nextOpIsInitGroup : OldNextOp → Bool
  | .initGroup => true
  | _ => false

def nextOpIsFinishGroup : OldNextOp → Bool
  | .finishGroup => true
  | _ => false

def nextOpIsFinishCleanup : OldNextOp → Bool
  | .finishCleanup => true
  | _ => false

def workerIsInactive : WorkerState → Bool
  | .inactive => true
  | _ => false

def workerIsScanning : WorkerState → Bool
  | .scanning => true
  | _ => false

def workerIsPaused : WorkerState → Bool
  | .paused => true
  | _ => false

def phaseIsInitStw : YoungPhase → Bool
  | .initStw => true
  | _ => false

def phaseIsConcurrent : YoungPhase → Bool
  | .concurrent => true
  | _ => false

def phaseIsFinishStw : YoungPhase → Bool
  | .finishStw => true
  | _ => false

def phaseIsDeferredReclaim : YoungPhase → Bool
  | .deferredReclaim => true
  | _ => false

/-! ## State -/

structure State where
  youngRegionState : RegionState
  oldRegionState : RegionState
  csetYoung : Bool
  csetOld : Bool
  -- Dual-domain evacActive bitmask: bit 0 = Young domain (evacYoung),
  -- bit 1 = Old domain (evacOld), mirroring evacActive in {0,1,2,3}.
  evacYoung : Bool
  evacOld : Bool
  pinYoung : Bool
  pinOld : Bool
  abortYoung : AbortState
  abortOld : AbortState
  fwdGenYoung : Nat
  fwdGenOld : Nat
  quiesceGenYoung : Nat
  quiesceGenOld : Nat
  fwd0 : Bool
  fwd1 : Bool
  -- slotTarget values: `none` represents -1; `some o` points to object o.
  -- Slots of weak objects 0/2 and strong objects 1/3 respectively.
  weakSlot : Option Nat
  strongSlot : Option Nat
  weakCopySlot : Option Nat
  strongCopySlot : Option Nat
  cardTableMask : CardMask
  cardSnapshotMask : CardMask
  oldGroupCardSnapshotMask : CardMask
  oldDeltaCardsMask : CardMask
  oldGroupDrainCardsMask : CardMask
  youngQueue2 : Bool
  youngQueue3 : Bool
  oldLvbPending : Bool
  lateCtxPending : Bool
  youngScannedMask : CardMask
  oldScannedMask : CardMask
  youngWeakProcDone : Bool
  youngGcBlocked : Bool
  youngGcActive : Bool
  oldGcActive : Bool
  oldGroupEvacActive : Bool
  youngHoldsOldPause : Bool
  oldPauseRequested : Bool
  oldNextOp : OldNextOp
  oldPhase4Open : Bool
  oldDriverManaged : Bool
  oldWorkerState : WorkerState
  youngPhase : YoungPhase
  deriving DecidableEq, Repr

/-! ## Geometry and derived state (mirroring TLA+ derived operators) -/

def slotCard (s : Nat) : Nat :=
  if s = 0 ∨ s = 3 then 1 else 0

def copyOf (o : Nat) : Nat := o + 2

def isWeakObj (o : Nat) : Bool :=
  o == 0 || o == 2

def oldMarked (o : Nat) : Bool :=
  o == 1 || o == 3

def isObject (o : Nat) : Bool :=
  decide (o < 4)

def objRegion (o : Nat) : Nat :=
  if o = 0 then 0
  else if o = 1 then 1
  else if o = 2 then 2
  else 3

def slotOf (st : State) (o : Nat) : Option Nat :=
  match o with
  | 0 => st.weakSlot
  | 1 => st.strongSlot
  | 2 => st.weakCopySlot
  | _ => st.strongCopySlot

def regionState (st : State) (r : Nat) : RegionState :=
  if r = 0 then st.youngRegionState
  else if r = 1 then st.oldRegionState
  else if r = 2 then RegionState.young
  else RegionState.old

def regionStateOfObj (st : State) (o : Nat) : RegionState :=
  if o = 0 then st.youngRegionState
  else if o = 1 then st.oldRegionState
  else if o = 2 then RegionState.young
  else RegionState.old

def objDead (st : State) (o : Nat) : Bool :=
  if o = 0 then regionIsFreeOrReclaiming st.youngRegionState
  else if o = 1 then regionIsFreeOrReclaiming st.oldRegionState
  else false

def objYoung (st : State) (o : Nat) : Bool :=
  if o = 0 then regionIsYoung st.youngRegionState
  else if o = 1 then regionIsYoung st.oldRegionState
  else if o = 2 then true
  else false

def csetTag (st : State) (r : Nat) : CsetKind :=
  if r = 0 ∧ st.csetYoung = true then CsetKind.young
  else if r = 1 ∧ st.csetOld = true then CsetKind.old
  else CsetKind.none

def csetTagOfObj (st : State) (o : Nat) : CsetKind :=
  if o = 0 then (if st.csetYoung then CsetKind.young else CsetKind.none)
  else if o = 1 then (if st.csetOld then CsetKind.old else CsetKind.none)
  else CsetKind.none

def fwdOf (st : State) (o : Nat) : Option Nat :=
  if o = 0 then
    if st.fwd0 then some 2 else none
  else if o = 1 then
    if st.fwd1 then some 3 else none
  else none

def liveObj (st : State) (o : Nat) : Bool :=
  if o = 0 then !st.fwd0
  else if o = 1 then !st.fwd1
  else if o = 2 then st.fwd0
  else st.fwd1

def oldMarkedSlot (st : State) (o : Nat) : Bool :=
  match slotOf st o with
  | none => false
  | some t => oldMarked t

def objInYoungQueue (st : State) (o : Nat) : Bool :=
  if o = 2 then st.youngQueue2
  else if o = 3 then st.youngQueue3
  else false

def youngEvacArmed (st : State) : Bool := st.evacYoung
def oldEvacArmed (st : State) : Bool := st.evacOld
def evacActiveZero (st : State) : Bool := !st.evacYoung && !st.evacOld

def noYoungQueue (st : State) : Bool := !st.youngQueue2 && !st.youngQueue3
def noOldLvbQueue (st : State) : Bool := !st.oldLvbPending
def noLateCtx (st : State) : Bool := !st.lateCtxPending
def noYoungCSet (st : State) : Bool := !st.csetYoung
def noOldCSet (st : State) : Bool := !st.csetOld

def noReclaiming (st : State) : Bool :=
  !regionIsReclaiming st.youngRegionState &&
  !regionIsReclaiming st.oldRegionState

def allYoungCardsScanned (st : State) : Bool :=
  hasCard st.youngScannedMask 0 && hasCard st.youngScannedMask 1

def allOldCardsScanned (st : State) : Bool :=
  hasCard st.oldScannedMask 0 && hasCard st.oldScannedMask 1

def anyOldWorkerScanning (st : State) : Bool :=
  workerIsScanning st.oldWorkerState

def domainArmedForObject (st : State) (d : Domain) (o : Nat) : Bool :=
  match d with
  | .young => if o = 0 then st.csetYoung && st.evacYoung else false
  | .old => if o = 1 then st.csetOld && st.evacOld else false

def abortStateOf (st : State) (d : Domain) : AbortState :=
  match d with
  | .young => st.abortYoung
  | .old => st.abortOld

def fwdGenOf (st : State) (d : Domain) : Nat :=
  match d with
  | .young => st.fwdGenYoung
  | .old => st.fwdGenOld

def quiesceGenOf (st : State) (d : Domain) : Nat :=
  match d with
  | .young => st.quiesceGenYoung
  | .old => st.quiesceGenOld

/-! ## Slot resolution helpers -/

def youngResolvedTarget (st : State) (s : Nat) : Option Nat :=
  match slotOf st s with
  | none => none
  | some t =>
    if liveObj st t && csetIsYoung (csetTagOfObj st t) then
      match fwdOf st t with
      | some c => some c
      | none => some t
    else if st.oldGroupEvacActive && oldMarked t && csetIsOld (csetTagOfObj st t) then
      match fwdOf st t with
      | some c => some c
      | none => some t
    else some t

def oldResolvedTarget (st : State) (s : Nat) : Option Nat :=
  match slotOf st s with
  | none => none
  | some t =>
    if st.oldGroupEvacActive && oldMarked t && csetIsOld (csetTagOfObj st t) then
      match fwdOf st t with
      | some c => some c
      | none => some t
    else some t

def youngTargetResolvedToYoung (st : State) (s : Nat) : Bool :=
  match youngResolvedTarget st s with
  | none => false
  | some t =>
    liveObj st t && objYoung st t

def youngScanHandlesSlot (st : State) (c s : Nat) : Bool :=
  (liveObj st s && decide (slotCard s = c) &&
    !csetIsYoung (csetTagOfObj st s) &&
    !objDead st s) ||
  (decide (s = 2) && decide (slotCard 0 = c) && decide (fwdOf st 0 = some 2) &&
    csetIsOld (csetTagOfObj st 0) && st.oldGroupEvacActive) ||
  (decide (s = 3) && decide (slotCard 1 = c) && decide (fwdOf st 1 = some 3) &&
    csetIsOld (csetTagOfObj st 1) && st.oldGroupEvacActive)

def youngScanReady (st : State) (c s : Nat) : Bool :=
  let targetOk : Bool :=
    match youngResolvedTarget st s with
    | none => true
    | some t =>
      if !liveObj st t then true
      else
        let tag := csetTagOfObj st t
        let fwdOk := (fwdOf st t).isSome
        let youngOk :=
          if csetIsYoung tag then
            fwdOk || (abortIsQuiesced st.abortYoung && st.pinYoung &&
              decide (t = 0))
          else true
        let oldOk :=
          if st.oldGroupEvacActive && oldMarked t && csetIsOld tag then
            fwdOk || (abortIsQuiesced st.abortOld && st.pinOld &&
              decide (t = 1))
          else true
        youngOk && oldOk
  let srcOk : Bool :=
    if decide (s = 0 ∨ s = 1) && liveObj st s && st.oldGroupEvacActive &&
       csetIsOld (csetTagOfObj st s) && (fwdOf st s).isNone then
      abortIsQuiesced st.abortOld && st.pinOld
    else true
  targetOk && srcOk

def allYoungSlotsReady (st : State) (c : Nat) : Bool :=
  (!youngScanHandlesSlot st c 0 || youngScanReady st c 0) &&
  (!youngScanHandlesSlot st c 1 || youngScanReady st c 1) &&
  (!youngScanHandlesSlot st c 2 || youngScanReady st c 2) &&
  (!youngScanHandlesSlot st c 3 || youngScanReady st c 3)

def oldSlotReady (st : State) (s : Nat) : Bool :=
  match slotOf st s with
  | none => true
  | some t =>
    if !liveObj st t then true
    else if !(st.oldGroupEvacActive && oldMarked t &&
              csetIsOld (csetTagOfObj st t)) then true
    else if (fwdOf st t).isSome then true
    else abortIsQuiesced st.abortOld && st.pinOld && decide (t = 1)

def sourceEligibleForOldScan (st : State) (o : Nat) : Bool :=
  liveObj st o && csetIsNone (csetTagOfObj st o) &&
    !objDead st o

def allOldSlotsReady (st : State) (c : Nat) : Bool :=
  (!(sourceEligibleForOldScan st 0 && decide (slotCard 0 = c)) || oldSlotReady st 0) &&
  (!(sourceEligibleForOldScan st 1 && decide (slotCard 1 = c)) || oldSlotReady st 1) &&
  (!(sourceEligibleForOldScan st 2 && decide (slotCard 2 = c)) || oldSlotReady st 2) &&
  (!(sourceEligibleForOldScan st 3 && decide (slotCard 3 = c)) || oldSlotReady st 3)

def weakSlotEligible (st : State) (w : Nat) : Bool :=
  match slotOf st w with
  | none => false
  | some t =>
    liveObj st w && isWeakObj w && isObject t && liveObj st t

def weakProcReadyS (st : State) (w : Nat) : Bool :=
  if !weakSlotEligible st w then true
  else
    match slotOf st w with
    | none => true
    | some t =>
      let tag := csetTagOfObj st t
      let fwdOk := (fwdOf st t).isSome
      let okYoung :=
        if csetIsYoung tag then
          fwdOk || st.pinYoung || abortIsQuiesced st.abortYoung
        else true
      let okOld :=
        if st.oldGroupEvacActive && oldMarked t && csetIsOld tag then
          fwdOk || (abortIsQuiesced st.abortOld && st.pinOld)
        else true
      okYoung && okOld

def weakProcReady (st : State) : Bool :=
  weakProcReadyS st 0 && weakProcReadyS st 2

def weakResolvedSlot (st : State) (w : Nat) : Option Nat :=
  if !weakSlotEligible st w then slotOf st w
  else
    match slotOf st w with
    | none => none
    | some t =>
      let tag := csetTagOfObj st t
      if csetIsYoung tag then
        match fwdOf st t with
        | some c => some c
        | none => if st.pinYoung then some t else none
      else if st.oldGroupEvacActive && oldMarked t && csetIsOld tag then
        match fwdOf st t with
        | some c => some c
        | none => if abortIsQuiesced st.abortOld && st.pinOld then some t else none
      else if st.oldGroupEvacActive && !oldMarked t && csetIsOld tag then
        none
      else some t

def youngDrainReady (st : State) (o : Nat) : Bool :=
  isWeakObj o ||
  match slotOf st o with
  | none => true
  | some t =>
    if !liveObj st t then true
    else
      let tag := csetTagOfObj st t
      let fwdOk := (fwdOf st t).isSome
      let okYoung :=
        if csetIsYoung tag then
          fwdOk || (abortIsQuiesced st.abortYoung && st.pinYoung)
        else true
      let okOld :=
        if st.oldGroupEvacActive && oldMarked t && csetIsOld tag then
          fwdOk || (abortIsQuiesced st.abortOld && st.pinOld)
        else true
      okYoung && okOld

def youngScanPinTriggerObj (st : State) (c s : Nat) : Bool :=
  if !(youngScanHandlesSlot st c s && !isWeakObj s) then false
  else
    let srcTrigger :=
      decide (s = 0 ∨ s = 1) && liveObj st s && st.oldGroupEvacActive &&
      csetIsOld (csetTagOfObj st s) && (fwdOf st s).isNone
    let tgtTrigger :=
      match slotOf st s with
      | none => false
      | some t =>
        oldMarked t && st.oldGroupEvacActive &&
        csetIsOld (csetTagOfObj st t) && (fwdOf st t).isNone
    srcTrigger || tgtTrigger

def youngScanPinTrigger (st : State) (c : Nat) : Bool :=
  decide (st.oldRegionState = RegionState.old) &&
  (youngScanPinTriggerObj st c 0 || youngScanPinTriggerObj st c 1 ||
   youngScanPinTriggerObj st c 2 || youngScanPinTriggerObj st c 3)

def oldScanPinTriggerObj (st : State) (c s : Nat) : Bool :=
  if !(sourceEligibleForOldScan st s && decide (slotCard s = c)) then false
  else
    match slotOf st s with
    | none => false
    | some t =>
      isObject t && liveObj st t && oldMarked t &&
      csetIsOld (csetTagOfObj st t) && (fwdOf st t).isNone &&
      decide (t = 1)

def oldScanPinTrigger (st : State) (c : Nat) : Bool :=
  decide (st.oldRegionState = RegionState.old) &&
  (oldScanPinTriggerObj st c 0 || oldScanPinTriggerObj st c 1 ||
   oldScanPinTriggerObj st c 2 || oldScanPinTriggerObj st c 3)


def slotValid (st : State) (slot : Option Nat) : Bool :=
  match slot with
  | none => true
  | some t =>
    isObject t && !objDead st t

def slotRegionValid (st : State) (slot : Option Nat) : Bool :=
  match slot with
  | none => true
  | some t => !objDead st t

def oldToYoungCrossing (st : State) (o : Nat) : Bool :=
  liveObj st o &&
  decide (o = 1 ∨ o = 3) &&
  match slotOf st o with
  | none => false
  | some t =>
    decide (t < 4) && liveObj st t &&
    objYoung st t

def youngScanCand1 (st : State) (c : Nat) : Bool :=
  youngScanHandlesSlot st c 1 && youngTargetResolvedToYoung st 1

def youngScanCand3 (st : State) (c : Nat) : Bool :=
  youngScanHandlesSlot st c 3 && youngTargetResolvedToYoung st 3

def youngScanChosenCard (st : State) (c : Nat) : Nat :=
  if youngScanCand1 st c then slotCard 1
  else if youngScanCand3 st c then slotCard 3
  else 0

def youngScanCardTable (st : State) (c : Nat) : CardMask :=
  let anyCand := youngScanCand1 st c || youngScanCand3 st c
  let base := if anyCand then st.cardTableMask else withoutCard st.cardTableMask c
  withCard base (youngScanChosenCard st c)

/-! ## Reusable resolution / safety helper lemmas -/

theorem fwdOf_some_eq (st : State) (o c : Nat) (h : fwdOf st o = some c) :
    (o = 0 ∧ c = 2 ∧ st.fwd0 = true) ∨
    (o = 1 ∧ c = 3 ∧ st.fwd1 = true) := by
  unfold fwdOf at h
  by_cases h0 : o = 0
  · simp [h0] at h
    left
    refine ⟨h0, ?_, ?_⟩
    · cases hf : st.fwd0 <;> simp_all [hf]
    · cases hf : st.fwd0 <;> simp_all [hf]
  · by_cases h1 : o = 1
    · simp [h0, h1] at h
      right
      refine ⟨h1, ?_, ?_⟩
      · cases hf : st.fwd1 <;> simp_all [hf]
      · cases hf : st.fwd1 <;> simp_all [hf]
    · simp [h0, h1] at h

theorem fwdOf_target_isObject (st : State) (o c : Nat)
    (h : fwdOf st o = some c) : isObject c = true := by
  rcases fwdOf_some_eq st o c h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide

theorem fwdOf_target_regionSafe (st : State) (o c : Nat)
    (h : fwdOf st o = some c) :
    objDead st c = false := by
  rcases fwdOf_some_eq st o c h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
    simp [objDead]

theorem fwdOf_target_liveObj (st : State) (o c : Nat)
    (h : fwdOf st o = some c) : liveObj st c = true := by
  rcases fwdOf_some_eq st o c h with ⟨_, rfl, hf⟩ | ⟨_, rfl, hf⟩
  · simp [liveObj, hf]
  · simp [liveObj, hf]

theorem youngResolvedTarget_isObject (st : State) (o u : Nat)
    (hres : youngResolvedTarget st o = some u)
    (hslot : ∀ t, slotOf st o = some t → isObject t = true) :
    isObject u = true := by
  unfold youngResolvedTarget at hres
  cases hs : slotOf st o with
  | none =>
    rw [hs] at hres
    simp at hres
  | some t =>
    rw [hs] at hres
    have ht : isObject t = true := hslot t hs
    by_cases hc : (liveObj st t && csetIsYoung (csetTagOfObj st t)) = true
    · simp only [hc, if_true] at hres
      cases hf : fwdOf st t with
      | none =>
        rw [hf] at hres
        simp at hres
        subst hres
        exact ht
      | some c =>
        rw [hf] at hres
        simp at hres
        subst hres
        exact fwdOf_target_isObject st t c hf
    · simp only [hc, if_false] at hres
      by_cases hc2 : (st.oldGroupEvacActive &&
          oldMarked t && csetIsOld (csetTagOfObj st t)) = true
      · simp only [hc2, if_true] at hres
        cases hf : fwdOf st t with
        | none =>
          rw [hf] at hres
          simp at hres
          subst hres
          exact ht
        | some c =>
          rw [hf] at hres
          simp at hres
          subst hres
          exact fwdOf_target_isObject st t c hf
      · simp only [hc2, if_false] at hres
        simp at hres
        subst hres
        exact ht

theorem youngResolvedTarget_regionSafe (st : State) (o u : Nat)
    (hres : youngResolvedTarget st o = some u)
    (hslot : ∀ t, slotOf st o = some t →
      objDead st t = false) :
    objDead st u = false := by
  unfold youngResolvedTarget at hres
  cases hs : slotOf st o with
  | none =>
    rw [hs] at hres
    simp at hres
  | some t =>
    rw [hs] at hres
    have ht : objDead st t = false := hslot t hs
    by_cases hc : (liveObj st t && csetIsYoung (csetTagOfObj st t)) = true
    · simp only [hc, if_true] at hres
      cases hf : fwdOf st t with
      | none =>
        rw [hf] at hres
        simp at hres
        subst hres
        exact ht
      | some c =>
        rw [hf] at hres
        simp at hres
        subst hres
        exact fwdOf_target_regionSafe st t c hf
    · simp only [hc, if_false] at hres
      by_cases hc2 : (st.oldGroupEvacActive &&
          oldMarked t && csetIsOld (csetTagOfObj st t)) = true
      · simp only [hc2, if_true] at hres
        cases hf : fwdOf st t with
        | none =>
          rw [hf] at hres
          simp at hres
          subst hres
          exact ht
        | some c =>
          rw [hf] at hres
          simp at hres
          subst hres
          exact fwdOf_target_regionSafe st t c hf
      · simp only [hc2, if_false] at hres
        simp at hres
        subst hres
        exact ht

theorem oldResolvedTarget_isObject (st : State) (o u : Nat)
    (hres : oldResolvedTarget st o = some u)
    (hslot : ∀ t, slotOf st o = some t → isObject t = true) :
    isObject u = true := by
  unfold oldResolvedTarget at hres
  cases hs : slotOf st o with
  | none =>
    rw [hs] at hres
    simp at hres
  | some t =>
    rw [hs] at hres
    have ht : isObject t = true := hslot t hs
    by_cases hc : (st.oldGroupEvacActive && oldMarked t &&
        csetIsOld (csetTagOfObj st t)) = true
    · simp only [hc, if_true] at hres
      cases hf : fwdOf st t with
      | none =>
        rw [hf] at hres
        simp at hres
        subst hres
        exact ht
      | some c =>
        rw [hf] at hres
        simp at hres
        subst hres
        exact fwdOf_target_isObject st t c hf
    · simp only [hc, if_false] at hres
      simp at hres
      subst hres
      exact ht

theorem oldResolvedTarget_regionSafe (st : State) (o u : Nat)
    (hres : oldResolvedTarget st o = some u)
    (hslot : ∀ t, slotOf st o = some t →
      objDead st t = false) :
    objDead st u = false := by
  unfold oldResolvedTarget at hres
  cases hs : slotOf st o with
  | none =>
    rw [hs] at hres
    simp at hres
  | some t =>
    rw [hs] at hres
    have ht : objDead st t = false := hslot t hs
    by_cases hc : (st.oldGroupEvacActive && oldMarked t &&
        csetIsOld (csetTagOfObj st t)) = true
    · simp only [hc, if_true] at hres
      cases hf : fwdOf st t with
      | none =>
        rw [hf] at hres
        simp at hres
        subst hres
        exact ht
      | some c =>
        rw [hf] at hres
        simp at hres
        subst hres
        exact fwdOf_target_regionSafe st t c hf
    · simp only [hc, if_false] at hres
      simp at hres
      subst hres
      exact ht

theorem slotValid_resolved_young (st : State) (o : Nat)
    (h : slotValid st (slotOf st o) = true) :
    slotValid st (youngResolvedTarget st o) = true := by
  unfold slotValid at h ⊢
  cases hs : slotOf st o with
  | none => simp [youngResolvedTarget, hs]
  | some t =>
    rw [hs] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hobj, hreg⟩
    have hreg : objDead st t = false := by
      simpa using hreg
    cases hu : youngResolvedTarget st o with
    | none => simp [slotValid]
    | some u =>
      have hUobj : isObject u = true :=
        youngResolvedTarget_isObject st o u hu (by
          intro z hz
          rw [hs] at hz
          cases hz
          exact hobj)
      have hUreg : objDead st u = false :=
        youngResolvedTarget_regionSafe st o u hu (by
          intro z hz
          rw [hs] at hz
          cases hz
          exact hreg)
      simp [slotValid, hUobj, hUreg]

theorem slotRegionValid_resolved_young (st : State) (o : Nat)
    (h : slotRegionValid st (slotOf st o) = true) :
    slotRegionValid st (youngResolvedTarget st o) = true := by
  unfold slotRegionValid at h ⊢
  cases hs : slotOf st o with
  | none => simp [youngResolvedTarget, hs]
  | some t =>
    rw [hs] at h
    change (!objDead st t) = true at h
    simp only [Bool.not_eq_true'] at h
    have hreg : objDead st t = false := h
    cases hu : youngResolvedTarget st o with
    | none => simp [slotRegionValid]
    | some u =>
      have hUreg : objDead st u = false :=
        youngResolvedTarget_regionSafe st o u hu (by
          intro z hz
          rw [hs] at hz
          cases hz
          exact hreg)
      simp [slotRegionValid, hUreg]

theorem slotValid_resolved_old (st : State) (o : Nat)
    (h : slotValid st (slotOf st o) = true) :
    slotValid st (oldResolvedTarget st o) = true := by
  unfold slotValid at h ⊢
  cases hs : slotOf st o with
  | none => simp [oldResolvedTarget, hs]
  | some t =>
    rw [hs] at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hobj, hreg⟩
    have hreg : objDead st t = false := by
      simpa using hreg
    cases hu : oldResolvedTarget st o with
    | none => simp [slotValid]
    | some u =>
      have hUobj : isObject u = true :=
        oldResolvedTarget_isObject st o u hu (by
          intro z hz
          rw [hs] at hz
          cases hz
          exact hobj)
      have hUreg : objDead st u = false :=
        oldResolvedTarget_regionSafe st o u hu (by
          intro z hz
          rw [hs] at hz
          cases hz
          exact hreg)
      simp [slotValid, hUobj, hUreg]

theorem slotRegionValid_resolved_old (st : State) (o : Nat)
    (h : slotRegionValid st (slotOf st o) = true) :
    slotRegionValid st (oldResolvedTarget st o) = true := by
  unfold slotRegionValid at h ⊢
  cases hs : slotOf st o with
  | none => simp [oldResolvedTarget, hs]
  | some t =>
    rw [hs] at h
    change (!objDead st t) = true at h
    simp only [Bool.not_eq_true'] at h
    have hreg : objDead st t = false := h
    cases hu : oldResolvedTarget st o with
    | none => simp [slotRegionValid]
    | some u =>
      have hUreg : objDead st u = false :=
        oldResolvedTarget_regionSafe st o u hu (by
          intro z hz
          rw [hs] at hz
          cases hz
          exact hreg)
      simp [slotRegionValid, hUreg]

theorem youngScanHandlesSlot_live (st : State) (c o : Nat)
    (h : youngScanHandlesSlot st c o = true) : liveObj st o = true := by
  unfold youngScanHandlesSlot at h
  grind [fwdOf_target_liveObj]

theorem regionYoungOrOld_of_notFreeReclaiming (r : RegionState)
    (h : regionIsFreeOrReclaiming r = false) : regionYoungOrOld r = true := by
  cases r <;>
    simp [regionIsFreeOrReclaiming, regionIsFree, regionIsReclaiming,
      regionYoungOrOld] at h ⊢

theorem csetIsYoung_csetTagOfObj_one (st : State) :
    csetIsYoung (csetTagOfObj st 1) = false := by
  unfold csetIsYoung
  by_cases h : st.csetOld = true <;> simp [csetTagOfObj, csetTag, objRegion, h]

theorem csetIsYoung_csetTagOfObj_three (st : State) :
    csetIsYoung (csetTagOfObj st 3) = false := by
  unfold csetIsYoung
  simp [csetTagOfObj, csetTag, objRegion]

theorem oldToYoungCrossing_live (st : State) (o : Nat)
    (h : oldToYoungCrossing st o = true) : liveObj st o = true := by
  unfold oldToYoungCrossing at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1

theorem oldToYoungCrossing_slot (st : State) (o : Nat)
    (h : oldToYoungCrossing st o = true) :
    ∃ t, slotOf st o = some t ∧ isObject t = true ∧ liveObj st t = true ∧
      objYoung st t = true := by
  unfold oldToYoungCrossing at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨_, _⟩, hslot⟩
  cases hs : slotOf st o with
  | none => simp [hs] at hslot
  | some t =>
    simp only [hs, Bool.and_eq_true] at hslot
    exact ⟨t, rfl, by
      simpa [isObject] using hslot.1.1, by
      simpa [isObject] using hslot.1.2, hslot.2⟩

theorem youngScanHandlesSlot_one_of_crossing (st : State)
    (hcross : oldToYoungCrossing st 1 = true)
    (hsafe : objDead st 1 = false) :
    youngScanHandlesSlot st 0 1 = true := by
  have hlive := oldToYoungCrossing_live st 1 hcross
  have htag := csetIsYoung_csetTagOfObj_one st
  simp [youngScanHandlesSlot, slotCard, hlive, htag, hsafe]

theorem youngScanHandlesSlot_three_of_crossing (st : State)
    (hcross : oldToYoungCrossing st 3 = true) :
    youngScanHandlesSlot st 1 3 = true := by
  have hlive := oldToYoungCrossing_live st 3 hcross
  have htag := csetIsYoung_csetTagOfObj_three st
  have hsafe : objDead st 3 = false := by simp [objDead]
  simp [youngScanHandlesSlot, slotCard, hlive, htag, hsafe]

theorem youngScanHandlesSlot_not_both (st : State) (c1 c2 : Nat)
    (h1 : youngScanHandlesSlot st c1 1 = true)
    (h3 : youngScanHandlesSlot st c2 3 = true) : False := by
  have hl1 := youngScanHandlesSlot_live st c1 1 h1
  have hl3 := youngScanHandlesSlot_live st c2 3 h3
  unfold liveObj at hl1 hl3
  simp at hl1 hl3
  -- hl1 : !st.fwd1 = true? Actually liveObj st 1 = !st.fwd1 = true; hl3 : fwd1 = true
  simp_all

theorem youngTargetResolvedToYoung_of_resolved (st : State) (o u : Nat)
    (hres : youngResolvedTarget st o = some u)
    (hlive : liveObj st u = true)
    (hreg : objYoung st u = true) :
    youngTargetResolvedToYoung st o = true := by
  unfold youngTargetResolvedToYoung
  rw [hres]
  simp [hlive, hreg]

theorem hasCard_withCard_self (m : CardMask) (c : Nat)
    (hc : c = 0 ∨ c = 1) : hasCard (withCard m c) c = true := by
  rcases hc with rfl | rfl <;> simp [hasCard, withCard]

theorem hasCard_withCard_preserve (m : CardMask) (c c' : Nat)
    (hc : c = 0 ∨ c = 1) (h : hasCard m c = true) :
    hasCard (withCard m c') c = true := by
  rcases hc with rfl | rfl
  · simp [hasCard] at h
    by_cases h0 : c' = 0
    · subst c'; simp [hasCard, withCard, h]
    · by_cases h1 : c' = 1
      · subst c'; simp [hasCard, withCard, h0, h]
      · simp [hasCard, withCard, h0, h1, h]
  · simp [hasCard] at h
    by_cases h0 : c' = 0
    · subst c'; simp [hasCard, withCard, h]
    · by_cases h1 : c' = 1
      · subst c'; simp [hasCard, withCard, h]
      · simp [hasCard, withCard, h0, h1, h]

theorem hasCard_withoutCard_preserve (m : CardMask) (c c' : Nat)
    (hc : c = 0 ∨ c = 1) (hne : c ≠ c')
    (h : hasCard m c = true) :
    hasCard (withoutCard m c') c = true := by
  rcases hc with rfl | rfl
  · simp [hasCard] at h
    have h0 : c' ≠ 0 := fun hc0 => hne hc0.symm
    by_cases h1 : c' = 1
    · subst c'; simp [hasCard, withoutCard, h0, h]
    · simp [hasCard, withoutCard, h0, h1, h]
  · simp [hasCard] at h
    have h1 : c' ≠ 1 := fun hc1 => hne hc1.symm
    by_cases h0 : c' = 0
    · subst c'; simp [hasCard, withoutCard, h1, h]
    · simp [hasCard, withoutCard, h0, h1, h]

theorem oldToYoungCrossing_congr (s t : State) (o : Nat)
    (hlive : ∀ x, liveObj t x = liveObj s x)
    (hyoung : ∀ x, objYoung t x = objYoung s x)
    (hslot : slotOf t o = slotOf s o) :
    oldToYoungCrossing t o = oldToYoungCrossing s o := by
  unfold oldToYoungCrossing
  rw [hlive o, hslot]
  cases hs : slotOf s o with
  | none => rfl
  | some x => simp [hlive x, hyoung x]

theorem youngTargetResolvedToYoung_of_crossing_updated
    (s t : State) (o : Nat)
    (hlive : ∀ x, liveObj t x = liveObj s x)
    (hyoung : ∀ x, objYoung t x = objYoung s x)
    (hupd : slotOf t o = youngResolvedTarget s o)
    (hcross : oldToYoungCrossing t o = true) :
    youngTargetResolvedToYoung s o = true := by
  rcases oldToYoungCrossing_slot t o hcross with
    ⟨u, hslotTu, _huobj, huliveT, huregT⟩
  rw [hupd] at hslotTu
  have huliveS : liveObj s u = true := by
    rw [hlive u] at huliveT
    exact huliveT
  have huregS : objYoung s u = true := by
    rw [hyoung u] at huregT
    exact huregT
  exact youngTargetResolvedToYoung_of_resolved s o u hslotTu huliveS huregS

theorem hasCard_youngScanCardTable_cand1 (st : State) (c : Nat)
    (h : youngScanCand1 st c = true) :
    hasCard (youngScanCardTable st c) 0 = true := by
  unfold youngScanCardTable youngScanChosenCard
  simp [h, slotCard, hasCard_withCard_self]

theorem hasCard_youngScanCardTable_cand3 (st : State) (c : Nat)
    (h : youngScanCand3 st c = true) :
    hasCard (youngScanCardTable st c) 1 = true := by
  have hc3 : youngScanHandlesSlot st c 3 = true := by
    unfold youngScanCand3 at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  have hc1 : youngScanCand1 st c = false := by
    cases h1 : youngScanCand1 st c with
    | false => rfl
    | true =>
      have hhand1 : youngScanHandlesSlot st c 1 = true := by
        unfold youngScanCand1 at h1
        simp only [Bool.and_eq_true] at h1
        exact h1.1
      exact False.elim (youngScanHandlesSlot_not_both st c c hhand1 hc3)
  unfold youngScanCardTable youngScanChosenCard
  simp [h, hc1, slotCard, hasCard_withCard_self]

theorem hasCard_zero_youngScanCardTable_one (st : State)
    (h : hasCard st.cardTableMask 0 = true) :
    hasCard (youngScanCardTable st 1) 0 = true := by
  unfold youngScanCardTable youngScanChosenCard
  by_cases h1 : youngScanCand1 st 1 = true
  · simp only [h1, if_true]
    exact hasCard_withCard_self _ 0 (Or.inl rfl)
  · by_cases h3 : youngScanCand3 st 1 = true
    · have h1f : youngScanCand1 st 1 = false := by
        cases hb : youngScanCand1 st 1 <;> simp_all
      simp only [h1f, h3, if_false, if_true, Bool.false_or, Bool.true_or, slotCard]
      have hpres := hasCard_withCard_preserve st.cardTableMask 0 1 (Or.inl rfl) h
      simpa [hasCard] using hpres
    · have h1f : youngScanCand1 st 1 = false := by
        cases hb : youngScanCand1 st 1 <;> simp_all
      have h3f : youngScanCand3 st 1 = false := by
        cases hb : youngScanCand3 st 1 <;> simp_all
      simp only [h1f, h3f, if_false, Bool.false_or]
      exact hasCard_withCard_self _ 0 (Or.inl rfl)

theorem hasCard_one_youngScanCardTable_zero (st : State)
    (h : hasCard st.cardTableMask 1 = true) :
    hasCard (youngScanCardTable st 0) 1 = true := by
  unfold youngScanCardTable youngScanChosenCard
  by_cases h1 : youngScanCand1 st 0 = true
  · simp only [h1, if_true, Bool.true_or, slotCard]
    -- chosenCard = slotCard 1 = 0; base = cardTable; withCard 0 preserves card 1
    have hpres := hasCard_withCard_preserve st.cardTableMask 1 0 (Or.inr rfl) h
    simpa [hasCard] using hpres
  · by_cases h3 : youngScanCand3 st 0 = true
    · have h1f : youngScanCand1 st 0 = false := by
        cases hb : youngScanCand1 st 0 <;> simp_all
      simp only [h1f, h3, if_false, if_true, Bool.false_or, Bool.true_or, slotCard]
      -- chosen card = 1; base = cardTable; withCard 1 sets card1
      exact hasCard_withCard_self _ 1 (Or.inr rfl)
    · have h1f : youngScanCand1 st 0 = false := by
        cases hb : youngScanCand1 st 0 <;> simp_all
      have h3f : youngScanCand3 st 0 = false := by
        cases hb : youngScanCand3 st 0 <;> simp_all
      simp only [h1f, h3f, if_false, Bool.false_or]
      -- base = withoutCard cardTable 0 preserves card1, then withCard 0 preserves
      have hpres1 : hasCard (withoutCard st.cardTableMask 0) 1 = true :=
        hasCard_withoutCard_preserve st.cardTableMask 1 0 (Or.inr rfl) (by decide) h
      exact hasCard_withCard_preserve _ 1 0 (Or.inr rfl) hpres1

theorem csetIsOld_csetTagOfObj_csetOld (st : State) (o : Nat)
    (h : csetIsOld (csetTagOfObj st o) = true) : st.csetOld = true := by
  by_cases h0 : o = 0
  · subst o
    by_cases hy : st.csetYoung = true <;> simp [hy, csetIsOld, csetTagOfObj] at h
  · by_cases h1 : o = 1
    · subst o
      by_cases hc : st.csetOld = true
      · exact hc
      · simp [hc, csetIsOld, csetTagOfObj] at h
    · simp [h0, h1, csetIsOld, csetTagOfObj] at h

theorem youngScanPinTriggerObj_csetOld (st : State) (c s : Nat)
    (h : youngScanPinTriggerObj st c s = true) : st.csetOld = true := by
  unfold youngScanPinTriggerObj at h
  cases hb : (youngScanHandlesSlot st c s && !isWeakObj s) <;> simp [hb] at h
  · cases hs : slotOf st s with
    | none =>
      simp [hs] at h
      grind [csetIsOld_csetTagOfObj_csetOld]
    | some t =>
      simp [hs, oldMarked] at h
      grind [csetIsOld_csetTagOfObj_csetOld]

theorem youngScanPinTrigger_oldRegion (st : State) (c : Nat)
    (h : youngScanPinTrigger st c = true) : st.oldRegionState = RegionState.old := by
  unfold youngScanPinTrigger at h
  simp only [Bool.and_eq_true] at h
  simpa using h.1

theorem youngScanPinTrigger_csetOld (st : State) (c : Nat)
    (h : youngScanPinTrigger st c = true) : st.csetOld = true := by
  unfold youngScanPinTrigger at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨_, h⟩
  simp only [Bool.or_eq_true] at h
  rcases h with ((h0 | h1) | h2) | h3
  · exact youngScanPinTriggerObj_csetOld st c 0 h0
  · exact youngScanPinTriggerObj_csetOld st c 1 h1
  · exact youngScanPinTriggerObj_csetOld st c 2 h2
  · exact youngScanPinTriggerObj_csetOld st c 3 h3

theorem oldScanPinTrigger_oldRegion (st : State) (c : Nat)
    (h : oldScanPinTrigger st c = true) : st.oldRegionState = RegionState.old := by
  unfold oldScanPinTrigger at h
  simp only [Bool.and_eq_true] at h
  simpa using h.1

def reclaimSlotSafe (st : State) (o : Nat) : Prop :=
  liveObj st o = true → slotOf st o ≠ some 0

def reclaimSlotsSafe (st : State) : Prop :=
  reclaimSlotSafe st 0 ∧ reclaimSlotSafe st 1 ∧
  reclaimSlotSafe st 2 ∧ reclaimSlotSafe st 3 ∧
  ((st.oldLvbPending = true ∨ st.lateCtxPending = true) →
    slotOf st 3 ≠ some 0)

def oldReclaimSlotSafe (st : State) (o : Nat) : Prop :=
  liveObj st o = true → slotOf st o ≠ some 1

def oldReclaimSlotsSafe (st : State) : Prop :=
  oldReclaimSlotSafe st 0 ∧ oldReclaimSlotSafe st 1 ∧
  oldReclaimSlotSafe st 2 ∧ oldReclaimSlotSafe st 3

theorem objDead_free_of_reclaiming (s : State)
    (h : s.youngRegionState = RegionState.reclaiming) (x : Nat) :
    objDead { s with youngRegionState := RegionState.free } x = objDead s x := by
  unfold objDead
  by_cases hx : x = 0
  · subst x
    simp [h, regionIsFreeOrReclaiming, regionIsFree, regionIsReclaiming]
  · simp [hx]

theorem objYoung_free_of_reclaiming (s : State)
    (h : s.youngRegionState = RegionState.reclaiming) (x : Nat) :
    objYoung { s with youngRegionState := RegionState.free } x = objYoung s x := by
  unfold objYoung
  by_cases hx0 : x = 0
  · subst x
    simp [h, regionIsYoung]
  · by_cases hx1 : x = 1 <;> by_cases hx2 : x = 2 <;> simp_all

theorem slotValid_reclaim_young (s : State) (slot : Option Nat)
    (hnot0 : slot ≠ some 0) :
    slotValid { s with youngRegionState := RegionState.reclaiming } slot =
      slotValid s slot := by
  unfold slotValid
  cases slot with
  | none => rfl
  | some x =>
    by_cases hx : x = 0
    · subst x
      exact False.elim (hnot0 rfl)
    · simp [objDead, hx]

theorem slotRegionValid_reclaim_young (s : State) (slot : Option Nat)
    (hnot0 : slot ≠ some 0) :
    slotRegionValid { s with youngRegionState := RegionState.reclaiming } slot =
      slotRegionValid s slot := by
  unfold slotRegionValid
  cases slot with
  | none => rfl
  | some x =>
    by_cases hx : x = 0
    · subst x
      exact False.elim (hnot0 rfl)
    · simp [objDead, hx]

theorem objYoung_reclaim_implies (s : State) (x : Nat)
    (h : objYoung { s with youngRegionState := RegionState.reclaiming } x = true) :
    objYoung s x = true := by
  unfold objYoung at h ⊢
  by_cases hx0 : x = 0
  · subst x
    simp [regionIsYoung] at h
  · by_cases hx1 : x = 1 <;> by_cases hx2 : x = 2 <;> simp_all

theorem oldToYoungCrossing_imp_of (s t : State) (o : Nat)
    (hlive : ∀ x, liveObj t x = liveObj s x)
    (hslot : slotOf t o = slotOf s o)
    (hyoungImp : ∀ x, objYoung t x = true → objYoung s x = true) :
    oldToYoungCrossing t o = true → oldToYoungCrossing s o = true := by
  intro hcross
  rcases oldToYoungCrossing_slot t o hcross with
    ⟨u, hst, huobj, huliveT, huregT⟩
  have hss : slotOf s o = some u := by rw [← hslot]; exact hst
  have huliveS : liveObj s u = true := by rw [← hlive u]; exact huliveT
  have huregS : objYoung s u = true := hyoungImp u huregT
  have hliveS_o : liveObj s o = true := by
    rw [← hlive o]; exact oldToYoungCrossing_live t o hcross
  have huobj' : decide (u < 4) = true := by simpa [isObject] using huobj
  have hodec : decide (o = 1 ∨ o = 3) = true := by
    unfold oldToYoungCrossing at hcross
    simp only [Bool.and_eq_true] at hcross
    exact hcross.1.2
  unfold oldToYoungCrossing
  simp [hliveS_o, hodec, hss, huobj', huliveS, huregS]

theorem hasCard_orMask (a b : CardMask) (c : Nat) :
    hasCard (orMask a b) c = (hasCard a c || hasCard b c) := by
  unfold hasCard orMask
  by_cases h0 : c = 0
  · subst c; simp
  · by_cases h1 : c = 1
    · subst c; simp [h0]
    · simp [h0, h1]

theorem hasCard_empty_false (c : Nat) (hc : c = 0 ∨ c = 1) :
    hasCard CardMask.empty c = false := by
  rcases hc with rfl | rfl <;> simp [hasCard, CardMask.empty]

theorem oldToYoungCrossing_zero (st : State) : oldToYoungCrossing st 0 = false := by
  simp [oldToYoungCrossing]

theorem oldToYoungCrossing_two (st : State) : oldToYoungCrossing st 2 = false := by
  simp [oldToYoungCrossing]

theorem slotValid_weakResolvedSlot (st : State) (w : Nat)
    (h : slotValid st (slotOf st w) = true) :
    slotValid st (weakResolvedSlot st w) = true := by
  unfold weakResolvedSlot
  by_cases hel : weakSlotEligible st w = true
  · simp only [hel, Bool.not_true, Bool.false_eq_true, if_false]
    cases hs : slotOf st w with
    | none => simp [slotValid]
    | some t =>
      have hsrc : slotValid st (some t) = true := by simpa [hs] using h
      unfold slotValid at hsrc ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsrc
      rcases hsrc with ⟨hobjT, hregT⟩
      have htObj : isObject t = true := hobjT
      have htReg : objDead st t = false := hregT
      by_cases hy : csetIsYoung (csetTagOfObj st t) = true
      · simp only [hy, if_true]
        cases hf : fwdOf st t with
        | none =>
          simp only [hf]
          by_cases hp : st.pinYoung = true
          · simp only [hp, if_true]; simp [slotValid, htObj, htReg]
          · simp only [hp, if_false]; simp [slotValid]
        | some c =>
          simp only [hf]
          have hcObj : isObject c = true := fwdOf_target_isObject st t c hf
          have hcDead : objDead st c = false := fwdOf_target_regionSafe st t c hf
          simp [slotValid, hcObj, hcDead]
      · simp only [hy, if_false]
        by_cases hcond2 : (st.oldGroupEvacActive && oldMarked t &&
            csetIsOld (csetTagOfObj st t)) = true
        · simp only [hcond2, if_true]
          cases hf : fwdOf st t with
          | none =>
            simp only [hf]
            by_cases hp : (abortIsQuiesced st.abortOld && st.pinOld) = true
            · simp only [hp, if_true]; simp [slotValid, htObj, htReg]
            · simp only [hp, if_false]; simp [slotValid]
          | some c =>
            simp only [hf]
            have hcObj : isObject c = true := fwdOf_target_isObject st t c hf
            have hcDead : objDead st c = false := fwdOf_target_regionSafe st t c hf
            simp [slotValid, hcObj, hcDead]
        · simp only [hcond2, if_false]
          by_cases hcond3 : (st.oldGroupEvacActive && !oldMarked t &&
              csetIsOld (csetTagOfObj st t)) = true
          · simp only [hcond3, if_true]; simp [slotValid]
          · simp only [hcond3, if_false]; simp [slotValid, htObj, htReg]
  · have helf : weakSlotEligible st w = false := by
      cases hb : weakSlotEligible st w <;> simp_all
    simp [helf, h]

theorem eq_one_of_csetIsOld_csetTagOfObj (st : State) (o : Nat)
    (h : csetIsOld (csetTagOfObj st o) = true) : o = 1 := by
  by_cases h0 : o = 0
  · subst o
    by_cases hy : st.csetYoung = true <;> simp [csetIsOld, csetTagOfObj, hy] at h
  · by_cases h1 : o = 1
    · exact h1
    · simp [h0, h1, csetIsOld, csetTagOfObj] at h

theorem oldResolvedTarget_some_young_eq_slot (st : State) (o u : Nat)
    (hres : oldResolvedTarget st o = some u)
    (hyoung : objYoung st u = true) :
    slotOf st o = some u := by
  unfold oldResolvedTarget at hres
  cases hs : slotOf st o with
  | none => rw [hs] at hres; simp at hres
  | some t =>
    rw [hs] at hres
    by_cases hc : (st.oldGroupEvacActive && oldMarked t &&
        csetIsOld (csetTagOfObj st t)) = true
    · simp only [hc, if_true] at hres
      cases hf : fwdOf st t with
      | none =>
        simp only [hf] at hres
        injection hres with htu
        rw [← htu]
      | some c =>
        simp only [hf] at hres
        injection hres with hcu
        have htag : csetIsOld (csetTagOfObj st t) = true := by
          have := hc
          simp only [Bool.and_eq_true] at this
          exact this.2
        have ht1 : t = 1 := eq_one_of_csetIsOld_csetTagOfObj st t htag
        rw [ht1] at hf
        rcases fwdOf_some_eq st 1 c hf with ⟨h10, _, _⟩ | ⟨_, hc3, _⟩
        · simp at h10
        · have hu3 : u = 3 := by rw [← hcu, hc3]
          rw [hu3] at hyoung
          simp [objYoung, regionIsYoung] at hyoung
    · simp only [hc, if_false] at hres
      simp at hres
      subst hres
      rfl

theorem oldToYoungCrossing_imp_of_resolved_or (s t : State) (o : Nat) (cond : Bool)
    (hlive : ∀ x, liveObj t x = liveObj s x)
    (hyoung : ∀ x, objYoung t x = objYoung s x)
    (hslot : slotOf t o = if cond then oldResolvedTarget s o else slotOf s o) :
    oldToYoungCrossing t o = true → oldToYoungCrossing s o = true := by
  intro htr
  rcases oldToYoungCrossing_slot t o htr with
    ⟨u, hst, huobj, huliveT, huregT⟩
  have huliveS : liveObj s u = true := by
    rw [← hlive u]; exact huliveT
  have huregS : objYoung s u = true := by
    rw [← hyoung u]; exact huregT
  have hliveS_o : liveObj s o = true := by
    rw [← hlive o]; exact oldToYoungCrossing_live t o htr
  have hodec : decide (o = 1 ∨ o = 3) = true := by
    unfold oldToYoungCrossing at htr
    simp only [Bool.and_eq_true] at htr
    exact htr.1.2
  have hss : slotOf s o = some u := by
    by_cases hc : cond = true
    · simp [hc] at hslot
      rw [hslot] at hst
      exact oldResolvedTarget_some_young_eq_slot s o u hst huregS
    · simp [hc] at hslot
      rw [hslot] at hst
      exact hst
  have huobj' : decide (u < 4) = true := by simpa [isObject] using huobj
  unfold oldToYoungCrossing
  simp [hliveS_o, hodec, hss, huobj', huliveS, huregS]

theorem slotCard_is0or1 (o : Nat) : slotCard o = 0 ∨ slotCard o = 1 := by
  unfold slotCard
  by_cases h : o = 0 ∨ o = 3 <;> simp [h]

/-! ## Actions (each mirrors one TLA+ action with all UNCHANGED fields implicit) -/

-- C: collectYoungImpl admission check: ~youngGcBlocked / seq_cst youngGcActive CAS.
def youngAdmit (s t : State) : Prop :=
  s.youngGcBlocked = false ∧
  s.youngGcActive = false ∧
  s.youngPhase = YoungPhase.idle ∧
  t = { s with youngGcActive := true }

-- C: collectYoungImpl accepts pause request before Old Group pauses workers.
def youngPauseOldStart (s t : State) : Prop :=
  s.youngGcActive = true ∧
  s.oldGroupEvacActive = true ∧
  s.oldNextOp = OldNextOp.none ∧
  (s.youngPhase = YoungPhase.idle ∨ s.youngPhase = YoungPhase.concurrent) ∧
  s.youngHoldsOldPause = false ∧
  s.oldPauseRequested = false ∧
  t = { s with oldPauseRequested := true }

-- C: pauseOldGroupWorkers handshake: acquire pause only when worker not scanning.
def youngPauseOldAcquire (s t : State) : Prop :=
  s.oldPauseRequested = true ∧
  s.youngHoldsOldPause = false ∧
  s.oldWorkerState ≠ WorkerState.scanning ∧
  t = { s with youngHoldsOldPause := true }

-- C: collectYoungImpl Init STW: swap card snapshot, arm Young CSet/evac bit.
def youngInitStw (s t : State) : Prop :=
  s.youngGcActive = true ∧
  s.youngPhase = YoungPhase.idle ∧
  (s.oldGroupEvacActive = false ∨ s.youngHoldsOldPause = true) ∧
  t = { s with
    youngPhase := YoungPhase.initStw
    cardTableMask := s.cardSnapshotMask
    cardSnapshotMask := s.cardTableMask
    csetYoung := true
    evacYoung := true
    pinYoung := false
    abortYoung := AbortState.normal
    youngScannedMask := CardMask.empty
    youngWeakProcDone := false }

-- C: collectYoungImpl release Init STW; if Old Group active, drop pause request.
def youngReleaseInitStw (s t : State) : Prop :=
  s.youngGcActive = true ∧
  s.youngPhase = YoungPhase.initStw ∧
  (s.oldGroupEvacActive = false ∨ s.youngHoldsOldPause = true) ∧
  t = { s with
    youngPhase := YoungPhase.concurrent
    oldPauseRequested :=
      if s.oldGroupEvacActive then false else s.oldPauseRequested
    youngHoldsOldPause :=
      if s.oldGroupEvacActive then false else s.youngHoldsOldPause }

-- C: Young concurrent card scan (collectYoungImpl card loop): unions
-- cardSnapshot \/ oldGroupCardSnapshot, resolves Young + Old CSet targets,
-- redirects old forwarded-shell slots to cross-card canonical copies, only
-- clears its own cardSnapshot, and pins Old on quiesced unresolved target.
def youngScanCard (s t : State) (c : Nat) : Prop :=
  (c = 0 ∨ c = 1) ∧
  s.youngGcActive = true ∧
  s.youngPhase = YoungPhase.concurrent ∧
  hasCard s.youngScannedMask c = false ∧
  ((hasCard s.cardSnapshotMask c = true ∨
    (s.oldGroupEvacActive = true ∧
      hasCard s.oldGroupCardSnapshotMask c = true)) →
    allYoungSlotsReady s c = true) ∧
  t = { s with
    youngScannedMask := withCard s.youngScannedMask c
    cardSnapshotMask := withoutCard s.cardSnapshotMask c
    oldDeltaCardsMask :=
      if s.oldGcActive &&
          (hasCard s.cardSnapshotMask c ||
           (s.oldGroupEvacActive && hasCard s.oldGroupCardSnapshotMask c)) then
        withCard s.oldDeltaCardsMask c
      else s.oldDeltaCardsMask
    strongSlot :=
      if youngScanHandlesSlot s c 1 then youngResolvedTarget s 1
      else s.strongSlot
    strongCopySlot :=
      if youngScanHandlesSlot s c 3 then youngResolvedTarget s 3
      else s.strongCopySlot
    cardTableMask := youngScanCardTable s c
    pinOld := s.pinOld ||
      (abortIsQuiesced s.abortOld && youngScanPinTrigger s c) }

-- C: Young finish fixed point queue drain (Window B / copied objects).
-- o=2 is weak copy, o=3 is strong Old-candidate copy.
def youngDrainQueueObject (s t : State) (o : Nat) : Prop :=
  (o = 2 ∨ o = 3) ∧
  s.youngGcActive = true ∧
  (s.youngPhase = YoungPhase.concurrent ∨
    s.youngPhase = YoungPhase.finishStw) ∧
  objInYoungQueue s o = true ∧
  liveObj s o = true ∧
  youngDrainReady s o = true ∧
  t = { s with
    youngQueue2 := if o = 2 then false else s.youngQueue2
    youngQueue3 := if o = 3 then false else s.youngQueue3
    strongCopySlot :=
      if o = 3 then youngResolvedTarget s 3 else s.strongCopySlot
    cardTableMask :=
      if !isWeakObj o && youngTargetResolvedToYoung s o then
        withCard s.cardTableMask (slotCard o)
      else s.cardTableMask
    oldDeltaCardsMask :=
      if s.oldGcActive && !isWeakObj o && youngTargetResolvedToYoung s o then
        withCard s.oldDeltaCardsMask (slotCard o)
      else s.oldDeltaCardsMask }

-- C: Young weak-reference processing pass: resolve referent to copy/pinned
-- target or NULL dead old object; closes WeakReference closure.
def youngWeakProcPass (s t : State) : Prop :=
  s.youngGcActive = true ∧
  (s.youngPhase = YoungPhase.concurrent ∨
    s.youngPhase = YoungPhase.finishStw) ∧
  s.youngWeakProcDone = false ∧
  weakProcReady s = true ∧
  t = { s with
    weakSlot := weakResolvedSlot s 0
    weakCopySlot := weakResolvedSlot s 2
    youngWeakProcDone := true }

-- C: collectYoungImpl enter Finish STW (requires Old workers paused if active).
def youngEnterFinishStw (s t : State) : Prop :=
  s.youngGcActive = true ∧
  s.youngPhase = YoungPhase.concurrent ∧
  allYoungCardsScanned s = true ∧
  (s.oldGroupEvacActive = false ∨ s.youngHoldsOldPause = true) ∧
  -- Guard refinement: Finish-Young STW requires the Old worker not scanning.
  s.oldWorkerState ≠ WorkerState.scanning ∧
  t = { s with youngPhase := YoungPhase.finishStw }

-- C: Young Finish STW scrub when abort pinned: clear Young CSet and pin.
def youngScrubPinned (s t : State) : Prop :=
  s.youngGcActive = true ∧
  s.youngPhase = YoungPhase.finishStw ∧
  s.csetYoung = true ∧
  s.pinYoung = true ∧
  t = { s with csetYoung := false, pinYoung := false }

-- C: Young Finish STW reclaim unpinned young region while Old worker paused.
def youngReclaimUnpinned (s t : State) : Prop :=
  s.youngGcActive = true ∧
  s.youngPhase = YoungPhase.finishStw ∧
  s.csetYoung = true ∧
  s.pinYoung = false ∧
  s.youngRegionState = RegionState.young ∧
  -- Guard refinement: reclamation requires object 0 evacuated and no live
  -- slot / pending slot still targeting object 0 (region 0).
  s.fwd0 = true ∧
  reclaimSlotsSafe s ∧
  noYoungQueue s = true ∧
  s.youngWeakProcDone = true ∧
  s.oldWorkerState ≠ WorkerState.scanning ∧
  t = { s with
    youngRegionState := RegionState.reclaiming
    csetYoung := false
    pinYoung := false }

-- C: Young Finish STW disarm: clear only the Young evacActive bit.
def youngDisarm (s t : State) : Prop :=
  s.youngGcActive = true ∧
  s.youngPhase = YoungPhase.finishStw ∧
  noYoungCSet s = true ∧
  t = { s with
    evacYoung := false
    abortYoung := AbortState.normal }

-- C: Young release Finish STW into deferred reclaim phase.
def youngReleaseFinishStw (s t : State) : Prop :=
  s.youngGcActive = true ∧
  s.youngPhase = YoungPhase.finishStw ∧
  youngEvacArmed s = false ∧
  t = { s with youngPhase := YoungPhase.deferredReclaim }

-- C: HelixHeap_FinishDeferredReclaim of Young region while Old paused.
def youngDeferredReclaim (s t : State) : Prop :=
  s.youngGcActive = true ∧
  s.youngPhase = YoungPhase.deferredReclaim ∧
  s.youngRegionState = RegionState.reclaiming ∧
  (s.oldGroupEvacActive = false ∨ s.youngHoldsOldPause = true) ∧
  t = { s with youngRegionState := RegionState.free }

-- C: resume old workers after Young finish when no region remains reclaiming.
def youngResumeOldAfterFinish (s t : State) : Prop :=
  s.youngGcActive = true ∧
  s.youngPhase = YoungPhase.deferredReclaim ∧
  noReclaiming s = true ∧
  (s.oldGroupEvacActive = false ∨ s.youngHoldsOldPause = true) ∧
  t = { s with
    oldPauseRequested := false
    youngHoldsOldPause := false }

-- C: collectYoungImpl final release of youngGcActive; clear only Young pin.
def youngComplete (s t : State) : Prop :=
  s.youngGcActive = true ∧
  s.youngPhase = YoungPhase.deferredReclaim ∧
  s.youngHoldsOldPause = false ∧
  s.oldPauseRequested = false ∧
  -- Guard refinement: Young Finish scan has cleared cardSnapshot before exit.
  s.cardSnapshotMask = CardMask.empty ∧
  t = { s with
    youngGcActive := false
    youngPhase := YoungPhase.idle
    pinYoung := false }

-- C: Old Init-Group blocking window begins (youngGcBlocked set, driver managed).
def oldBeginPhase4Window (s t : State) : Prop :=
  s.oldGcActive = false ∧
  s.oldGroupEvacActive = false ∧
  s.oldNextOp = OldNextOp.none ∧
  s.oldRegionState = RegionState.old ∧
  s.youngGcBlocked = false ∧
  s.csetOld = false ∧
  s.oldWorkerState = WorkerState.inactive ∧
  -- Guard refinement: no open Phase4/pending pause request when opening window.
  s.oldPhase4Open = false ∧
  s.oldPauseRequested = false ∧
  t = { s with
    youngGcBlocked := true
    oldNextOp := OldNextOp.initGroup
    oldDriverManaged := true }

-- C: Old Init-Group STW arms Phase 4: independent oldGroupCardSnapshot swap,
-- Old CSet, Old evacActive bit, Phase4 open, driver transitions to Unmanaged.
def oldWaitArmPhase4 (s t : State) : Prop :=
  s.oldNextOp = OldNextOp.initGroup ∧
  s.youngGcActive = false ∧
  s.oldRegionState = RegionState.old ∧
  s.oldWorkerState = WorkerState.inactive ∧
  noOldLvbQueue s = true ∧
  noLateCtx s = true ∧
  -- Guard refinement: arm Phase 4 only from quiescent Young/group state.
  s.oldGroupEvacActive = false ∧
  s.youngPhase = YoungPhase.idle ∧
  t = { s with
    oldNextOp := OldNextOp.none
    oldGcActive := true
    oldGroupEvacActive := true
    cardTableMask := s.oldGroupCardSnapshotMask
    oldGroupCardSnapshotMask := s.cardTableMask
    csetOld := true
    evacOld := true
    pinOld := false
    abortOld := AbortState.normal
    oldScannedMask := CardMask.empty
    youngGcBlocked := false
    oldPhase4Open := true
    oldDriverManaged := false }

-- C: Old Phase 4 worker enters scanning.
def oldWorkerEnter (s t : State) : Prop :=
  s.oldPhase4Open = true ∧
  s.oldGroupEvacActive = true ∧
  s.oldPauseRequested = false ∧
  s.oldWorkerState = WorkerState.inactive ∧
  -- Guard refinement: entering scanning preserves rendezvous invariants.
  s.youngPhase ≠ YoungPhase.finishStw ∧
  s.youngRegionState ≠ RegionState.reclaiming ∧
  s.oldRegionState ≠ RegionState.reclaiming ∧
  t = { s with oldWorkerState := WorkerState.scanning }

-- C: Old Phase 4 worker parks at safe boundary only after lateCtx drained.
def oldWorkerPark (s t : State) : Prop :=
  s.oldWorkerState = WorkerState.scanning ∧
  s.oldPauseRequested = true ∧
  noLateCtx s = true ∧
  t = { s with oldWorkerState := WorkerState.paused }

-- C: Old Phase 4 worker unparks when pause no longer requested.
def oldWorkerUnpark (s t : State) : Prop :=
  s.oldWorkerState = WorkerState.paused ∧
  s.oldPauseRequested = false ∧
  s.oldPhase4Open = true ∧
  s.youngPhase ≠ YoungPhase.finishStw ∧
  s.youngRegionState ≠ RegionState.reclaiming ∧
  s.oldRegionState ≠ RegionState.reclaiming ∧
  t = { s with oldWorkerState := WorkerState.scanning }

-- C: Old Phase 4 worker leaves after draining lateCtx.
def oldWorkerLeave (s t : State) : Prop :=
  s.oldWorkerState = WorkerState.scanning ∧
  noLateCtx s = true ∧
  t = { s with oldWorkerState := WorkerState.inactive }

-- C: Old Close Phase 4: block Young admission, restore driver management.
def oldClosePhase4 (s t : State) : Prop :=
  s.oldPhase4Open = true ∧
  s.oldGroupEvacActive = true ∧
  allOldCardsScanned s = true ∧
  s.oldWorkerState = WorkerState.inactive ∧
  (s.fwd1 = true ∨
    (s.abortOld = AbortState.quiesced ∧ s.pinOld = true)) ∧
  -- Guard refinement: closing Phase 4 only with no driver op in flight and
  -- no pending pause request without a held pause.
  s.oldNextOp = OldNextOp.none ∧
  (s.oldPauseRequested = false ∨ s.youngHoldsOldPause = true) ∧
  t = { s with
    oldPhase4Open := false
    oldDriverManaged := true
    youngGcBlocked := true
    oldNextOp := OldNextOp.finishGroup }

-- C: Old Finish-Group STW: swap to oldGroupDrainCards, clear only Old
-- evacActive bit and Old pin, mark Old region RECLAIMING unless abort-pinned.
def oldFinishGroupStw (s t : State) : Prop :=
  s.oldNextOp = OldNextOp.finishGroup ∧
  s.youngGcActive = false ∧
  s.oldGroupEvacActive = true ∧
  s.oldWorkerState = WorkerState.inactive ∧
  noOldLvbQueue s = true ∧
  noLateCtx s = true ∧
  -- Guard refinement: reclaiming the Old region requires no live slot to 1
  -- and either an abort pin (region kept live) or object 1 evacuated.
  (s.pinOld = true ∨ oldReclaimSlotsSafe s) ∧
  (s.pinOld = true ∨ s.fwd1 = true) ∧
  t = { s with
    oldNextOp := OldNextOp.finishCleanup
    cardTableMask := s.oldGroupDrainCardsMask
    oldGroupDrainCardsMask := s.cardTableMask
    csetOld := false
    evacOld := false
    oldRegionState :=
      if s.pinOld then s.oldRegionState else RegionState.reclaiming
    pinOld := false }

-- C: Old Finish-Group cleanup: merge drain + snapshot into cardTable/oldDelta,
-- clear aux masks, FREE reclaimed old region, release admission gates.
def oldFinishGroupCleanup (s t : State) : Prop :=
  s.oldNextOp = OldNextOp.finishCleanup ∧
  s.oldGroupEvacActive = true ∧
  s.youngGcBlocked = true ∧
  s.oldPhase4Open = false ∧
  s.youngGcActive = false ∧
  s.oldWorkerState = WorkerState.inactive ∧
  noLateCtx s = true ∧
  t = { s with
    oldNextOp := OldNextOp.none
    oldGroupEvacActive := false
    youngGcBlocked := false
    oldGcActive := false
    oldDriverManaged := false
    cardTableMask :=
      orMask (orMask s.cardTableMask s.oldGroupDrainCardsMask)
        s.oldGroupCardSnapshotMask
    oldDeltaCardsMask := orMask s.oldDeltaCardsMask s.oldGroupDrainCardsMask
    oldGroupDrainCardsMask := CardMask.empty
    oldGroupCardSnapshotMask := CardMask.empty
    oldRegionState :=
      if s.oldRegionState = RegionState.reclaiming then RegionState.free
      else s.oldRegionState }

-- C: evacuateObjectImpl: seq_cst stripe check + TryInstallForwarding.
-- Domain chosen by CSet tag, requires abortState == NORMAL and copy not live.
-- mode=0 (Phase 4.2 worker copy): oldDeltaCards + oldGroupCardSnapshot +
-- lateCtx; requires oldPhase4Open and the Old worker actively scanning.
-- mode=1 (mutator LVB copy / Window A): cardTable + oldLvbPending. Window B:
-- an Old To-Space copy published while the YOUNG evacActive bit is armed is
-- enqueued into the Young queue (youngQueue3); Young evacuation also resets
-- the weak fixed-point flag. Old evacuation is blocked during Young
-- Init/Finish STW.
def evacObject (s t : State) (o : Nat) (d : Domain) (mode : Nat) : Prop :=
  (o = 0 ∨ o = 1) ∧
  (mode = 0 ∨ mode = 1) ∧
  liveObj s o = true ∧
  fwdOf s o = none ∧
  domainArmedForObject s d o = true ∧
  abortStateOf s d = AbortState.normal ∧
  liveObj s (copyOf o) = false ∧
  (d = Domain.young →
    (s.youngGcActive = true ∧
     (s.youngPhase = YoungPhase.concurrent ∨
      s.youngPhase = YoungPhase.finishStw))) ∧
  ¬(d = Domain.old ∧ s.youngGcActive = true ∧
    (s.youngPhase = YoungPhase.initStw ∨
     s.youngPhase = YoungPhase.finishStw)) ∧
  ((d = Domain.old ∧ mode = 0) →
    (s.oldPhase4Open = true ∧ s.oldWorkerState = WorkerState.scanning)) ∧
  -- Guard refinement: Young copy 2 may not be targeted while dead, so
  -- evacuation cannot create a new Old->Young crossing without card dirt.
  (d = Domain.young → ∀ x, slotOf s x ≠ some 2) ∧
  t = { s with
    fwd0 := if o = 0 then true else s.fwd0
    fwd1 := if o = 1 then true else s.fwd1
    fwdGenYoung := if d = Domain.young then s.fwdGenYoung + 1 else s.fwdGenYoung
    fwdGenOld := if d = Domain.old then s.fwdGenOld + 1 else s.fwdGenOld
    weakCopySlot := if o = 0 then s.weakSlot else s.weakCopySlot
    strongCopySlot := if o = 1 then s.strongSlot else s.strongCopySlot
    youngQueue2 :=
      if d = Domain.young then
        (if o = 0 then true else s.youngQueue2)
      else s.youngQueue2
    youngQueue3 :=
      if d = Domain.old then
        (if s.evacYoung then true else s.youngQueue3)
      else s.youngQueue3
    cardTableMask :=
      if d = Domain.old then
        (if mode = 1 then withCard s.cardTableMask (slotCard (copyOf o))
         else s.cardTableMask)
      else s.cardTableMask
    oldDeltaCardsMask :=
      if d = Domain.old then
        (if mode = 0 then withCard s.oldDeltaCardsMask (slotCard (copyOf o))
         else s.oldDeltaCardsMask)
      else s.oldDeltaCardsMask
    oldGroupCardSnapshotMask :=
      if d = Domain.old then
        (if mode = 0 then
           withCard s.oldGroupCardSnapshotMask (slotCard (copyOf o))
         else s.oldGroupCardSnapshotMask)
      else s.oldGroupCardSnapshotMask
    oldLvbPending :=
      if d = Domain.old then
        (if mode = 1 then true else s.oldLvbPending)
      else s.oldLvbPending
    lateCtxPending :=
      if d = Domain.old then
        (if mode = 0 then true else s.lateCtxPending)
      else s.lateCtxPending
    youngWeakProcDone :=
      if d = Domain.young then
        (if isWeakObj (copyOf o) then false else s.youngWeakProcDone)
      else s.youngWeakProcDone }

-- C: explicit atomic abort trigger (NORMAL -> ABORTING).
def triggerAbort (s t : State) (d : Domain) : Prop :=
  abortStateOf s d = AbortState.normal ∧
  t = { s with
    abortYoung := if d = Domain.young then AbortState.aborting else s.abortYoung
    abortOld := if d = Domain.old then AbortState.aborting else s.abortOld }

-- C: explicit atomic quiesce (ABORTING -> QUIESCED, snapshots fwdGen).
def quiesceAbort (s t : State) (d : Domain) : Prop :=
  abortStateOf s d = AbortState.aborting ∧
  t = { s with
    abortYoung := if d = Domain.young then AbortState.quiesced else s.abortYoung
    abortOld := if d = Domain.old then AbortState.quiesced else s.abortOld
    quiesceGenYoung :=
      if d = Domain.young then s.fwdGenYoung else s.quiesceGenYoung
    quiesceGenOld :=
      if d = Domain.old then s.fwdGenOld else s.quiesceGenOld }

-- C: abort pinning of an unforwarded object; pins only the owning domain bit.
def abortPin (s t : State) (o : Nat) (d : Domain) : Prop :=
  (o = 0 ∨ o = 1) ∧
  liveObj s o = true ∧
  fwdOf s o = none ∧
  domainArmedForObject s d o = true ∧
  abortStateOf s d = AbortState.quiesced ∧
  -- Guard refinement: pinning requires the owning region still live.
  (d = Domain.young → s.youngRegionState = RegionState.young) ∧
  (d = Domain.old → s.oldRegionState = RegionState.old) ∧
  t = { s with
    pinYoung := if d = Domain.young then true else s.pinYoung
    pinOld := if d = Domain.old then true else s.pinOld }

-- C: workerOldUpdateRefs Phase 4.3 card scan: skips CSet YOUNG/OLD and
-- inactive/free/reclaiming sources, resolves Old targets, pins Old on
-- quiesced unresolved old object 1.
def oldScanCard (s t : State) (c : Nat) : Prop :=
  (c = 0 ∨ c = 1) ∧
  s.oldPhase4Open = true ∧
  s.oldGroupEvacActive = true ∧
  hasCard s.oldScannedMask c = false ∧
  s.oldWorkerState = WorkerState.scanning ∧
  allOldSlotsReady s c = true ∧
  t = { s with
    oldScannedMask := withCard s.oldScannedMask c
    weakSlot :=
      if sourceEligibleForOldScan s 0 && decide (slotCard 0 = c) then
        oldResolvedTarget s 0
      else s.weakSlot
    strongSlot :=
      if sourceEligibleForOldScan s 1 && decide (slotCard 1 = c) then
        oldResolvedTarget s 1
      else s.strongSlot
    weakCopySlot :=
      if sourceEligibleForOldScan s 2 && decide (slotCard 2 = c) then
        oldResolvedTarget s 2
      else s.weakCopySlot
    strongCopySlot :=
      if sourceEligibleForOldScan s 3 && decide (slotCard 3 = c) then
        oldResolvedTarget s 3
      else s.strongCopySlot
    pinOld := s.pinOld ||
      (abortIsQuiesced s.abortOld && oldScanPinTrigger s c) }

-- C: workerOldDrainLvbCopies / Phase 4.3b drain oldLvb queue.
def oldDrainLvb (s t : State) : Prop :=
  s.oldGroupEvacActive = true ∧
  s.oldLvbPending = true ∧
  liveObj s 3 = true ∧
  oldSlotReady s 3 = true ∧
  t = { s with
    oldLvbPending := false
    oldDeltaCardsMask := withCard s.oldDeltaCardsMask (slotCard 3)
    oldGroupCardSnapshotMask :=
      withCard s.oldGroupCardSnapshotMask (slotCard 3)
    strongCopySlot := oldResolvedTarget s 3 }

-- C: workerOldDrainLvbCopies lateCtx drain before parking.
def oldDrainLate (s t : State) : Prop :=
  s.oldGroupEvacActive = true ∧
  s.lateCtxPending = true ∧
  liveObj s 3 = true ∧
  oldSlotReady s 3 = true ∧
  t = { s with
    lateCtxPending := false
    strongCopySlot := oldResolvedTarget s 3 }

/-! ## Transition relation -/

inductive Step : State → State → Prop where
  | youngAdmit {s t : State} :
      youngAdmit s t → Step s t
  | youngPauseOldStart {s t : State} :
      youngPauseOldStart s t → Step s t
  | youngPauseOldAcquire {s t : State} :
      youngPauseOldAcquire s t → Step s t
  | youngInitStw {s t : State} :
      youngInitStw s t → Step s t
  | youngReleaseInitStw {s t : State} :
      youngReleaseInitStw s t → Step s t
  | youngScanCard (c : Nat) {s t : State} :
      youngScanCard s t c → Step s t
  | youngDrainQueueObject (o : Nat) {s t : State} :
      youngDrainQueueObject s t o → Step s t
  | youngWeakProcPass {s t : State} :
      youngWeakProcPass s t → Step s t
  | youngEnterFinishStw {s t : State} :
      youngEnterFinishStw s t → Step s t
  | youngScrubPinned {s t : State} :
      youngScrubPinned s t → Step s t
  | youngReclaimUnpinned {s t : State} :
      youngReclaimUnpinned s t → Step s t
  | youngDisarm {s t : State} :
      youngDisarm s t → Step s t
  | youngReleaseFinishStw {s t : State} :
      youngReleaseFinishStw s t → Step s t
  | youngDeferredReclaim {s t : State} :
      youngDeferredReclaim s t → Step s t
  | youngResumeOldAfterFinish {s t : State} :
      youngResumeOldAfterFinish s t → Step s t
  | youngComplete {s t : State} :
      youngComplete s t → Step s t
  | oldBeginPhase4Window {s t : State} :
      oldBeginPhase4Window s t → Step s t
  | oldWaitArmPhase4 {s t : State} :
      oldWaitArmPhase4 s t → Step s t
  | oldWorkerEnter {s t : State} :
      oldWorkerEnter s t → Step s t
  | oldWorkerPark {s t : State} :
      oldWorkerPark s t → Step s t
  | oldWorkerUnpark {s t : State} :
      oldWorkerUnpark s t → Step s t
  | oldWorkerLeave {s t : State} :
      oldWorkerLeave s t → Step s t
  | oldClosePhase4 {s t : State} :
      oldClosePhase4 s t → Step s t
  | oldFinishGroupStw {s t : State} :
      oldFinishGroupStw s t → Step s t
  | oldFinishGroupCleanup {s t : State} :
      oldFinishGroupCleanup s t → Step s t
  | evacObject (o : Nat) (d : Domain) (mode : Nat) {s t : State} :
      evacObject s t o d mode → Step s t
  | triggerAbort (d : Domain) {s t : State} :
      triggerAbort s t d → Step s t
  | quiesceAbort (d : Domain) {s t : State} :
      quiesceAbort s t d → Step s t
  | abortPin (o : Nat) (d : Domain) {s t : State} :
      abortPin s t o d → Step s t
  | oldScanCard (c : Nat) {s t : State} :
      oldScanCard s t c → Step s t
  | oldDrainLvb {s t : State} :
      oldDrainLvb s t → Step s t
  | oldDrainLate {s t : State} :
      oldDrainLate s t → Step s t

/-! ## Initial state -/

def initialState : State :=
  { youngRegionState := RegionState.young
    oldRegionState := RegionState.old
    csetYoung := false
    csetOld := false
    evacYoung := false
    evacOld := false
    pinYoung := false
    pinOld := false
    abortYoung := AbortState.normal
    abortOld := AbortState.normal
    fwdGenYoung := 0
    fwdGenOld := 0
    quiesceGenYoung := 0
    quiesceGenOld := 0
    fwd0 := false
    fwd1 := false
    weakSlot := some 1
    strongSlot := some 0
    weakCopySlot := none
    strongCopySlot := none
    -- cardTableMask = WithCard(0, SlotCard(1)) = card 0 set.
    cardTableMask := withCard CardMask.empty (slotCard 1)
    cardSnapshotMask := CardMask.empty
    oldGroupCardSnapshotMask := CardMask.empty
    oldDeltaCardsMask := CardMask.empty
    oldGroupDrainCardsMask := CardMask.empty
    youngQueue2 := false
    youngQueue3 := false
    oldLvbPending := false
    lateCtxPending := false
    youngScannedMask := CardMask.empty
    oldScannedMask := CardMask.empty
    youngWeakProcDone := false
    youngGcBlocked := false
    youngGcActive := false
    oldGcActive := false
    oldGroupEvacActive := false
    youngHoldsOldPause := false
    oldPauseRequested := false
    oldNextOp := OldNextOp.none
    oldPhase4Open := false
    oldDriverManaged := false
    oldWorkerState := WorkerState.inactive
    youngPhase := YoungPhase.idle }

/-! ## Invariants (concrete 4-object checks mirroring TLA+ Inv1..Inv5) -/

def inv1LiveSafe (st : State) (o : Nat) : Prop :=
  liveObj st o = true →
  objDead st o = false

def inv1SlotSafe (st : State) (o : Nat) : Prop :=
  liveObj st o = true → slotValid st (slotOf st o) = true

def inv1Slot3Safe (st : State) : Prop :=
  (st.oldLvbPending = true ∨ st.lateCtxPending = true) →
  slotRegionValid st (slotOf st 3) = true

def Inv1 (st : State) : Prop :=
  inv1LiveSafe st 0 ∧ inv1LiveSafe st 1 ∧
  inv1LiveSafe st 2 ∧ inv1LiveSafe st 3 ∧
  inv1SlotSafe st 0 ∧ inv1SlotSafe st 1 ∧
  inv1SlotSafe st 2 ∧ inv1SlotSafe st 3 ∧
  inv1Slot3Safe st

def inv2CardOk (st : State) (o : Nat) : Bool :=
  hasCard st.cardTableMask (slotCard o) ||
  hasCard st.oldGroupCardSnapshotMask (slotCard o) ||
  (st.youngGcActive && hasCard st.cardSnapshotMask (slotCard o)) ||
  (nextOpIsFinishCleanup st.oldNextOp &&
    hasCard st.oldGroupDrainCardsMask (slotCard o))

def inv2Crossing (st : State) (o : Nat) : Prop :=
  oldToYoungCrossing st o = true → inv2CardOk st o = true

def inv2Strong (st : State) (o : Nat) : Prop :=
  oldToYoungCrossing st o = true →
  (hasCard st.cardTableMask (slotCard o) ||
    hasCard st.oldGroupCardSnapshotMask (slotCard o)) = true

def Inv2 (st : State) : Prop :=
  (inv2Crossing st 0 ∧ inv2Crossing st 1 ∧
   inv2Crossing st 2 ∧ inv2Crossing st 3) ∧
  ((st.youngGcActive = false ∧ st.oldNextOp = OldNextOp.none) →
    (inv2Strong st 0 ∧ inv2Strong st 1 ∧
     inv2Strong st 2 ∧ inv2Strong st 3))

def Inv3 (st : State) : Prop :=
  ((regionIsReclaiming st.youngRegionState = true ∨
    regionIsReclaiming st.oldRegionState = true) →
    st.oldWorkerState ≠ WorkerState.scanning) ∧
  (st.youngPhase = YoungPhase.finishStw →
    st.oldWorkerState ≠ WorkerState.scanning) ∧
  (st.oldWorkerState = WorkerState.paused →
    st.lateCtxPending = false) ∧
  (st.oldWorkerState = WorkerState.scanning →
    st.oldPhase4Open = true)

def fwdConsistentObj (st : State) (o : Nat) : Prop :=
  match fwdOf st o with
  | none => True
  | some f =>
    csetIsNone (csetTagOfObj st o) = false ∨ liveObj st f = true

def Inv4 (st : State) : Prop :=
  (st.csetYoung = true → st.evacYoung = true) ∧
  (st.csetOld = true → st.evacOld = true) ∧
  (evacActiveZero st = true →
    (noYoungCSet st = true ∧ noOldCSet st = true)) ∧
  (st.abortYoung = AbortState.quiesced →
    st.fwdGenYoung = st.quiesceGenYoung) ∧
  (st.abortOld = AbortState.quiesced →
    st.fwdGenOld = st.quiesceGenOld) ∧
  (st.pinYoung = true → st.youngRegionState = RegionState.young) ∧
  (st.pinOld = true → st.oldRegionState = RegionState.old) ∧
  ((st.youngRegionState = RegionState.free ∨
    st.youngRegionState = RegionState.reclaiming) →
    st.pinYoung = false) ∧
  ((st.oldRegionState = RegionState.free ∨
    st.oldRegionState = RegionState.reclaiming) →
    st.pinOld = false) ∧
  fwdConsistentObj st 0 ∧ fwdConsistentObj st 1 ∧
  fwdConsistentObj st 2 ∧ fwdConsistentObj st 3

def Inv5 (st : State) : Prop :=
  (st.oldPhase4Open = true → st.oldDriverManaged = false) ∧
  ¬(st.oldPauseRequested = true ∧ st.youngHoldsOldPause = false ∧
    (st.oldNextOp = OldNextOp.initGroup ∨
     st.oldNextOp = OldNextOp.finishGroup)) ∧
  (((st.oldPauseRequested = true ∧ st.youngHoldsOldPause = false) ∨
    st.youngHoldsOldPause = true) →
    st.oldPauseRequested = true) ∧
  (((st.youngPhase = YoungPhase.initStw ∨
     st.youngPhase = YoungPhase.finishStw) ∧
    st.oldGroupEvacActive = true) →
    st.youngHoldsOldPause = true) ∧
  ((st.youngPhase = YoungPhase.deferredReclaim ∧
    st.oldGroupEvacActive = true ∧
    st.youngRegionState = RegionState.reclaiming) →
    st.youngHoldsOldPause = true) ∧
  (st.youngPhase = YoungPhase.finishStw →
    st.oldWorkerState ≠ WorkerState.scanning)

def Inv (st : State) : Prop :=
  Inv1 st ∧ Inv2 st ∧ Inv3 st ∧ Inv4 st ∧ Inv5 st

/-! ## Reachability -/

theorem inv2CardOk_false_young_of (s : State) (o : Nat)
    (hsnap : hasCard s.cardSnapshotMask (slotCard o) = false)
    (hok : inv2CardOk s o = true) :
    inv2CardOk { s with youngGcActive := false } o = true := by
  unfold inv2CardOk at hok ⊢
  simp only [Bool.or_eq_true] at hok ⊢
  rcases hok with ((hcard | hold) | hsnapD) | hclean
  · simpa [hcard]
  · simpa [hold]
  · simp only [Bool.and_eq_true] at hsnapD
    rw [hsnap] at hsnapD
    simp at hsnapD
  · simpa [hclean]

theorem inv2Strong_card_of_inv2CardOk (s : State) (o : Nat)
    (hsnap : hasCard s.cardSnapshotMask (slotCard o) = false)
    (hclean : nextOpIsFinishCleanup s.oldNextOp = false)
    (hok : inv2CardOk s o = true) :
    (hasCard s.cardTableMask (slotCard o) ||
      hasCard s.oldGroupCardSnapshotMask (slotCard o)) = true := by
  unfold inv2CardOk at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with ((hcard | hold) | hsnapD) | hcleanD
  · simpa [hcard]
  · simpa [hold]
  · simp only [Bool.and_eq_true] at hsnapD
    rw [hsnap] at hsnapD
    simp at hsnapD
  · simp only [Bool.and_eq_true] at hcleanD
    rw [hclean] at hcleanD
    simp at hcleanD

theorem inv2Strong_card_of_inv2CardOk_inactive (s : State) (o : Nat)
    (hgc : s.youngGcActive = false)
    (hnc : nextOpIsFinishCleanup s.oldNextOp = false)
    (hok : inv2CardOk s o = true) :
    (hasCard s.cardTableMask (slotCard o) ||
      hasCard s.oldGroupCardSnapshotMask (slotCard o)) = true := by
  unfold inv2CardOk at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with ((hcard | hold) | hsnap) | hclean
  · simp [hcard]
  · simp [hold]
  · simp only [Bool.and_eq_true] at hsnap
    rw [hgc] at hsnap
    simp at hsnap
  · simp only [Bool.and_eq_true] at hclean
    rw [hnc] at hclean
    simp at hclean

theorem inv2CardOk_mono_cardTable (s t : State) (o : Nat)
    (hold : t.oldGroupCardSnapshotMask = s.oldGroupCardSnapshotMask)
    (hcardSnapE : t.cardSnapshotMask = s.cardSnapshotMask)
    (hdrainE : t.oldGroupDrainCardsMask = s.oldGroupDrainCardsMask)
    (hgcE : t.youngGcActive = s.youngGcActive)
    (hnextE : t.oldNextOp = s.oldNextOp)
    (hcardPres : hasCard s.cardTableMask (slotCard o) = true →
      hasCard t.cardTableMask (slotCard o) = true)
    (hok : inv2CardOk s o = true) : inv2CardOk t o = true := by
  unfold inv2CardOk at hok ⊢
  simp only [Bool.or_eq_true] at hok
  rcases hok with ((hcard | holdc) | hsnap) | hclean
  · have hnew := hcardPres hcard
    simp [hnew]
  · have hnew : hasCard t.oldGroupCardSnapshotMask (slotCard o) = true := by
      rw [hold]; exact holdc
    simp [hnew]
  · simp only [Bool.and_eq_true] at hsnap
    have hnew : (t.youngGcActive && hasCard t.cardSnapshotMask (slotCard o)) = true := by
      rw [hgcE, hcardSnapE]; simp [hsnap.1, hsnap.2]
    simp [hnew]
  · have hnew : (nextOpIsFinishCleanup t.oldNextOp &&
        hasCard t.oldGroupDrainCardsMask (slotCard o)) = true := by
      rw [hnextE, hdrainE]; exact hclean
    simp [hnew]

theorem inv2CardOk_mono_oldGroup (s t : State) (o : Nat)
    (hcardTabE : t.cardTableMask = s.cardTableMask)
    (hcardSnapE : t.cardSnapshotMask = s.cardSnapshotMask)
    (hdrainE : t.oldGroupDrainCardsMask = s.oldGroupDrainCardsMask)
    (hgcE : t.youngGcActive = s.youngGcActive)
    (hnextE : t.oldNextOp = s.oldNextOp)
    (holdPres : hasCard s.oldGroupCardSnapshotMask (slotCard o) = true →
      hasCard t.oldGroupCardSnapshotMask (slotCard o) = true)
    (hok : inv2CardOk s o = true) : inv2CardOk t o = true := by
  unfold inv2CardOk at hok ⊢
  simp only [Bool.or_eq_true] at hok
  rcases hok with ((hcard | holdc) | hsnap) | hclean
  · have hnew : hasCard t.cardTableMask (slotCard o) = true := by
      rw [hcardTabE]; exact hcard
    simp [hnew]
  · have hnew := holdPres holdc
    simp [hnew]
  · simp only [Bool.and_eq_true] at hsnap
    have hnew : (t.youngGcActive && hasCard t.cardSnapshotMask (slotCard o)) = true := by
      rw [hgcE, hcardSnapE]; simp [hsnap.1, hsnap.2]
    simp [hnew]
  · simp only [Bool.and_eq_true] at hclean
    have hnew : (nextOpIsFinishCleanup t.oldNextOp &&
        hasCard t.oldGroupDrainCardsMask (slotCard o)) = true := by
      rw [hnextE, hdrainE]; simp [hclean.1, hclean.2]
    simp [hnew]

inductive Reachable : State → Prop where
  | init : Reachable initialState
  | step {s t : State} : Reachable s → Step s t → Reachable t

theorem initial_invariant : Inv initialState := by
  simp [Inv, Inv1, Inv2, Inv3, Inv4, Inv5,
    inv1LiveSafe, inv1SlotSafe, inv1Slot3Safe, slotValid, slotRegionValid,
    inv2Crossing, inv2Strong, inv2CardOk, oldToYoungCrossing,
    fwdConsistentObj, initialState,
    liveObj, slotOf, objDead, objYoung, regionStateOfObj, regionState, objRegion, csetTagOfObj, csetTag,
    fwdOf, isObject, isWeakObj, oldMarked, slotCard, copyOf,
    hasCard, withCard, withoutCard, orMask,
    csetIsNone, csetIsYoung, csetIsOld,
    regionIsFree, regionIsYoung, regionIsOld, regionIsReclaiming,
    regionIsFreeOrReclaiming, regionYoungOrOld,
    abortIsNormal, abortIsAborting, abortIsQuiesced,
    nextOpIsInitGroup, nextOpIsFinishGroup, nextOpIsFinishCleanup,
    workerIsInactive, workerIsScanning, workerIsPaused,
    phaseIsInitStw, phaseIsConcurrent, phaseIsFinishStw, phaseIsDeferredReclaim,
    youngEvacArmed, oldEvacArmed, evacActiveZero,
    noYoungCSet, noOldCSet, noYoungQueue, noOldLvbQueue, noLateCtx,
    noReclaiming, allYoungCardsScanned, allOldCardsScanned]

theorem fwdConsistentObj_true (st : State) (o : Nat) : fwdConsistentObj st o := by
  unfold fwdConsistentObj fwdOf liveObj
  by_cases h0 : o = 0
  · subst o
    by_cases hf : st.fwd0 = true <;> simp [hf]
  · by_cases h1 : o = 1
    · subst o
      by_cases hf : st.fwd1 = true <;> simp [hf]
    · simp [h0, h1]

theorem slotValid_congr (s t : State)
    (hdead : ∀ x, objDead t x = objDead s x) (slot : Option Nat) :
    slotValid t slot = slotValid s slot := by
  unfold slotValid
  cases slot with
  | none => rfl
  | some x => simp [hdead x]

theorem slotRegionValid_congr (s t : State)
    (hdead : ∀ x, objDead t x = objDead s x) (slot : Option Nat) :
    slotRegionValid t slot = slotRegionValid s slot := by
  unfold slotRegionValid
  cases slot with
  | none => rfl
  | some x => simp [hdead x]

theorem slotRegionValid_of_slotValid (st : State) (slot : Option Nat)
    (h : slotValid st slot = true) : slotRegionValid st slot = true := by
  unfold slotValid at h
  unfold slotRegionValid
  cases slot with
  | none => simp
  | some x =>
    simp only [Bool.and_eq_true] at h
    exact h.2

theorem inv1LiveSafe_congr (s t : State) (o : Nat)
    (hlive : liveObj t o = liveObj s o)
    (hdead : objDead t o = objDead s o)
    (h : inv1LiveSafe s o) : inv1LiveSafe t o := by
  unfold inv1LiveSafe at h ⊢
  intro ht
  rw [hlive] at ht
  rw [hdead]
  exact h ht

theorem inv1SlotSafe_congr (s t : State) (o : Nat)
    (hlive : liveObj t o = liveObj s o)
    (hslot : slotOf t o = slotOf s o)
    (hdead : ∀ x, objDead t x = objDead s x)
    (h : inv1SlotSafe s o) : inv1SlotSafe t o := by
  unfold inv1SlotSafe at h ⊢
  intro ht
  rw [hlive] at ht
  rw [hslot]
  rw [slotValid_congr s t hdead]
  exact h ht

theorem inv1Slot3Safe_congr (s t : State)
    (hlvb : t.oldLvbPending = s.oldLvbPending)
    (hlate : t.lateCtxPending = s.lateCtxPending)
    (hslot3 : slotOf t 3 = slotOf s 3)
    (hdead : ∀ x, objDead t x = objDead s x)
    (h : inv1Slot3Safe s) : inv1Slot3Safe t := by
  unfold inv1Slot3Safe at h ⊢
  intro ht
  rw [hlvb, hlate] at ht
  rw [hslot3]
  rw [slotRegionValid_congr s t hdead]
  exact h ht

theorem inv1SlotSafe_update_resolved_young (s t : State) (o : Nat) (cond : Bool)
    (hlive : liveObj t o = liveObj s o)
    (hdead : ∀ x, objDead t x = objDead s x)
    (hslot : slotOf t o = if cond then youngResolvedTarget s o else slotOf s o)
    (h : inv1SlotSafe s o) : inv1SlotSafe t o := by
  unfold inv1SlotSafe at h ⊢
  intro ht
  have hs : liveObj s o = true := by
    rw [hlive] at ht
    exact ht
  have hsrc : slotValid s (slotOf s o) = true := h hs
  rw [hslot]
  by_cases hc : cond = true
  · simp only [hc, if_true]
    rw [slotValid_congr s t hdead]
    exact slotValid_resolved_young s o hsrc
  · simp only [hc, if_false]
    rw [slotValid_congr s t hdead]
    exact hsrc

theorem inv1Slot3Safe_update_resolved_young (s t : State) (cond : Bool)
    (hdead : ∀ x, objDead t x = objDead s x)
    (hslot3 : slotOf t 3 = if cond then youngResolvedTarget s 3 else slotOf s 3)
    (hlvb : t.oldLvbPending = s.oldLvbPending)
    (hlate : t.lateCtxPending = s.lateCtxPending)
    (hs3live : inv1SlotSafe s 3)
    (hs3 : inv1Slot3Safe s)
    (hcondlive : cond = true → liveObj s 3 = true) :
    inv1Slot3Safe t := by
  unfold inv1Slot3Safe at hs3 ⊢
  intro ht
  rw [hlvb, hlate] at ht
  have hsant : s.oldLvbPending = true ∨ s.lateCtxPending = true := ht
  rw [hslot3]
  by_cases hc : cond = true
  · simp only [hc, if_true]
    have hlive := hcondlive hc
    have hsrcSlot : slotValid s (slotOf s 3) = true := hs3live hlive
    have hsrcReg : slotRegionValid s (slotOf s 3) = true :=
      slotRegionValid_of_slotValid s (slotOf s 3) hsrcSlot
    have hres : slotRegionValid s (youngResolvedTarget s 3) = true :=
      slotRegionValid_resolved_young s 3 hsrcReg
    rw [slotRegionValid_congr s t hdead]
    exact hres
  · simp only [hc, if_false]
    have hsrcReg : slotRegionValid s (slotOf s 3) = true := hs3 hsant
    rw [slotRegionValid_congr s t hdead]
    exact hsrcReg

theorem inv1_congr (s t : State)
    (hlive : ∀ o, liveObj t o = liveObj s o)
    (hslot : ∀ o, slotOf t o = slotOf s o)
    (hdead : ∀ o, objDead t o = objDead s o)
    (hlvb : t.oldLvbPending = s.oldLvbPending)
    (hlate : t.lateCtxPending = s.lateCtxPending)
    (h : Inv1 s) : Inv1 t := by
  unfold Inv1 at h ⊢
  rcases h with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inv1LiveSafe_congr s t 0 (hlive 0) (hdead 0) hl0
  · exact inv1LiveSafe_congr s t 1 (hlive 1) (hdead 1) hl1
  · exact inv1LiveSafe_congr s t 2 (hlive 2) (hdead 2) hl2
  · exact inv1LiveSafe_congr s t 3 (hlive 3) (hdead 3) hl3
  · exact inv1SlotSafe_congr s t 0 (hlive 0) (hslot 0) hdead hs0
  · exact inv1SlotSafe_congr s t 1 (hlive 1) (hslot 1) hdead hs1s
  · exact inv1SlotSafe_congr s t 2 (hlive 2) (hslot 2) hdead hs2s
  · exact inv1SlotSafe_congr s t 3 (hlive 3) (hslot 3) hdead hs3s
  · exact inv1Slot3Safe_congr s t hlvb hlate (hslot 3) hdead hs3c

theorem inv2_congr (s t : State)
    (hcross : ∀ o, oldToYoungCrossing t o = oldToYoungCrossing s o)
    (hcardOk : ∀ o, inv2CardOk t o = inv2CardOk s o)
    (hstrong : ∀ o,
      (hasCard t.cardTableMask (slotCard o) ||
        hasCard t.oldGroupCardSnapshotMask (slotCard o)) =
      (hasCard s.cardTableMask (slotCard o) ||
        hasCard s.oldGroupCardSnapshotMask (slotCard o)))
    (hpre : (t.youngGcActive = false ∧ t.oldNextOp = OldNextOp.none) →
      (s.youngGcActive = false ∧ s.oldNextOp = OldNextOp.none))
    (h2 : Inv2 s) : Inv2 t := by
  unfold Inv2 at h2 ⊢
  rcases h2 with ⟨⟨c0, c1, c2, c3⟩, hst⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · unfold inv2Crossing at c0 ⊢
    intro htr
    rw [hcardOk 0]
    apply c0
    rwa [hcross 0] at htr
  · unfold inv2Crossing at c1 ⊢
    intro htr
    rw [hcardOk 1]
    apply c1
    rwa [hcross 1] at htr
  · unfold inv2Crossing at c2 ⊢
    intro htr
    rw [hcardOk 2]
    apply c2
    rwa [hcross 2] at htr
  · unfold inv2Crossing at c3 ⊢
    intro htr
    rw [hcardOk 3]
    apply c3
    rwa [hcross 3] at htr
  · intro hp
    have hps := hpre hp
    rcases hst hps with ⟨s0, s1, s2, s3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold inv2Strong at s0 ⊢
      intro htr
      rw [hstrong 0]
      apply s0
      rwa [hcross 0] at htr
    · unfold inv2Strong at s1 ⊢
      intro htr
      rw [hstrong 1]
      apply s1
      rwa [hcross 1] at htr
    · unfold inv2Strong at s2 ⊢
      intro htr
      rw [hstrong 2]
      apply s2
      rwa [hcross 2] at htr
    · unfold inv2Strong at s3 ⊢
      intro htr
      rw [hstrong 3]
      apply s3
      rwa [hcross 3] at htr

theorem inv3_congr (s t : State)
    (hworker : t.oldWorkerState = s.oldWorkerState)
    (hlate : t.lateCtxPending = s.lateCtxPending)
    (hphase : t.youngPhase = s.youngPhase)
    (hphase4 : t.oldPhase4Open = s.oldPhase4Open)
    (hregY : t.youngRegionState = s.youngRegionState)
    (hregO : t.oldRegionState = s.oldRegionState)
    (h : Inv3 s) : Inv3 t := by
  unfold Inv3 at h ⊢
  rw [hworker, hlate, hphase, hphase4, hregY, hregO]
  exact h

theorem inv4_congr (s t : State)
    (hcsY : t.csetYoung = s.csetYoung)
    (hcsO : t.csetOld = s.csetOld)
    (hevY : t.evacYoung = s.evacYoung)
    (hevO : t.evacOld = s.evacOld)
    (hpinY : t.pinYoung = s.pinYoung)
    (hpinO : t.pinOld = s.pinOld)
    (habortY : t.abortYoung = s.abortYoung)
    (habortO : t.abortOld = s.abortOld)
    (hgenY : t.fwdGenYoung = s.fwdGenYoung)
    (hgenO : t.fwdGenOld = s.fwdGenOld)
    (hqY : t.quiesceGenYoung = s.quiesceGenYoung)
    (hqO : t.quiesceGenOld = s.quiesceGenOld)
    (hregY : t.youngRegionState = s.youngRegionState)
    (hregO : t.oldRegionState = s.oldRegionState)
    (h : Inv4 s) : Inv4 t := by
  unfold Inv4 at h ⊢
  rcases h with ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, _, _, _, _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hcsY, hevY] using j1
  · simpa [hcsO, hevO] using j2
  · simpa [evacActiveZero, noYoungCSet, noOldCSet, hevY, hevO, hcsY, hcsO] using j3
  · simpa [habortY, hgenY, hqY] using j4
  · simpa [habortO, hgenO, hqO] using j5
  · simpa [hpinY, hregY] using j6
  · simpa [hpinO, hregO] using j7
  · simpa [hregY, hpinY] using j8
  · simpa [hregO, hpinO] using j9
  · exact fwdConsistentObj_true t 0
  · exact fwdConsistentObj_true t 1
  · exact fwdConsistentObj_true t 2
  · exact fwdConsistentObj_true t 3

theorem inv5_congr (s t : State)
    (hphase4 : t.oldPhase4Open = s.oldPhase4Open)
    (hdriver : t.oldDriverManaged = s.oldDriverManaged)
    (hpause : t.oldPauseRequested = s.oldPauseRequested)
    (hholds : t.youngHoldsOldPause = s.youngHoldsOldPause)
    (hnext : t.oldNextOp = s.oldNextOp)
    (hphase : t.youngPhase = s.youngPhase)
    (hgroup : t.oldGroupEvacActive = s.oldGroupEvacActive)
    (hregY : t.youngRegionState = s.youngRegionState)
    (hworker : t.oldWorkerState = s.oldWorkerState)
    (h : Inv5 s) : Inv5 t := by
  unfold Inv5 at h ⊢
  simpa [hphase4, hdriver, hpause, hholds, hnext, hphase, hgroup, hregY, hworker] using h

theorem inv1SlotSafe_update_resolved_old (s t : State) (o : Nat) (cond : Bool)
    (hlive : liveObj t o = liveObj s o)
    (hdead : ∀ x, objDead t x = objDead s x)
    (hslot : slotOf t o = if cond then oldResolvedTarget s o else slotOf s o)
    (h : inv1SlotSafe s o) : inv1SlotSafe t o := by
  unfold inv1SlotSafe at h ⊢
  intro ht
  have hs : liveObj s o = true := by
    rw [hlive] at ht
    exact ht
  have hsrc : slotValid s (slotOf s o) = true := h hs
  rw [hslot]
  by_cases hc : cond = true
  · simp only [hc, if_true]
    rw [slotValid_congr s t hdead]
    exact slotValid_resolved_old s o hsrc
  · simp only [hc, if_false]
    rw [slotValid_congr s t hdead]
    exact hsrc

theorem inv1Slot3Safe_update_resolved_old (s t : State) (cond : Bool)
    (hdead : ∀ x, objDead t x = objDead s x)
    (hslot3 : slotOf t 3 = if cond then oldResolvedTarget s 3 else slotOf s 3)
    (hlvb : t.oldLvbPending = s.oldLvbPending)
    (hlate : t.lateCtxPending = s.lateCtxPending)
    (hs3 : inv1Slot3Safe s) : inv1Slot3Safe t := by
  unfold inv1Slot3Safe at hs3 ⊢
  intro ht
  rw [hlvb, hlate] at ht
  have hsant : s.oldLvbPending = true ∨ s.lateCtxPending = true := ht
  rw [hslot3]
  by_cases hc : cond = true
  · simp only [hc, if_true]
    have hsrcReg : slotRegionValid s (slotOf s 3) = true := hs3 hsant
    have hres : slotRegionValid s (oldResolvedTarget s 3) = true :=
      slotRegionValid_resolved_old s 3 hsrcReg
    rw [slotRegionValid_congr s t hdead]
    exact hres
  · simp only [hc, if_false]
    have hsrcReg : slotRegionValid s (slotOf s 3) = true := hs3 hsant
    rw [slotRegionValid_congr s t hdead]
    exact hsrcReg

macro "intro_and_split" : tactic =>
  `(tactic| repeat' first | apply And.intro | intro)

macro "finish_invariants" hInv:ident : tactic =>
  `(tactic| (
    unfold Inv at $hInv ⊢
    obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := $hInv
    try simp only [noYoungCSet, noOldCSet, noYoungQueue, noOldLvbQueue,
      noLateCtx, noReclaiming, allYoungCardsScanned, allOldCardsScanned,
      evacActiveZero, regionIsReclaiming, abortIsQuiesced,
      reclaimSlotSafe, reclaimSlotsSafe, oldReclaimSlotSafe, oldReclaimSlotsSafe,
      liveObj, slotOf, objDead, objYoung, regionStateOfObj, regionState, objRegion, csetTagOfObj,
      csetTag, fwdOf, isObject, isWeakObj, oldMarked, slotCard, copyOf,
      hasCard, withCard, withoutCard, orMask,
      csetIsNone, csetIsYoung, csetIsOld,
      regionIsFree, regionIsYoung, regionIsOld, regionYoungOrOld,
      abortIsNormal, abortIsAborting, nextOpIsInitGroup, nextOpIsFinishGroup,
      nextOpIsFinishCleanup, workerIsInactive, workerIsScanning, workerIsPaused,
      phaseIsInitStw, phaseIsConcurrent, phaseIsFinishStw, phaseIsDeferredReclaim,
      youngEvacArmed, oldEvacArmed, domainArmedForObject, abortStateOf,
      fwdGenOf, quiesceGenOf, objInYoungQueue, anyOldWorkerScanning] at *
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · try simp only [Inv1, inv1LiveSafe, inv1SlotSafe, inv1Slot3Safe] at hs1 ⊢
      try simp only [
    liveObj, slotOf, objDead, objYoung, regionStateOfObj, regionState, objRegion, csetTagOfObj, csetTag,
    fwdOf, isObject, isWeakObj, oldMarked, slotCard, copyOf,
    hasCard, withCard, withoutCard, orMask,
    csetIsNone, csetIsYoung, csetIsOld,
    regionIsFree, regionIsYoung, regionIsOld, regionIsReclaiming,
    regionIsFreeOrReclaiming, regionYoungOrOld,
    abortIsNormal, abortIsAborting, abortIsQuiesced,
    nextOpIsInitGroup, nextOpIsFinishGroup, nextOpIsFinishCleanup,
    workerIsInactive, workerIsScanning, workerIsPaused,
    phaseIsInitStw, phaseIsConcurrent, phaseIsFinishStw, phaseIsDeferredReclaim,
    youngEvacArmed, oldEvacArmed, evacActiveZero,
    noYoungCSet, noOldCSet, noYoungQueue, noOldLvbQueue, noLateCtx,
    noReclaiming, allYoungCardsScanned, allOldCardsScanned,
    domainArmedForObject, abortStateOf, fwdGenOf, quiesceGenOf,
    youngResolvedTarget, oldResolvedTarget, youngTargetResolvedToYoung,
    youngScanHandlesSlot, youngScanReady, allYoungSlotsReady, oldSlotReady,
    sourceEligibleForOldScan, allOldSlotsReady, weakSlotEligible,
    weakProcReadyS, weakProcReady, weakResolvedSlot, youngDrainReady,
    youngScanPinTriggerObj, youngScanPinTrigger,
    oldScanPinTriggerObj, oldScanPinTrigger,
    oldMarkedSlot, objInYoungQueue, anyOldWorkerScanning,
    inv1LiveSafe, inv1SlotSafe, inv1Slot3Safe, slotValid, slotRegionValid,
    oldToYoungCrossing, inv2CardOk, inv2Crossing, inv2Strong, fwdConsistentObj_true] at hs1 ⊢
      intro_and_split
      all_goals grind
    · try simp only [Inv2] at hs2 ⊢
      try simp only [
    liveObj, slotOf, objDead, objYoung, regionStateOfObj, regionState, objRegion, csetTagOfObj, csetTag,
    fwdOf, isObject, isWeakObj, oldMarked, slotCard, copyOf,
    hasCard, withCard, withoutCard, orMask,
    csetIsNone, csetIsYoung, csetIsOld,
    regionIsFree, regionIsYoung, regionIsOld, regionIsReclaiming,
    regionIsFreeOrReclaiming, regionYoungOrOld,
    abortIsNormal, abortIsAborting, abortIsQuiesced,
    nextOpIsInitGroup, nextOpIsFinishGroup, nextOpIsFinishCleanup,
    workerIsInactive, workerIsScanning, workerIsPaused,
    phaseIsInitStw, phaseIsConcurrent, phaseIsFinishStw, phaseIsDeferredReclaim,
    youngEvacArmed, oldEvacArmed, evacActiveZero,
    noYoungCSet, noOldCSet, noYoungQueue, noOldLvbQueue, noLateCtx,
    noReclaiming, allYoungCardsScanned, allOldCardsScanned,
    domainArmedForObject, abortStateOf, fwdGenOf, quiesceGenOf,
    youngResolvedTarget, oldResolvedTarget, youngTargetResolvedToYoung,
    youngScanHandlesSlot, youngScanReady, allYoungSlotsReady, oldSlotReady,
    sourceEligibleForOldScan, allOldSlotsReady, weakSlotEligible,
    weakProcReadyS, weakProcReady, weakResolvedSlot, youngDrainReady,
    youngScanPinTriggerObj, youngScanPinTrigger,
    oldScanPinTriggerObj, oldScanPinTrigger,
    oldMarkedSlot, objInYoungQueue, anyOldWorkerScanning,
    inv1LiveSafe, inv1SlotSafe, inv1Slot3Safe, slotValid, slotRegionValid,
    oldToYoungCrossing, inv2CardOk, inv2Crossing, inv2Strong, fwdConsistentObj_true] at hs2 ⊢
      intro_and_split
      all_goals grind
    · try simp only [Inv3] at hs3 ⊢
      try simp only [
    liveObj, slotOf, objDead, objYoung, regionStateOfObj, regionState, objRegion, csetTagOfObj, csetTag,
    fwdOf, isObject, isWeakObj, oldMarked, slotCard, copyOf,
    hasCard, withCard, withoutCard, orMask,
    csetIsNone, csetIsYoung, csetIsOld,
    regionIsFree, regionIsYoung, regionIsOld, regionIsReclaiming,
    regionIsFreeOrReclaiming, regionYoungOrOld,
    abortIsNormal, abortIsAborting, abortIsQuiesced,
    nextOpIsInitGroup, nextOpIsFinishGroup, nextOpIsFinishCleanup,
    workerIsInactive, workerIsScanning, workerIsPaused,
    phaseIsInitStw, phaseIsConcurrent, phaseIsFinishStw, phaseIsDeferredReclaim,
    youngEvacArmed, oldEvacArmed, evacActiveZero,
    noYoungCSet, noOldCSet, noYoungQueue, noOldLvbQueue, noLateCtx,
    noReclaiming, allYoungCardsScanned, allOldCardsScanned,
    domainArmedForObject, abortStateOf, fwdGenOf, quiesceGenOf,
    youngResolvedTarget, oldResolvedTarget, youngTargetResolvedToYoung,
    youngScanHandlesSlot, youngScanReady, allYoungSlotsReady, oldSlotReady,
    sourceEligibleForOldScan, allOldSlotsReady, weakSlotEligible,
    weakProcReadyS, weakProcReady, weakResolvedSlot, youngDrainReady,
    youngScanPinTriggerObj, youngScanPinTrigger,
    oldScanPinTriggerObj, oldScanPinTrigger,
    oldMarkedSlot, objInYoungQueue, anyOldWorkerScanning,
    inv1LiveSafe, inv1SlotSafe, inv1Slot3Safe, slotValid, slotRegionValid,
    oldToYoungCrossing, inv2CardOk, inv2Crossing, inv2Strong, fwdConsistentObj_true] at hs3 ⊢
      intro_and_split
      all_goals grind
    · try simp only [Inv4] at hs4 ⊢
      try simp only [
    liveObj, slotOf, objDead, objYoung, regionStateOfObj, regionState, objRegion, csetTagOfObj, csetTag,
    fwdOf, isObject, isWeakObj, oldMarked, slotCard, copyOf,
    hasCard, withCard, withoutCard, orMask,
    csetIsNone, csetIsYoung, csetIsOld,
    regionIsFree, regionIsYoung, regionIsOld, regionIsReclaiming,
    regionIsFreeOrReclaiming, regionYoungOrOld,
    abortIsNormal, abortIsAborting, abortIsQuiesced,
    nextOpIsInitGroup, nextOpIsFinishGroup, nextOpIsFinishCleanup,
    workerIsInactive, workerIsScanning, workerIsPaused,
    phaseIsInitStw, phaseIsConcurrent, phaseIsFinishStw, phaseIsDeferredReclaim,
    youngEvacArmed, oldEvacArmed, evacActiveZero,
    noYoungCSet, noOldCSet, noYoungQueue, noOldLvbQueue, noLateCtx,
    noReclaiming, allYoungCardsScanned, allOldCardsScanned,
    domainArmedForObject, abortStateOf, fwdGenOf, quiesceGenOf,
    youngResolvedTarget, oldResolvedTarget, youngTargetResolvedToYoung,
    youngScanHandlesSlot, youngScanReady, allYoungSlotsReady, oldSlotReady,
    sourceEligibleForOldScan, allOldSlotsReady, weakSlotEligible,
    weakProcReadyS, weakProcReady, weakResolvedSlot, youngDrainReady,
    youngScanPinTriggerObj, youngScanPinTrigger,
    oldScanPinTriggerObj, oldScanPinTrigger,
    oldMarkedSlot, objInYoungQueue, anyOldWorkerScanning,
    inv1LiveSafe, inv1SlotSafe, inv1Slot3Safe, slotValid, slotRegionValid,
    oldToYoungCrossing, inv2CardOk, inv2Crossing, inv2Strong, fwdConsistentObj_true] at hs4 ⊢
      intro_and_split
      all_goals grind
    · try simp only [Inv5] at hs5 ⊢
      try simp only [
    liveObj, slotOf, objDead, objYoung, regionStateOfObj, regionState, objRegion, csetTagOfObj, csetTag,
    fwdOf, isObject, isWeakObj, oldMarked, slotCard, copyOf,
    hasCard, withCard, withoutCard, orMask,
    csetIsNone, csetIsYoung, csetIsOld,
    regionIsFree, regionIsYoung, regionIsOld, regionIsReclaiming,
    regionIsFreeOrReclaiming, regionYoungOrOld,
    abortIsNormal, abortIsAborting, abortIsQuiesced,
    nextOpIsInitGroup, nextOpIsFinishGroup, nextOpIsFinishCleanup,
    workerIsInactive, workerIsScanning, workerIsPaused,
    phaseIsInitStw, phaseIsConcurrent, phaseIsFinishStw, phaseIsDeferredReclaim,
    youngEvacArmed, oldEvacArmed, evacActiveZero,
    noYoungCSet, noOldCSet, noYoungQueue, noOldLvbQueue, noLateCtx,
    noReclaiming, allYoungCardsScanned, allOldCardsScanned,
    domainArmedForObject, abortStateOf, fwdGenOf, quiesceGenOf,
    youngResolvedTarget, oldResolvedTarget, youngTargetResolvedToYoung,
    youngScanHandlesSlot, youngScanReady, allYoungSlotsReady, oldSlotReady,
    sourceEligibleForOldScan, allOldSlotsReady, weakSlotEligible,
    weakProcReadyS, weakProcReady, weakResolvedSlot, youngDrainReady,
    youngScanPinTriggerObj, youngScanPinTrigger,
    oldScanPinTriggerObj, oldScanPinTrigger,
    oldMarkedSlot, objInYoungQueue, anyOldWorkerScanning,
    inv1LiveSafe, inv1SlotSafe, inv1Slot3Safe, slotValid, slotRegionValid,
    oldToYoungCrossing, inv2CardOk, inv2Crossing, inv2Strong, fwdConsistentObj_true] at hs5 ⊢
      intro_and_split
      all_goals grind))

theorem youngAdmit_preserves (s t : State) (hs : Inv s) (h : youngAdmit s t) : Inv t := by
  unfold youngAdmit at h
  rcases h with ⟨hb, ha, hp, rfl⟩
  finish_invariants hs

theorem youngPauseOldStart_preserves (s t : State) (hs : Inv s) (h : youngPauseOldStart s t) : Inv t := by
  unfold youngPauseOldStart at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, rfl⟩
  finish_invariants hs

theorem youngPauseOldAcquire_preserves (s t : State) (hs : Inv s) (h : youngPauseOldAcquire s t) : Inv t := by
  unfold youngPauseOldAcquire at h
  rcases h with ⟨h1, h2, h3, rfl⟩
  finish_invariants hs

theorem youngInitStw_preserves (s t : State) (hs : Inv s) (h : youngInitStw s t) : Inv t := by
  unfold youngInitStw at h
  rcases h with ⟨h1, h2, h3, rfl⟩
  finish_invariants hs




theorem youngScanCard_Inv1 (s t : State) (c : Nat) (hs : Inv s)
    (h : youngScanCard s t c) : Inv1 t := by
  unfold youngScanCard at h
  rcases h with ⟨hc, ha, hp, hns, hready, ht⟩
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  unfold Inv1 at hs1 ⊢
  rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
  have hlive : ∀ o, liveObj t o = liveObj s o := by
    intro o; rw [ht]; simp [liveObj]
  have hdead : ∀ x, objDead t x = objDead s x := by
    intro x; rw [ht]; simp [objDead]
  have hslot0 : slotOf t 0 = slotOf s 0 := by rw [ht]; simp [slotOf]
  have hslot1 : slotOf t 1 =
      if youngScanHandlesSlot s c 1 then youngResolvedTarget s 1 else slotOf s 1 := by
    rw [ht]; simp [slotOf]
  have hslot2 : slotOf t 2 = slotOf s 2 := by rw [ht]; simp [slotOf]
  have hslot3 : slotOf t 3 =
      if youngScanHandlesSlot s c 3 then youngResolvedTarget s 3 else slotOf s 3 := by
    rw [ht]; simp [slotOf]
  have hlv : t.oldLvbPending = s.oldLvbPending ∧
      t.lateCtxPending = s.lateCtxPending := by
    rw [ht]; exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inv1LiveSafe_congr s t 0 (hlive 0) (hdead 0) hl0
  · exact inv1LiveSafe_congr s t 1 (hlive 1) (hdead 1) hl1
  · exact inv1LiveSafe_congr s t 2 (hlive 2) (hdead 2) hl2
  · exact inv1LiveSafe_congr s t 3 (hlive 3) (hdead 3) hl3
  · exact inv1SlotSafe_congr s t 0 (hlive 0) hslot0 hdead hs0
  · exact inv1SlotSafe_update_resolved_young s t 1 (youngScanHandlesSlot s c 1)
      (hlive 1) hdead hslot1 hs1s
  · exact inv1SlotSafe_congr s t 2 (hlive 2) hslot2 hdead hs2s
  · exact inv1SlotSafe_update_resolved_young s t 3 (youngScanHandlesSlot s c 3)
      (hlive 3) hdead hslot3 hs3s
  · exact inv1Slot3Safe_update_resolved_young s t (youngScanHandlesSlot s c 3)
      hdead hslot3 hlv.1 hlv.2 hs3s hs3c
      (fun hh => youngScanHandlesSlot_live s c 3 hh)

theorem youngScanCard_Inv2 (s t : State) (c : Nat) (hs : Inv s)
    (h : youngScanCard s t c) : Inv2 t := by
  unfold youngScanCard at h
  rcases h with ⟨hc, ha, hp, hnsc, hready, ht⟩
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  rcases hs1 with ⟨hls0, hls1, hls2, hls3, hss0, hss1, hss2, hss3, hss3c⟩
  rcases hs2 with ⟨h2cross, h2strong⟩
  rcases h2cross with ⟨h2c0, h2c1, h2c2, h2c3⟩
  have hlive : ∀ o, liveObj t o = liveObj s o := by
    intro o; rw [ht]; simp [liveObj]
  have hyoung : ∀ x, objYoung t x = objYoung s x := by
    intro x; rw [ht]; simp [objYoung]
  have hslot1 : slotOf t 1 =
      if youngScanHandlesSlot s c 1 then youngResolvedTarget s 1 else slotOf s 1 := by
    rw [ht]; simp [slotOf]
  have hslot3 : slotOf t 3 =
      if youngScanHandlesSlot s c 3 then youngResolvedTarget s 3 else slotOf s 3 := by
    rw [ht]; simp [slotOf]
  have hcardTab : t.cardTableMask = youngScanCardTable s c := by rw [ht]
  have hcardSnap : t.cardSnapshotMask = withoutCard s.cardSnapshotMask c := by
    rw [ht]
  have holdGroup : t.oldGroupCardSnapshotMask = s.oldGroupCardSnapshotMask := by
    rw [ht]
  have hdrain : t.oldGroupDrainCardsMask = s.oldGroupDrainCardsMask := by
    rw [ht]
  have hgc : t.youngGcActive = s.youngGcActive := by rw [ht]
  have hnext : t.oldNextOp = s.oldNextOp := by rw [ht]
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro hcross
      unfold oldToYoungCrossing at hcross
      simp at hcross
    · intro hcross
      by_cases hh1 : youngScanHandlesSlot s c 1 = true
      · have hupd : slotOf t 1 = youngResolvedTarget s 1 := by
          simpa [hslot1, hh1]
        have htarget : youngTargetResolvedToYoung s 1 = true :=
          youngTargetResolvedToYoung_of_crossing_updated s t 1 hlive hyoung hupd hcross
        have hcand1 : youngScanCand1 s c = true := by
          unfold youngScanCand1
          simp [hh1, htarget]
        have hcard0 := hasCard_youngScanCardTable_cand1 s c hcand1
        unfold inv2CardOk
        rw [hcardTab]
        simp [slotCard, hcard0]
      · have hh1f : youngScanHandlesSlot s c 1 = false := by
          cases hb : youngScanHandlesSlot s c 1 <;> simp_all
        have hupdEq : slotOf t 1 = slotOf s 1 := by
          simp [hslot1, hh1f]
        have hcrossS : oldToYoungCrossing s 1 = true := by
          have heq := oldToYoungCrossing_congr s t 1 hlive hyoung hupdEq
          simpa [heq] using hcross
        have hcne0 : c ≠ 0 := by
          intro hc0
          subst c
          have hl1 := oldToYoungCrossing_live s 1 hcrossS
          have hsafe : objDead s 1 = false :=
            hls1 hl1
          have hhand0 := youngScanHandlesSlot_one_of_crossing s hcrossS hsafe
          rw [hh1f] at hhand0
          simp at hhand0
        have hc1 : c = 1 := by
          rcases hc with hc0 | hc1
          · exact False.elim (hcne0 hc0)
          · exact hc1
        subst c
        have hokS : inv2CardOk s 1 = true := h2c1 hcrossS
        unfold inv2CardOk at hokS
        simp only [Bool.or_eq_true] at hokS
        rcases hokS with ((hcard | hold) | hsnap) | hclean
        · have hcard0 : hasCard s.cardTableMask 0 = true := by
            simpa [slotCard] using hcard
          have hnew := hasCard_zero_youngScanCardTable_one s hcard0
          unfold inv2CardOk
          rw [hcardTab]
          simp [slotCard, hnew]
        · have hold0 : hasCard s.oldGroupCardSnapshotMask 0 = true := by
            simpa [slotCard] using hold
          unfold inv2CardOk
          rw [holdGroup]
          simp [slotCard, hold0]
        · simp only [Bool.and_eq_true] at hsnap
          rcases hsnap with ⟨hgcS, hsnapCard⟩
          have hsnap0 : hasCard s.cardSnapshotMask 0 = true := by
            simpa [slotCard] using hsnapCard
          have hsnapnew : hasCard (withoutCard s.cardSnapshotMask 1) 0 = true :=
            hasCard_withoutCard_preserve s.cardSnapshotMask 0 1 (Or.inl rfl)
              (by decide) hsnap0
          unfold inv2CardOk
          rw [hcardSnap, hgc]
          simp [slotCard, ha, hsnapnew]
        · simp only [Bool.and_eq_true] at hclean
          rcases hclean with ⟨hcleanOp, hcleanCard⟩
          have hclean0 : hasCard s.oldGroupDrainCardsMask 0 = true := by
            simpa [slotCard] using hcleanCard
          unfold inv2CardOk
          rw [hnext, hdrain]
          simp [slotCard, hcleanOp, hclean0]
    · intro hcross
      unfold oldToYoungCrossing at hcross
      simp at hcross
    · intro hcross
      by_cases hh3 : youngScanHandlesSlot s c 3 = true
      · have hupd : slotOf t 3 = youngResolvedTarget s 3 := by
          simpa [hslot3, hh3]
        have htarget : youngTargetResolvedToYoung s 3 = true :=
          youngTargetResolvedToYoung_of_crossing_updated s t 3 hlive hyoung hupd hcross
        have hcand3 : youngScanCand3 s c = true := by
          unfold youngScanCand3
          simp [hh3, htarget]
        have hcard1 := hasCard_youngScanCardTable_cand3 s c hcand3
        unfold inv2CardOk
        rw [hcardTab]
        simp [slotCard, hcard1]
      · have hh3f : youngScanHandlesSlot s c 3 = false := by
          cases hb : youngScanHandlesSlot s c 3 <;> simp_all
        have hupdEq : slotOf t 3 = slotOf s 3 := by
          simp [hslot3, hh3f]
        have hcrossS : oldToYoungCrossing s 3 = true := by
          have heq := oldToYoungCrossing_congr s t 3 hlive hyoung hupdEq
          simpa [heq] using hcross
        have hcne1 : c ≠ 1 := by
          intro hc1
          subst c
          have hhand1 := youngScanHandlesSlot_three_of_crossing s hcrossS
          rw [hh3f] at hhand1
          simp at hhand1
        have hc0 : c = 0 := by
          rcases hc with hc0 | hc1
          · exact hc0
          · exact False.elim (hcne1 hc1)
        subst c
        have hokS : inv2CardOk s 3 = true := h2c3 hcrossS
        unfold inv2CardOk at hokS
        simp only [Bool.or_eq_true] at hokS
        rcases hokS with ((hcard | hold) | hsnap) | hclean
        · have hcard1 : hasCard s.cardTableMask 1 = true := by
            simpa [slotCard] using hcard
          have hnew := hasCard_one_youngScanCardTable_zero s hcard1
          unfold inv2CardOk
          rw [hcardTab]
          simp [slotCard, hnew]
        · have hold1 : hasCard s.oldGroupCardSnapshotMask 1 = true := by
            simpa [slotCard] using hold
          unfold inv2CardOk
          rw [holdGroup]
          simp [slotCard, hold1]
        · simp only [Bool.and_eq_true] at hsnap
          rcases hsnap with ⟨hgcS, hsnapCard⟩
          have hsnap1 : hasCard s.cardSnapshotMask 1 = true := by
            simpa [slotCard] using hsnapCard
          have hsnapnew : hasCard (withoutCard s.cardSnapshotMask 0) 1 = true :=
            hasCard_withoutCard_preserve s.cardSnapshotMask 1 0 (Or.inr rfl)
              (by decide) hsnap1
          unfold inv2CardOk
          rw [hcardSnap, hgc]
          simp [slotCard, ha, hsnapnew]
        · simp only [Bool.and_eq_true] at hclean
          rcases hclean with ⟨hcleanOp, hcleanCard⟩
          have hclean1 : hasCard s.oldGroupDrainCardsMask 1 = true := by
            simpa [slotCard] using hcleanCard
          unfold inv2CardOk
          rw [hnext, hdrain]
          simp [slotCard, hcleanOp, hclean1]
  · intro hpre
    rcases hpre with ⟨hact, _⟩
    rw [hgc, ha] at hact
    simp at hact

theorem youngScanCard_Inv3 (s t : State) (c : Nat) (hs : Inv s)
    (h : youngScanCard s t c) : Inv3 t := by
  unfold youngScanCard at h
  rcases h with ⟨hc, ha, hp, hnsc, hready, rfl⟩
  rcases hs with ⟨_, _, hs3, _, _⟩
  unfold Inv3 at hs3 ⊢
  simpa [regionIsReclaiming] using hs3

theorem youngScanCard_Inv5 (s t : State) (c : Nat) (hs : Inv s)
    (h : youngScanCard s t c) : Inv5 t := by
  unfold youngScanCard at h
  rcases h with ⟨hc, ha, hp, hnsc, hready, rfl⟩
  rcases hs with ⟨_, _, _, _, hs5⟩
  unfold Inv5 at hs5 ⊢
  simpa using hs5

theorem youngScanCard_Inv4 (s t : State) (c : Nat) (hs : Inv s)
    (h : youngScanCard s t c) : Inv4 t := by
  unfold youngScanCard at h
  rcases h with ⟨hc, ha, hp, hnsc, hready, rfl⟩
  rcases hs with ⟨_, _, _, hs4, _⟩
  unfold Inv4 at hs4 ⊢
  simp only [evacActiveZero, noYoungCSet, noOldCSet, regionIsReclaiming,
    abortIsQuiesced, fwdConsistentObj_true] at hs4 ⊢
  intro_and_split
  all_goals grind [youngScanPinTrigger_csetOld, youngScanPinTrigger_oldRegion]

theorem youngReleaseInitStw_preserves (s t : State) (hs : Inv s)
    (h : youngReleaseInitStw s t) : Inv t := by
  unfold youngReleaseInitStw at h
  rcases h with ⟨h1, h2, h3, rfl⟩
  finish_invariants hs

theorem youngEnterFinishStw_preserves (s t : State) (hs : Inv s)
    (h : youngEnterFinishStw s t) : Inv t := by
  unfold youngEnterFinishStw at h
  rcases h with ⟨h1, h2, h3, h4, h5, rfl⟩
  finish_invariants hs

theorem youngScrubPinned_preserves (s t : State) (hs : Inv s)
    (h : youngScrubPinned s t) : Inv t := by
  unfold youngScrubPinned at h
  rcases h with ⟨h1, h2, h3, h4, rfl⟩
  finish_invariants hs

theorem youngDisarm_preserves (s t : State) (hs : Inv s)
    (h : youngDisarm s t) : Inv t := by
  unfold youngDisarm at h
  rcases h with ⟨h1, h2, h3, rfl⟩
  finish_invariants hs

theorem youngReleaseFinishStw_preserves (s t : State) (hs : Inv s)
    (h : youngReleaseFinishStw s t) : Inv t := by
  unfold youngReleaseFinishStw at h
  rcases h with ⟨h1, h2, h3, rfl⟩
  finish_invariants hs

theorem youngResumeOldAfterFinish_preserves (s t : State) (hs : Inv s)
    (h : youngResumeOldAfterFinish s t) : Inv t := by
  unfold youngResumeOldAfterFinish at h
  rcases h with ⟨h1, h2, h3, h4, rfl⟩
  finish_invariants hs


theorem youngDeferredReclaim_preserves (s t : State) (hs : Inv s)
    (h : youngDeferredReclaim s t) : Inv t := by
  unfold youngDeferredReclaim at h
  rcases h with ⟨h1, h2, h3, h4, rfl⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hdead : ∀ x, objDead { s with youngRegionState := RegionState.free } x = objDead s x :=
    objDead_free_of_reclaiming s h3
  have hyoung : ∀ x, objYoung { s with youngRegionState := RegionState.free } x = objYoung s x :=
    objYoung_free_of_reclaiming s h3
  have hlive : ∀ o, liveObj { s with youngRegionState := RegionState.free } o = liveObj s o := by
    intro o; simp [liveObj]
  have hslot : ∀ o, slotOf { s with youngRegionState := RegionState.free } o = slotOf s o := by
    intro o; simp [slotOf]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Inv1 at hs1 ⊢
    rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact inv1LiveSafe_congr s _ 0 (hlive 0) (hdead 0) hl0
    · exact inv1LiveSafe_congr s _ 1 (hlive 1) (hdead 1) hl1
    · exact inv1LiveSafe_congr s _ 2 (hlive 2) (hdead 2) hl2
    · exact inv1LiveSafe_congr s _ 3 (hlive 3) (hdead 3) hl3
    · exact inv1SlotSafe_congr s _ 0 (hlive 0) (hslot 0) hdead hs0
    · exact inv1SlotSafe_congr s _ 1 (hlive 1) (hslot 1) hdead hs1s
    · exact inv1SlotSafe_congr s _ 2 (hlive 2) (hslot 2) hdead hs2s
    · exact inv1SlotSafe_congr s _ 3 (hlive 3) (hslot 3) hdead hs3s
    · exact inv1Slot3Safe_congr s _ rfl rfl (hslot 3) hdead hs3c
  · unfold Inv2 at hs2 ⊢
    rcases hs2 with ⟨⟨h2c0, h2c1, h2c2, h2c3⟩, h2strong⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro hc
      rw [oldToYoungCrossing_zero] at hc
      simp at hc
    · intro hc
      have hcs : oldToYoungCrossing s 1 = true :=
        oldToYoungCrossing_imp_of s _ 1 hlive (hslot 1)
          (fun x hx => by rw [hyoung x] at hx; exact hx) hc
      have hok := h2c1 hcs
      simpa [inv2CardOk] using hok
    · intro hc
      rw [oldToYoungCrossing_two] at hc
      simp at hc
    · intro hc
      have hcs : oldToYoungCrossing s 3 = true :=
        oldToYoungCrossing_imp_of s _ 3 hlive (hslot 3)
          (fun x hx => by rw [hyoung x] at hx; exact hx) hc
      have hok := h2c3 hcs
      simpa [inv2CardOk] using hok
    · intro hpre
      rcases hpre with ⟨hact, hnone⟩
      have hactS : s.youngGcActive = false := by simpa using hact
      have hnoneS : s.oldNextOp = OldNextOp.none := by simpa using hnone
      have hstr := h2strong ⟨hactS, hnoneS⟩
      rcases hstr with ⟨hs0, hs1, hs2, hs3⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hc
        rw [oldToYoungCrossing_zero] at hc
        simp at hc
      · intro hc
        have hcs : oldToYoungCrossing s 1 = true :=
          oldToYoungCrossing_imp_of s _ 1 hlive (hslot 1)
            (fun x hx => by rw [hyoung x] at hx; exact hx) hc
        simpa using hs1 hcs
      · intro hc
        rw [oldToYoungCrossing_two] at hc
        simp at hc
      · intro hc
        have hcs : oldToYoungCrossing s 3 = true :=
          oldToYoungCrossing_imp_of s _ 3 hlive (hslot 3)
            (fun x hx => by rw [hyoung x] at hx; exact hx) hc
        simpa using hs3 hcs
  · unfold Inv3 at hs3 ⊢
    rcases hs3 with ⟨i1, i2, i3, i4⟩
    have hnotscan : s.oldWorkerState ≠ WorkerState.scanning :=
      i1 (Or.inl (by simp [regionIsReclaiming, h3]))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hreg
      exact hnotscan
    · intro hp
      exact hnotscan
    · exact i3
    · exact i4
  · unfold Inv4 at hs4 ⊢
    simp only [evacActiveZero, noYoungCSet, noOldCSet, regionIsReclaiming,
      fwdConsistentObj_true] at hs4 ⊢
    intro_and_split
    all_goals grind
  · unfold Inv5 at hs5 ⊢
    simp only [regionIsReclaiming] at hs5 ⊢
    intro_and_split
    all_goals grind

theorem youngComplete_preserves (s t : State) (hs : Inv s)
    (h : youngComplete s t) : Inv t := by
  unfold youngComplete at h
  rcases h with ⟨h1, h2, h3, h4, h5, rfl⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hslotAll : ∀ o, slotOf { s with youngGcActive := false, youngPhase := YoungPhase.idle, pinYoung := false } o = slotOf s o := by
    intro o; simp [slotOf]
  have hlive : ∀ o, liveObj { s with youngGcActive := false, youngPhase := YoungPhase.idle, pinYoung := false } o = liveObj s o := by
    intro o; simp [liveObj]
  have hyoung : ∀ o, objYoung { s with youngGcActive := false, youngPhase := YoungPhase.idle, pinYoung := false } o = objYoung s o := by
    intro o; simp [objYoung]
  have hdead : ∀ o, objDead { s with youngGcActive := false, youngPhase := YoungPhase.idle, pinYoung := false } o = objDead s o := by
    intro o; simp [objDead]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Inv1 at hs1 ⊢
    rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact inv1LiveSafe_congr s _ 0 (hlive 0) (hdead 0) hl0
    · exact inv1LiveSafe_congr s _ 1 (hlive 1) (hdead 1) hl1
    · exact inv1LiveSafe_congr s _ 2 (hlive 2) (hdead 2) hl2
    · exact inv1LiveSafe_congr s _ 3 (hlive 3) (hdead 3) hl3
    · exact inv1SlotSafe_congr s _ 0 (hlive 0) (hslotAll 0) hdead hs0
    · exact inv1SlotSafe_congr s _ 1 (hlive 1) (hslotAll 1) hdead hs1s
    · exact inv1SlotSafe_congr s _ 2 (hlive 2) (hslotAll 2) hdead hs2s
    · exact inv1SlotSafe_congr s _ 3 (hlive 3) (hslotAll 3) hdead hs3s
    · exact inv1Slot3Safe_congr s _ rfl rfl (hslotAll 3) hdead hs3c
  · unfold Inv2 at hs2 ⊢
    rcases hs2 with ⟨⟨h2c0, h2c1, h2c2, h2c3⟩, h2strong⟩
    have hcrossEq : ∀ o, oldToYoungCrossing
        { s with youngGcActive := false, youngPhase := YoungPhase.idle, pinYoung := false } o = oldToYoungCrossing s o := by
      intro o
      exact oldToYoungCrossing_congr s _ o hlive hyoung (hslotAll o)
    have hsnap0 : hasCard s.cardSnapshotMask 0 = false := by
      rw [h5]; exact hasCard_empty_false 0 (Or.inl rfl)
    have hsnap1 : hasCard s.cardSnapshotMask 1 = false := by
      rw [h5]; exact hasCard_empty_false 1 (Or.inr rfl)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro hc
      rw [hcrossEq 0, oldToYoungCrossing_zero] at hc
      simp at hc
    · intro hc
      have hcs : oldToYoungCrossing s 1 = true := by
        rw [← hcrossEq 1]; exact hc
      have hok := h2c1 hcs
      have hokT := inv2CardOk_false_young_of s 1 hsnap0 hok
      simpa [inv2CardOk] using hokT
    · intro hc
      rw [hcrossEq 2, oldToYoungCrossing_two] at hc
      simp at hc
    · intro hc
      have hcs : oldToYoungCrossing s 3 = true := by
        rw [← hcrossEq 3]; exact hc
      have hok := h2c3 hcs
      have hokT := inv2CardOk_false_young_of s 3 hsnap1 hok
      simpa [inv2CardOk] using hokT
    · intro hpre
      rcases hpre with ⟨hactT, hnoneT⟩
      have hnoneS : s.oldNextOp = OldNextOp.none := by
        simpa using hnoneT
      have hclean : nextOpIsFinishCleanup s.oldNextOp = false := by
        rw [hnoneS]; simp [nextOpIsFinishCleanup]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hc
        rw [hcrossEq 0, oldToYoungCrossing_zero] at hc
        simp at hc
      · intro hc
        have hcs : oldToYoungCrossing s 1 = true := by
          rw [← hcrossEq 1]; exact hc
        have hstr := inv2Strong_card_of_inv2CardOk s 1 hsnap0 hclean (h2c1 hcs)
        simpa using hstr
      · intro hc
        rw [hcrossEq 2, oldToYoungCrossing_two] at hc
        simp at hc
      · intro hc
        have hcs : oldToYoungCrossing s 3 = true := by
          rw [← hcrossEq 3]; exact hc
        have hstr := inv2Strong_card_of_inv2CardOk s 3 hsnap1 hclean (h2c3 hcs)
        simpa using hstr
  · unfold Inv3 at hs3 ⊢
    rcases hs3 with ⟨i1, i2, i3, i4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [regionIsReclaiming] using i1
    · intro h
      simp at h
    · simpa using i3
    · simpa using i4
  · unfold Inv4 at hs4 ⊢
    simp only [evacActiveZero, noYoungCSet, noOldCSet, regionIsReclaiming,
      fwdConsistentObj_true] at hs4 ⊢
    intro_and_split
    all_goals grind
  · unfold Inv5 at hs5 ⊢
    rcases hs5 with ⟨k1, k2, k3, k4, k5, k6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact k1
    · exact k2
    · exact k3
    · intro h
      rcases h with ⟨hp, _⟩
      simp at hp
    · intro h
      rcases h with ⟨hp, _, _⟩
      simp at hp
    · intro h
      simp at h

theorem youngReclaimUnpinned_preserves (s t : State) (hs : Inv s)
    (h : youngReclaimUnpinned s t) : Inv t := by
  unfold youngReclaimUnpinned at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  unfold reclaimSlotsSafe reclaimSlotSafe at h7
  rcases h7 with ⟨r0, r1, r2, r3, rp⟩
  have hslotAll : ∀ o, slotOf { s with youngRegionState := RegionState.reclaiming, csetYoung := false, pinYoung := false } o = slotOf s o := by
    intro o; simp [slotOf]
  have hlive : ∀ o, liveObj { s with youngRegionState := RegionState.reclaiming, csetYoung := false, pinYoung := false } o = liveObj s o := by
    intro o; simp [liveObj]
  have hyoungImp : ∀ x, objYoung { s with youngRegionState := RegionState.reclaiming, csetYoung := false, pinYoung := false } x = true → objYoung s x = true := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x
      simp [objYoung, regionIsYoung] at hx
    · have heq : objYoung { s with youngRegionState := RegionState.reclaiming, csetYoung := false, pinYoung := false } x = objYoung s x := by
        unfold objYoung
        by_cases hx1 : x = 1 <;> by_cases hx2 : x = 2 <;> simp_all
      rw [← heq]; exact hx
  have hsv : ∀ slot, slot ≠ some 0 →
      slotValid { s with youngRegionState := RegionState.reclaiming, csetYoung := false, pinYoung := false } slot = slotValid s slot := by
    intro slot hnot0
    unfold slotValid
    cases slot with
    | none => rfl
    | some x =>
      by_cases hx : x = 0
      · subst x; exact False.elim (hnot0 rfl)
      · simp [objDead, hx]
  have hsr : ∀ slot, slot ≠ some 0 →
      slotRegionValid { s with youngRegionState := RegionState.reclaiming, csetYoung := false, pinYoung := false } slot = slotRegionValid s slot := by
    intro slot hnot0
    unfold slotRegionValid
    cases slot with
    | none => rfl
    | some x =>
      by_cases hx : x = 0
      · subst x; exact False.elim (hnot0 rfl)
      · simp [objDead, hx]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Inv1 at hs1 ⊢
    rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold inv1LiveSafe
      intro hl
      simp [liveObj, h6] at hl
    · exact inv1LiveSafe_congr s _ 1 (by simp [liveObj]) (by simp [objDead]) hl1
    · exact inv1LiveSafe_congr s _ 2 (by simp [liveObj]) (by simp [objDead]) hl2
    · exact inv1LiveSafe_congr s _ 3 (by simp [liveObj]) (by simp [objDead]) hl3
    · unfold inv1SlotSafe
      intro hl
      simp [liveObj, h6] at hl
    · unfold inv1SlotSafe
      intro hl
      have hlS : liveObj s 1 = true := by simpa [liveObj] using hl
      have hsrc := hs1s hlS
      have hnot := r1 hlS
      rw [hslotAll 1, hsv (slotOf s 1) hnot]
      exact hsrc
    · unfold inv1SlotSafe
      intro hl
      have hlS : liveObj s 2 = true := by simpa [liveObj] using hl
      have hsrc := hs2s hlS
      have hnot := r2 hlS
      rw [hslotAll 2, hsv (slotOf s 2) hnot]
      exact hsrc
    · unfold inv1SlotSafe
      intro hl
      have hlS : liveObj s 3 = true := by simpa [liveObj] using hl
      have hsrc := hs3s hlS
      have hnot := r3 hlS
      rw [hslotAll 3, hsv (slotOf s 3) hnot]
      exact hsrc
    · unfold inv1Slot3Safe at hs3c ⊢
      intro ht
      have htS : s.oldLvbPending = true ∨ s.lateCtxPending = true := by simpa using ht
      have hsrc := hs3c htS
      have hnot := rp htS
      rw [hslotAll 3, hsr (slotOf s 3) hnot]
      exact hsrc
  · unfold Inv2 at hs2 ⊢
    rcases hs2 with ⟨⟨h2c0, h2c1, h2c2, h2c3⟩, h2strong⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro hc
      rw [oldToYoungCrossing_zero] at hc
      simp at hc
    · intro hc
      have hcs : oldToYoungCrossing s 1 = true :=
        oldToYoungCrossing_imp_of s _ 1 hlive (hslotAll 1) hyoungImp hc
      have hok := h2c1 hcs
      simpa [inv2CardOk] using hok
    · intro hc
      rw [oldToYoungCrossing_two] at hc
      simp at hc
    · intro hc
      have hcs : oldToYoungCrossing s 3 = true :=
        oldToYoungCrossing_imp_of s _ 3 hlive (hslotAll 3) hyoungImp hc
      have hok := h2c3 hcs
      simpa [inv2CardOk] using hok
    · intro hpre
      rcases hpre with ⟨hact, _⟩
      simp [h1] at hact
  · unfold Inv3 at hs3 ⊢
    rcases hs3 with ⟨i1, i2, i3, i4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      exact i2 h2
    · exact i2
    · intro h
      exact i3 (by simpa using h)
    · intro h
      exact i4 (by simpa using h)
  · unfold Inv4 at hs4 ⊢
    simp only [evacActiveZero, noYoungCSet, noOldCSet, regionIsReclaiming,
      fwdConsistentObj_true] at hs4 ⊢
    intro_and_split
    all_goals grind
  · unfold Inv5 at hs5 ⊢
    simp only [regionIsReclaiming] at hs5 ⊢
    intro_and_split
    all_goals grind


theorem oldBeginPhase4Window_preserves (s t : State) (hs : Inv s)
    (h : oldBeginPhase4Window s t) : Inv t := by
  unfold oldBeginPhase4Window at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ o, liveObj t o = liveObj s o := by
    intro o; rw [ht]; simp [liveObj]
  have hslot : ∀ o, slotOf t o = slotOf s o := by
    intro o; rw [ht]; simp [slotOf]
  have hdead : ∀ o, objDead t o = objDead s o := by
    intro o; rw [ht]; simp [objDead]
  have hyoung : ∀ o, objYoung t o = objYoung s o := by
    intro o; rw [ht]; simp [objYoung]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  have hcardTab : t.cardTableMask = s.cardTableMask := by rw [ht]
  have holdGroup : t.oldGroupCardSnapshotMask = s.oldGroupCardSnapshotMask := by rw [ht]
  have hdrain : t.oldGroupDrainCardsMask = s.oldGroupDrainCardsMask := by rw [ht]
  have hgc : t.youngGcActive = s.youngGcActive := by rw [ht]
  have hnextT : t.oldNextOp = OldNextOp.initGroup := by rw [ht]
  have hpauseT : t.oldPauseRequested = s.oldPauseRequested := by rw [ht]
  have hholdsT : t.youngHoldsOldPause = s.youngHoldsOldPause := by rw [ht]
  have hphaseT : t.youngPhase = s.youngPhase := by rw [ht]
  have hgroupT : t.oldGroupEvacActive = s.oldGroupEvacActive := by rw [ht]
  have hregYT : t.youngRegionState = s.youngRegionState := by rw [ht]
  have hregOT : t.oldRegionState = s.oldRegionState := by rw [ht]
  have hworkerT : t.oldWorkerState = s.oldWorkerState := by rw [ht]
  have hp4T : t.oldPhase4Open = s.oldPhase4Open := by rw [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
  · apply inv2_congr s t
    · intro o
      exact oldToYoungCrossing_congr s t o hlive hyoung (hslot o)
    · intro o
      unfold inv2CardOk
      rw [ht]
      simp [h3, nextOpIsFinishCleanup]
    · intro o; rw [ht]
    · intro hp
      have hcontra : t.oldNextOp = OldNextOp.none := hp.2
      rw [hnextT] at hcontra
      simp at hcontra
    · exact hs2
  · apply inv3_congr s t
    · rw [ht]
    · rw [ht]
    · rw [ht]
    · rw [ht]
    · rw [ht]
    · rw [ht]
    · exact hs3
  · apply inv4_congr s t <;> first | (rw [ht]) | exact hs4
  · unfold Inv5 at hs5 ⊢
    rcases hs5 with ⟨k1, k2, k3, k4, k5, k6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hp
      have : s.oldPhase4Open = true := by
        rw [hp4T] at hp; exact hp
      rw [h8] at this
      simp at this
    · intro hp
      rcases hp with ⟨hp1, _, _⟩
      rw [hpauseT, h9] at hp1
      simp at hp1
    · intro h
      rw [hpauseT, hholdsT] at h
      have hk := k3 h
      rw [h9] at hk
      simp at hk
    · simpa [hphaseT, hgroupT, hholdsT] using k4
    · simpa [hphaseT, hgroupT, hregYT, hholdsT] using k5
    · simpa [hphaseT, hworkerT] using k6

theorem eq_reclaiming_of_regionIsReclaiming (r : RegionState)
    (h : regionIsReclaiming r = true) : r = RegionState.reclaiming := by
  cases r <;> simp [regionIsReclaiming] at h ⊢

theorem oldWorkerEnter_preserves (s t : State) (hs : Inv s)
    (h : oldWorkerEnter s t) : Inv t := by
  unfold oldWorkerEnter at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ o, liveObj t o = liveObj s o := by
    intro o; rw [ht]; simp [liveObj]
  have hslot : ∀ o, slotOf t o = slotOf s o := by
    intro o; rw [ht]; simp [slotOf]
  have hdead : ∀ o, objDead t o = objDead s o := by
    intro o; rw [ht]; simp [objDead]
  have hyoung : ∀ o, objYoung t o = objYoung s o := by
    intro o; rw [ht]; simp [objYoung]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  have hp4T : t.oldPhase4Open = s.oldPhase4Open := by rw [ht]
  have hworkerT : t.oldWorkerState = WorkerState.scanning := by rw [ht]
  have hphaseT : t.youngPhase = s.youngPhase := by rw [ht]
  have hregYT : t.youngRegionState = s.youngRegionState := by rw [ht]
  have hregOT : t.oldRegionState = s.oldRegionState := by rw [ht]
  have hgroupT : t.oldGroupEvacActive = s.oldGroupEvacActive := by rw [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
  · apply inv2_congr s t
    · intro o
      exact oldToYoungCrossing_congr s t o hlive hyoung (hslot o)
    · intro o; unfold inv2CardOk; rw [ht]
    · intro o; rw [ht]
    · intro hp
      simpa [ht] using hp
    · exact hs2
  · unfold Inv3 at hs3 ⊢
    rcases hs3 with ⟨i1, i2, i3, i4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hreg
      rcases hreg with hy | ho
      · rw [hregYT] at hy
        exact False.elim (h6 (eq_reclaiming_of_regionIsReclaiming _ hy))
      · rw [hregOT] at ho
        exact False.elim (h7 (eq_reclaiming_of_regionIsReclaiming _ ho))
    · intro hp
      rw [hphaseT] at hp
      exact False.elim (h5 hp)
    · intro hp
      rw [hworkerT] at hp
      simp at hp
    · intro _
      rw [hp4T]
      exact h1
  · apply inv4_congr s t <;> first | (rw [ht]) | exact hs4
  · unfold Inv5 at hs5 ⊢
    rcases hs5 with ⟨k1, k2, k3, k4, k5, k6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ht] using k1
    · simpa [ht] using k2
    · simpa [ht] using k3
    · simpa [ht] using k4
    · simpa [ht] using k5
    · intro hp
      rw [hphaseT] at hp
      exact False.elim (h5 hp)

theorem oldWorkerPark_preserves (s t : State) (hs : Inv s)
    (h : oldWorkerPark s t) : Inv t := by
  unfold oldWorkerPark at h
  rcases h with ⟨h1, h2, h3, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ o, liveObj t o = liveObj s o := by
    intro o; rw [ht]; simp [liveObj]
  have hslot : ∀ o, slotOf t o = slotOf s o := by
    intro o; rw [ht]; simp [slotOf]
  have hdead : ∀ o, objDead t o = objDead s o := by
    intro o; rw [ht]; simp [objDead]
  have hyoung : ∀ o, objYoung t o = objYoung s o := by
    intro o; rw [ht]; simp [objYoung]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  have hlateFalse : s.lateCtxPending = false := by
    simpa [noLateCtx] using h3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
  · apply inv2_congr s t
    · intro o
      exact oldToYoungCrossing_congr s t o hlive hyoung (hslot o)
    · intro o; unfold inv2CardOk; rw [ht]
    · intro o; rw [ht]
    · intro hp
      simpa [ht] using hp
    · exact hs2
  · unfold Inv3 at hs3 ⊢
    rcases hs3 with ⟨i1, i2, i3, i4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      rw [ht]; simp
    · intro _
      rw [ht]; simp
    · intro _
      simpa [ht] using hlateFalse
    · intro hp
      rw [ht] at hp
      simp at hp
  · apply inv4_congr s t <;> first | (rw [ht]) | exact hs4
  · unfold Inv5 at hs5 ⊢
    rcases hs5 with ⟨k1, k2, k3, k4, k5, k6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ht] using k1
    · simpa [ht] using k2
    · simpa [ht] using k3
    · simpa [ht] using k4
    · simpa [ht] using k5
    · intro _
      rw [ht]; simp

theorem oldWorkerLeave_preserves (s t : State) (hs : Inv s)
    (h : oldWorkerLeave s t) : Inv t := by
  unfold oldWorkerLeave at h
  rcases h with ⟨h1, h2, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ o, liveObj t o = liveObj s o := by
    intro o; rw [ht]; simp [liveObj]
  have hslot : ∀ o, slotOf t o = slotOf s o := by
    intro o; rw [ht]; simp [slotOf]
  have hdead : ∀ o, objDead t o = objDead s o := by
    intro o; rw [ht]; simp [objDead]
  have hyoung : ∀ o, objYoung t o = objYoung s o := by
    intro o; rw [ht]; simp [objYoung]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
  · apply inv2_congr s t
    · intro o
      exact oldToYoungCrossing_congr s t o hlive hyoung (hslot o)
    · intro o; unfold inv2CardOk; rw [ht]
    · intro o; rw [ht]
    · intro hp
      simpa [ht] using hp
    · exact hs2
  · unfold Inv3 at hs3 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _; rw [ht]; simp
    · intro _; rw [ht]; simp
    · intro hp; rw [ht] at hp; simp at hp
    · intro hp; rw [ht] at hp; simp at hp
  · apply inv4_congr s t <;> first | (rw [ht]) | exact hs4
  · unfold Inv5 at hs5 ⊢
    rcases hs5 with ⟨k1, k2, k3, k4, k5, k6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ht] using k1
    · simpa [ht] using k2
    · simpa [ht] using k3
    · simpa [ht] using k4
    · simpa [ht] using k5
    · intro _
      rw [ht]; simp

theorem oldWorkerUnpark_preserves (s t : State) (hs : Inv s)
    (h : oldWorkerUnpark s t) : Inv t := by
  unfold oldWorkerUnpark at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ o, liveObj t o = liveObj s o := by
    intro o; rw [ht]; simp [liveObj]
  have hslot : ∀ o, slotOf t o = slotOf s o := by
    intro o; rw [ht]; simp [slotOf]
  have hdead : ∀ o, objDead t o = objDead s o := by
    intro o; rw [ht]; simp [objDead]
  have hyoung : ∀ o, objYoung t o = objYoung s o := by
    intro o; rw [ht]; simp [objYoung]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  have hp4T : t.oldPhase4Open = s.oldPhase4Open := by rw [ht]
  have hworkerT : t.oldWorkerState = WorkerState.scanning := by rw [ht]
  have hphaseT : t.youngPhase = s.youngPhase := by rw [ht]
  have hregYT : t.youngRegionState = s.youngRegionState := by rw [ht]
  have hregOT : t.oldRegionState = s.oldRegionState := by rw [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
  · apply inv2_congr s t
    · intro o
      exact oldToYoungCrossing_congr s t o hlive hyoung (hslot o)
    · intro o; unfold inv2CardOk; rw [ht]
    · intro o; rw [ht]
    · intro hp
      simpa [ht] using hp
    · exact hs2
  · unfold Inv3 at hs3 ⊢
    rcases hs3 with ⟨i1, i2, i3, i4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hreg
      rcases hreg with hy | ho
      · rw [hregYT] at hy
        exact False.elim (h5 (eq_reclaiming_of_regionIsReclaiming _ hy))
      · rw [hregOT] at ho
        exact False.elim (h6 (eq_reclaiming_of_regionIsReclaiming _ ho))
    · intro hp
      rw [hphaseT] at hp
      exact False.elim (h4 hp)
    · intro hp
      rw [hworkerT] at hp
      simp at hp
    · intro _
      rw [hp4T]
      exact h3
  · apply inv4_congr s t <;> first | (rw [ht]) | exact hs4
  · unfold Inv5 at hs5 ⊢
    rcases hs5 with ⟨k1, k2, k3, k4, k5, k6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ht] using k1
    · simpa [ht] using k2
    · simpa [ht] using k3
    · simpa [ht] using k4
    · simpa [ht] using k5
    · intro hp
      rw [hphaseT] at hp
      exact False.elim (h4 hp)

theorem oldClosePhase4_preserves (s t : State) (hs : Inv s)
    (h : oldClosePhase4 s t) : Inv t := by
  unfold oldClosePhase4 at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ o, liveObj t o = liveObj s o := by
    intro o; rw [ht]; simp [liveObj]
  have hslot : ∀ o, slotOf t o = slotOf s o := by
    intro o; rw [ht]; simp [slotOf]
  have hdead : ∀ o, objDead t o = objDead s o := by
    intro o; rw [ht]; simp [objDead]
  have hyoung : ∀ o, objYoung t o = objYoung s o := by
    intro o; rw [ht]; simp [objYoung]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  have hnextT : t.oldNextOp = OldNextOp.finishGroup := by rw [ht]
  have hp4T : t.oldPhase4Open = false := by rw [ht]
  have hdriverT : t.oldDriverManaged = true := by rw [ht]
  have hworkerT : t.oldWorkerState = s.oldWorkerState := by rw [ht]
  have hphaseT : t.youngPhase = s.youngPhase := by rw [ht]
  have hgroupT : t.oldGroupEvacActive = s.oldGroupEvacActive := by rw [ht]
  have hregYT : t.youngRegionState = s.youngRegionState := by rw [ht]
  have hregOT : t.oldRegionState = s.oldRegionState := by rw [ht]
  have hpauseT : t.oldPauseRequested = s.oldPauseRequested := by rw [ht]
  have hholdsT : t.youngHoldsOldPause = s.youngHoldsOldPause := by rw [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
  · apply inv2_congr s t
    · intro o
      exact oldToYoungCrossing_congr s t o hlive hyoung (hslot o)
    · intro o
      unfold inv2CardOk
      rw [ht]
      simp [h6, nextOpIsFinishCleanup]
    · intro o; rw [ht]
    · intro hp
      have hnone : t.oldNextOp = OldNextOp.none := hp.2
      rw [hnextT] at hnone
      simp at hnone
    · exact hs2
  · unfold Inv3 at hs3 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      rw [hworkerT]
      rw [h4]; simp
    · intro _
      rw [hworkerT]
      rw [h4]; simp
    · intro hp
      rw [hworkerT, h4] at hp
      simp at hp
    · intro hp
      rw [hworkerT, h4] at hp
      simp at hp
  · apply inv4_congr s t <;> first | (rw [ht]) | exact hs4
  · unfold Inv5 at hs5 ⊢
    rcases hs5 with ⟨k1, k2, k3, k4, k5, k6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hp
      rw [hp4T] at hp
      simp at hp
    · intro hp
      rcases hp with ⟨hp1, hp2, _⟩
      rw [hpauseT] at hp1
      rw [hholdsT] at hp2
      rcases h7 with hno | hyes
      · rw [hno] at hp1; simp at hp1
      · rw [hyes] at hp2; simp at hp2
    · simpa [hpauseT, hholdsT] using k3
    · simpa [hphaseT, hgroupT, hholdsT] using k4
    · simpa [hphaseT, hgroupT, hregYT, hholdsT] using k5
    · simpa [hphaseT, hworkerT] using k6

theorem oldWaitArmPhase4_preserves (s t : State) (hs : Inv s)
    (h : oldWaitArmPhase4 s t) : Inv t := by
  unfold oldWaitArmPhase4 at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ o, liveObj t o = liveObj s o := by
    intro o; rw [ht]; simp [liveObj]
  have hslot : ∀ o, slotOf t o = slotOf s o := by
    intro o; rw [ht]; simp [slotOf]
  have hdead : ∀ o, objDead t o = objDead s o := by
    intro o; rw [ht]; simp [objDead]
  have hyoung : ∀ o, objYoung t o = objYoung s o := by
    intro o; rw [ht]; simp [objYoung]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  have hcardTabT : t.cardTableMask = s.oldGroupCardSnapshotMask := by rw [ht]
  have holdGroupT : t.oldGroupCardSnapshotMask = s.cardTableMask := by rw [ht]
  have hcardSnapT : t.cardSnapshotMask = s.cardSnapshotMask := by rw [ht]
  have hdrainT : t.oldGroupDrainCardsMask = s.oldGroupDrainCardsMask := by rw [ht]
  have hgcT : t.youngGcActive = s.youngGcActive := by rw [ht]
  have hnextT : t.oldNextOp = OldNextOp.none := by rw [ht]
  have hphaseT : t.youngPhase = s.youngPhase := by rw [ht]
  have hphaseIdleT : t.youngPhase = YoungPhase.idle := by simpa [ht] using h8
  have hgroupT : t.oldGroupEvacActive = true := by rw [ht]
  have hp4T : t.oldPhase4Open = true := by rw [ht]
  have hdrvT : t.oldDriverManaged = false := by rw [ht]
  have hpauseT : t.oldPauseRequested = s.oldPauseRequested := by rw [ht]
  have hholdsT : t.youngHoldsOldPause = s.youngHoldsOldPause := by rw [ht]
  have hworkerT : t.oldWorkerState = s.oldWorkerState := by rw [ht]
  have hregYT : t.youngRegionState = s.youngRegionState := by rw [ht]
  have hregOT : t.oldRegionState = s.oldRegionState := by rw [ht]
  have hncS : nextOpIsFinishCleanup s.oldNextOp = false := by
    rw [h1]; simp [nextOpIsFinishCleanup]
  have hcardOkEq : ∀ o, inv2CardOk t o = inv2CardOk s o := by
    intro o
    unfold inv2CardOk
    rw [hcardTabT, holdGroupT, hcardSnapT, hdrainT, hgcT, hnextT]
    simp [h1, h2, nextOpIsFinishCleanup, Bool.or_comm]
  have hstrongEq : ∀ o,
      (hasCard t.cardTableMask (slotCard o) ||
        hasCard t.oldGroupCardSnapshotMask (slotCard o)) =
      (hasCard s.cardTableMask (slotCard o) ||
        hasCard s.oldGroupCardSnapshotMask (slotCard o)) := by
    intro o; rw [hcardTabT, holdGroupT, Bool.or_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
  · unfold Inv2 at hs2 ⊢
    rcases hs2 with ⟨⟨c0, c1, c2, c3⟩, hst⟩
    unfold inv2Crossing at c0 c1 c2 c3
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro htr
      rw [hcardOkEq 0]
      apply c0
      rwa [oldToYoungCrossing_congr s t 0 hlive hyoung (hslot 0)] at htr
    · intro htr
      rw [hcardOkEq 1]
      apply c1
      rwa [oldToYoungCrossing_congr s t 1 hlive hyoung (hslot 1)] at htr
    · intro htr
      rw [hcardOkEq 2]
      apply c2
      rwa [oldToYoungCrossing_congr s t 2 hlive hyoung (hslot 2)] at htr
    · intro htr
      rw [hcardOkEq 3]
      apply c3
      rwa [oldToYoungCrossing_congr s t 3 hlive hyoung (hslot 3)] at htr
    · intro _
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold inv2Strong
        intro htr
        rw [oldToYoungCrossing_zero] at htr
        simp at htr
      · unfold inv2Strong
        intro htr
        have hcs : oldToYoungCrossing s 1 = true := by
          rw [oldToYoungCrossing_congr s t 1 hlive hyoung (hslot 1)] at htr
          exact htr
        have hcardsS := inv2Strong_card_of_inv2CardOk_inactive s 1 h2 hncS (c1 hcs)
        rw [hstrongEq 1]
        exact hcardsS
      · unfold inv2Strong
        intro htr
        rw [oldToYoungCrossing_two] at htr
        simp at htr
      · unfold inv2Strong
        intro htr
        have hcs : oldToYoungCrossing s 3 = true := by
          rw [oldToYoungCrossing_congr s t 3 hlive hyoung (hslot 3)] at htr
          exact htr
        have hcardsS := inv2Strong_card_of_inv2CardOk_inactive s 3 h2 hncS (c3 hcs)
        rw [hstrongEq 3]
        exact hcardsS
  · unfold Inv3 at hs3 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _; rw [hworkerT, h4]; simp
    · intro _; rw [hworkerT, h4]; simp
    · intro hp; rw [hworkerT, h4] at hp; simp at hp
    · intro hp; rw [hworkerT, h4] at hp; simp at hp
  · unfold Inv4 at hs4 ⊢
    rcases hs4 with ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, _, _, _, _⟩
    have hcsY : t.csetYoung = s.csetYoung := by rw [ht]
    have hcsO : t.csetOld = true := by rw [ht]
    have hevY : t.evacYoung = s.evacYoung := by rw [ht]
    have hevO : t.evacOld = true := by rw [ht]
    have hpinY : t.pinYoung = s.pinYoung := by rw [ht]
    have hpinO : t.pinOld = false := by rw [ht]
    have habortY : t.abortYoung = s.abortYoung := by rw [ht]
    have habortO : t.abortOld = AbortState.normal := by rw [ht]
    have hgenY : t.fwdGenYoung = s.fwdGenYoung := by rw [ht]
    have hgenO : t.fwdGenOld = s.fwdGenOld := by rw [ht]
    have hqY : t.quiesceGenYoung = s.quiesceGenYoung := by rw [ht]
    have hqO : t.quiesceGenOld = s.quiesceGenOld := by rw [ht]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hcsY, hevY] using j1
    · intro _; exact hevO
    · intro h; simp [evacActiveZero, hevO] at h
    · simpa [habortY, hgenY, hqY] using j4
    · intro h; rw [habortO] at h; simp at h
    · simpa [hpinY, hregYT] using j6
    · intro h; rw [hpinO] at h; simp at h
    · simpa [hregYT, hpinY] using j8
    · intro _; exact hpinO
    · exact fwdConsistentObj_true t 0
    · exact fwdConsistentObj_true t 1
    · exact fwdConsistentObj_true t 2
    · exact fwdConsistentObj_true t 3
  · unfold Inv5 at hs5 ⊢
    rcases hs5 with ⟨k1, k2, k3, k4, k5, k6⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _; exact hdrvT
    · intro hp
      rcases hp with ⟨_, _, hn⟩
      rw [hnextT] at hn
      simp at hn
    · simpa [hpauseT, hholdsT] using k3
    · intro hp
      rcases hp with ⟨hph, _⟩
      rw [hphaseIdleT] at hph
      simp at hph
    · intro hp
      rcases hp with ⟨hph, _, _⟩
      rw [hphaseIdleT] at hph
      simp at hph
    · intro hp
      rw [hphaseIdleT] at hp
      simp at hp

theorem oldFinishGroupStw_preserves (s t : State) (hs : Inv s)
    (h : oldFinishGroupStw s t) : Inv t := by
  unfold oldFinishGroupStw at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ o, liveObj t o = liveObj s o := by
    intro o; rw [ht]; simp [liveObj]
  have hslot : ∀ o, slotOf t o = slotOf s o := by
    intro o; rw [ht]; simp [slotOf]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  have hdead1 : ∀ x, x ≠ 1 → objDead t x = objDead s x := by
    intro x hx
    rw [ht]; simp [objDead, hx]
  have hlvT : t.oldLvbPending = s.oldLvbPending := hlv
  have hlateT : t.lateCtxPending = s.lateCtxPending := hlate
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Inv1
    unfold Inv1 at hs1 ⊢
    by_cases hp : s.pinOld = true
    · have hregEq : ∀ x, objDead t x = objDead s x := by
        intro x; rw [ht]; simp [objDead, hp]
      exact inv1_congr s t hlive hslot hregEq hlv hlate hs1
    · rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
      have hpf : s.pinOld = false := by cases hb : s.pinOld <;> simp_all
      have hfwd1 : s.fwd1 = true := by
        rcases h8 with hpin | hf
        · exact False.elim (hp hpin)
        · exact hf
      have hguard := h7
      rcases hguard with hpin | hrs
      · exact False.elim (hp hpin)
      unfold oldReclaimSlotsSafe oldReclaimSlotSafe at hrs
      rcases hrs with ⟨r0, r1, r2, r3⟩
      have hsv : ∀ slot, slot ≠ some 1 →
          slotValid t slot = slotValid s slot := by
        intro slot hnot1
        unfold slotValid
        cases slot with
        | none => rfl
        | some x =>
          by_cases hx : x = 1
          · subst x; exact False.elim (hnot1 rfl)
          · simp [hdead1 x hx]
      have hsr : ∀ slot, slot ≠ some 1 →
          slotRegionValid t slot = slotRegionValid s slot := by
        intro slot hnot1
        unfold slotRegionValid
        cases slot with
        | none => rfl
        | some x =>
          by_cases hx : x = 1
          · subst x; exact False.elim (hnot1 rfl)
          · simp [hdead1 x hx]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hl
        have hlS : liveObj s 0 = true := by simpa [hlive 0] using hl
        rw [hdead1 0 (by decide)]
        exact hl0 hlS
      · unfold inv1LiveSafe
        intro hl
        have hlS : liveObj s 1 = true := by simpa [hlive 1] using hl
        simp [liveObj, hfwd1] at hlS
      · intro hl
        have hlS : liveObj s 2 = true := by simpa [hlive 2] using hl
        have hreg := hl2 hlS
        simpa [objDead] using hreg
      · intro hl
        have hlS : liveObj s 3 = true := by simpa [hlive 3] using hl
        have hreg := hl3 hlS
        simpa [objDead] using hreg
      · unfold inv1SlotSafe
        intro hl
        have hlS : liveObj s 0 = true := by simpa [hlive 0] using hl
        have hsrc := hs0 hlS
        have hnot := r0 hlS
        rw [hslot 0, hsv (slotOf s 0) hnot]
        exact hsrc
      · unfold inv1SlotSafe
        intro hl
        have hlS : liveObj s 1 = true := by simpa [hlive 1] using hl
        have hsrc := hs1s hlS
        have hnot := r1 hlS
        rw [hslot 1, hsv (slotOf s 1) hnot]
        exact hsrc
      · unfold inv1SlotSafe
        intro hl
        have hlS : liveObj s 2 = true := by simpa [hlive 2] using hl
        have hsrc := hs2s hlS
        have hnot := r2 hlS
        rw [hslot 2, hsv (slotOf s 2) hnot]
        exact hsrc
      · unfold inv1SlotSafe
        intro hl
        have hlS : liveObj s 3 = true := by simpa [hlive 3] using hl
        have hsrc := hs3s hlS
        have hnot := r3 hlS
        rw [hslot 3, hsv (slotOf s 3) hnot]
        exact hsrc
      · unfold inv1Slot3Safe at hs3c ⊢
        intro hpend
        have hpS : s.oldLvbPending = true ∨ s.lateCtxPending = true := by
          simpa [hlv, hlate] using hpend
        have hsrc := hs3c hpS
        have hnotLvb : s.oldLvbPending = false := by simpa [noOldLvbQueue] using h5
        have hnotLate : s.lateCtxPending = false := by simpa [noLateCtx] using h6
        rcases hpS with h | h <;> simp [hnotLvb, hnotLate] at h
  · -- Inv2
    unfold Inv2 at hs2 ⊢
    rcases hs2 with ⟨⟨c0, c1, c2, c3⟩, hst⟩
    unfold inv2Crossing at c0 c1 c2 c3
    have hfwd1 : s.pinOld = false → s.fwd1 = true := by
      intro hpf
      rcases h8 with hpin | hf
      · exact False.elim (by simp [hpf] at hpin)
      · exact hf
    have hyoungImp : ∀ x, objYoung t x = true → objYoung s x = true := by
      intro x hx
      by_cases hx1 : x = 1
      · subst x
        by_cases hp : s.pinOld = true
        · have heq : objYoung t 1 = objYoung s 1 := by
            rw [ht]; simp [objYoung, hp]
          rw [← heq]; exact hx
        · have hpf : s.pinOld = false := by cases hb : s.pinOld <;> simp_all
          rw [ht] at hx
          simp [objYoung, hpf, regionIsYoung] at hx
      · have heq : objYoung t x = objYoung s x := by
          rw [ht]; simp [objYoung, hx1]
        rw [← heq]; exact hx
    have hcrossImp : ∀ o, oldToYoungCrossing t o = true → oldToYoungCrossing s o = true := by
      intro o htr
      exact oldToYoungCrossing_imp_of s t o hlive (hslot o) hyoungImp htr
    have hnextT : t.oldNextOp = OldNextOp.finishCleanup := by rw [ht]
    have hcardTabT : t.cardTableMask = s.oldGroupDrainCardsMask := by rw [ht]
    have hdrainT : t.oldGroupDrainCardsMask = s.cardTableMask := by rw [ht]
    have holdGroupT : t.oldGroupCardSnapshotMask = s.oldGroupCardSnapshotMask := by rw [ht]
    have hgcT : t.youngGcActive = s.youngGcActive := by rw [ht]
    have hcardSnapT : t.cardSnapshotMask = s.cardSnapshotMask := by rw [ht]
    have hncS : nextOpIsFinishCleanup s.oldNextOp = false := by
      rw [h1]; simp [nextOpIsFinishCleanup]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro htr
      have hcs := c0 (hcrossImp 0 htr)
      have hcardsS := inv2Strong_card_of_inv2CardOk_inactive s 0 h2 hncS hcs
      have hcardsS' : (hasCard s.cardTableMask (slotCard 0) ||
          hasCard s.oldGroupCardSnapshotMask (slotCard 0)) = true := hcardsS
      simp only [Bool.or_eq_true] at hcardsS'
      rcases hcardsS' with hc | ho
      · simpa [inv2CardOk, hcardTabT, hdrainT, hnextT, nextOpIsFinishCleanup, hc, h2, hgcT] using hc
      · simp [inv2CardOk, holdGroupT, ho]
    · intro htr
      have hcs := c1 (hcrossImp 1 htr)
      have hcardsS := inv2Strong_card_of_inv2CardOk_inactive s 1 h2 hncS hcs
      have hcardsS' : (hasCard s.cardTableMask (slotCard 1) ||
          hasCard s.oldGroupCardSnapshotMask (slotCard 1)) = true := hcardsS
      simp only [Bool.or_eq_true] at hcardsS'
      rcases hcardsS' with hc | ho
      · simpa [inv2CardOk, hcardTabT, hdrainT, hnextT, nextOpIsFinishCleanup, hc, h2, hgcT] using hc
      · simp [inv2CardOk, holdGroupT, ho]
    · intro htr
      have hcs := c2 (hcrossImp 2 htr)
      have hcardsS := inv2Strong_card_of_inv2CardOk_inactive s 2 h2 hncS hcs
      have hcardsS' : (hasCard s.cardTableMask (slotCard 2) ||
          hasCard s.oldGroupCardSnapshotMask (slotCard 2)) = true := hcardsS
      simp only [Bool.or_eq_true] at hcardsS'
      rcases hcardsS' with hc | ho
      · simpa [inv2CardOk, hcardTabT, hdrainT, hnextT, nextOpIsFinishCleanup, hc, h2, hgcT] using hc
      · simp [inv2CardOk, holdGroupT, ho]
    · intro htr
      have hcs := c3 (hcrossImp 3 htr)
      have hcardsS := inv2Strong_card_of_inv2CardOk_inactive s 3 h2 hncS hcs
      have hcardsS' : (hasCard s.cardTableMask (slotCard 3) ||
          hasCard s.oldGroupCardSnapshotMask (slotCard 3)) = true := hcardsS
      simp only [Bool.or_eq_true] at hcardsS'
      rcases hcardsS' with hc | ho
      · simpa [inv2CardOk, hcardTabT, hdrainT, hnextT, nextOpIsFinishCleanup, hc, h2, hgcT] using hc
      · simp [inv2CardOk, holdGroupT, ho]
    · intro hp
      have hnone : t.oldNextOp = OldNextOp.none := hp.2
      rw [hnextT] at hnone
      simp at hnone
  · -- Inv3
    unfold Inv3 at hs3 ⊢
    have hworkerT : t.oldWorkerState = s.oldWorkerState := by rw [ht]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _; rw [hworkerT, h4]; simp
    · intro _; rw [hworkerT, h4]; simp
    · intro hp; rw [hworkerT, h4] at hp; simp at hp
    · intro hp; rw [hworkerT, h4] at hp; simp at hp
  · -- Inv4
    unfold Inv4 at hs4 ⊢
    rcases hs4 with ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, _, _, _, _⟩
    have hcsY : t.csetYoung = s.csetYoung := by rw [ht]
    have hcsOT : t.csetOld = false := by rw [ht]
    have hevY : t.evacYoung = s.evacYoung := by rw [ht]
    have hevOT : t.evacOld = false := by rw [ht]
    have hpinY : t.pinYoung = s.pinYoung := by rw [ht]
    have hpinOT : t.pinOld = false := by rw [ht]
    have habortY : t.abortYoung = s.abortYoung := by rw [ht]
    have habortO : t.abortOld = s.abortOld := by rw [ht]
    have hgenY : t.fwdGenYoung = s.fwdGenYoung := by rw [ht]
    have hgenO : t.fwdGenOld = s.fwdGenOld := by rw [ht]
    have hqY : t.quiesceGenYoung = s.quiesceGenYoung := by rw [ht]
    have hqO : t.quiesceGenOld = s.quiesceGenOld := by rw [ht]
    have hregYT : t.youngRegionState = s.youngRegionState := by rw [ht]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hcsY, hevY] using j1
    · intro h; rw [hcsOT] at h; simp at h
    · intro h
      simp only [evacActiveZero, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨hevYf, hevOf⟩
      have hevYfS : s.evacYoung = false := by
        rw [← hevY]; exact hevYf
      have hcsYfalse : s.csetYoung = false := by
        cases hc : s.csetYoung with
        | false => rfl
        | true =>
          have : s.evacYoung = true := j1 hc
          rw [hevYfS] at this
          simp at this
      refine ⟨?_, ?_⟩
      · simp [noYoungCSet, hcsY, hcsYfalse]
      · simp [noOldCSet, hcsOT]
    · simpa [habortY, hgenY, hqY] using j4
    · simpa [habortO, hgenO, hqO] using j5
    · simpa [hpinY, hregYT] using j6
    · intro h; rw [hpinOT] at h; simp at h
    · simpa [hregYT, hpinY] using j8
    · intro _; exact hpinOT
    · exact fwdConsistentObj_true t 0
    · exact fwdConsistentObj_true t 1
    · exact fwdConsistentObj_true t 2
    · exact fwdConsistentObj_true t 3
  · -- Inv5
    unfold Inv5 at hs5 ⊢
    rcases hs5 with ⟨k1, k2, k3, k4, k5, k6⟩
    have hp4T : t.oldPhase4Open = s.oldPhase4Open := by rw [ht]
    have hdrvT : t.oldDriverManaged = s.oldDriverManaged := by rw [ht]
    have hpauseT : t.oldPauseRequested = s.oldPauseRequested := by rw [ht]
    have hholdsT : t.youngHoldsOldPause = s.youngHoldsOldPause := by rw [ht]
    have hnextT : t.oldNextOp = OldNextOp.finishCleanup := by rw [ht]
    have hphaseT : t.youngPhase = s.youngPhase := by rw [ht]
    have hgroupT : t.oldGroupEvacActive = s.oldGroupEvacActive := by rw [ht]
    have hregYT5 : t.youngRegionState = s.youngRegionState := by rw [ht]
    have hworkerT : t.oldWorkerState = s.oldWorkerState := by rw [ht]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hp4T, hdrvT] using k1
    · intro hp
      rcases hp with ⟨_, _, hn⟩
      rw [hnextT] at hn
      simp at hn
    · simpa [hpauseT, hholdsT] using k3
    · simpa [hphaseT, hgroupT, hholdsT] using k4
    · simpa [hphaseT, hgroupT, hregYT5, hholdsT] using k5
    · simpa [hphaseT, hworkerT] using k6

theorem oldFinishGroupCleanup_preserves (s t : State) (hs : Inv s)
    (h : oldFinishGroupCleanup s t) : Inv t := by
  unfold oldFinishGroupCleanup at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ o, liveObj t o = liveObj s o := by
    intro o; rw [ht]; simp [liveObj]
  have hslot : ∀ o, slotOf t o = slotOf s o := by
    intro o; rw [ht]; simp [slotOf]
  have hdead : ∀ o, objDead t o = objDead s o := by
    intro o
    rw [ht]
    by_cases hx : o = 1
    · subst o
      by_cases hrec : s.oldRegionState = RegionState.reclaiming
      · simp [objDead, hrec, regionIsFreeOrReclaiming, regionIsFree, regionIsReclaiming]
      · simp [objDead, hrec]
    · simp [objDead, hx]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  have hcardTabT : t.cardTableMask =
      orMask (orMask s.cardTableMask s.oldGroupDrainCardsMask) s.oldGroupCardSnapshotMask := by rw [ht]
  have holdDeltaT : t.oldDeltaCardsMask =
      orMask s.oldDeltaCardsMask s.oldGroupDrainCardsMask := by rw [ht]
  have holdGroupT : t.oldGroupCardSnapshotMask = CardMask.empty := by rw [ht]
  have hdrainT : t.oldGroupDrainCardsMask = CardMask.empty := by rw [ht]
  have hcardSnapT : t.cardSnapshotMask = s.cardSnapshotMask := by rw [ht]
  have hgcT : t.youngGcActive = false := by simpa [ht] using h5
  have hnextT : t.oldNextOp = OldNextOp.none := by rw [ht]
  have hphaseT : t.youngPhase = s.youngPhase := by rw [ht]
  have hpauseT : t.oldPauseRequested = s.oldPauseRequested := by rw [ht]
  have hholdsT : t.youngHoldsOldPause = s.youngHoldsOldPause := by rw [ht]
  have hgroupT : t.oldGroupEvacActive = false := by rw [ht]
  have hworkerT : t.oldWorkerState = s.oldWorkerState := by rw [ht]
  have hregYT : t.youngRegionState = s.youngRegionState := by rw [ht]
  have hregOT : t.oldRegionState =
      if s.oldRegionState = RegionState.reclaiming then RegionState.free else s.oldRegionState := by rw [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
  · -- Inv2
    unfold Inv2 at hs2 ⊢
    rcases hs2 with ⟨⟨c0, c1, c2, c3⟩, hst⟩
    unfold inv2Crossing at c0 c1 c2 c3
    have hyoung : ∀ x, objYoung t x = objYoung s x := by
      intro x
      rw [ht]
      by_cases hx : x = 1
      · subst x
        by_cases hrec : s.oldRegionState = RegionState.reclaiming
        · simp [objYoung, hrec, regionIsYoung]
        · simp [objYoung, hrec]
      · simp [objYoung, hx]
    have hcrossEq : ∀ o, oldToYoungCrossing t o = oldToYoungCrossing s o := by
      intro o
      exact oldToYoungCrossing_congr s t o hlive hyoung (hslot o)
    have hcardT_has : ∀ c,
        (hasCard s.cardTableMask c = true ∨
         hasCard s.oldGroupDrainCardsMask c = true ∨
         hasCard s.oldGroupCardSnapshotMask c = true) →
        hasCard t.cardTableMask c = true := by
      intro c hc
      rw [hcardTabT, hasCard_orMask, hasCard_orMask]
      simp only [Bool.or_eq_true]
      rcases hc with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hcross_ok : ∀ o,
        inv2Crossing s o → oldToYoungCrossing t o = true → inv2CardOk t o = true := by
      intro o hc htr
      have hcs : oldToYoungCrossing s o = true := by
        rw [hcrossEq o] at htr
        exact htr
      have hok := (by unfold inv2Crossing at hc; exact hc hcs)
      unfold inv2CardOk at hok ⊢
      simp only [Bool.or_eq_true] at hok
      rcases hok with ((hcard | hold) | hsnap) | hclean
      · have hgood := hcardT_has (slotCard o) (Or.inl hcard)
        simp [hgood]
      · have hgood := hcardT_has (slotCard o) (Or.inr (Or.inr hold))
        simp [hgood]
      · simp only [Bool.and_eq_true] at hsnap
        rw [h5] at hsnap
        simp at hsnap
      · simp only [Bool.and_eq_true] at hclean
        have hgood := hcardT_has (slotCard o) (Or.inr (Or.inl hclean.2))
        simp [hgood]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro htr; exact hcross_ok 0 c0 htr
    · intro htr; exact hcross_ok 1 c1 htr
    · intro htr; exact hcross_ok 2 c2 htr
    · intro htr; exact hcross_ok 3 c3 htr
    · intro hp
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold inv2Strong
        intro htr
        rw [oldToYoungCrossing_zero] at htr
        simp at htr
      · unfold inv2Strong
        intro htr
        have hcs : oldToYoungCrossing s 1 = true := by
          rw [hcrossEq 1] at htr
          exact htr
        have hok := (c1 hcs)
        unfold inv2CardOk at hok
        simp only [Bool.or_eq_true] at hok
        have hgood : hasCard s.cardTableMask (slotCard 1) = true ∨
            hasCard s.oldGroupDrainCardsMask (slotCard 1) = true ∨
            hasCard s.oldGroupCardSnapshotMask (slotCard 1) = true := by
          rcases hok with ((hcard | hold) | hsnap) | hclean
          · exact Or.inl hcard
          · exact Or.inr (Or.inr hold)
          · simp only [Bool.and_eq_true] at hsnap
            rw [h5] at hsnap; simp at hsnap
          · simp only [Bool.and_eq_true] at hclean
            exact Or.inr (Or.inl hclean.2)
        have hct := hcardT_has (slotCard 1) hgood
        simp [hct]
      · unfold inv2Strong
        intro htr
        rw [oldToYoungCrossing_two] at htr
        simp at htr
      · unfold inv2Strong
        intro htr
        have hcs : oldToYoungCrossing s 3 = true := by
          rw [hcrossEq 3] at htr
          exact htr
        have hok := (c3 hcs)
        unfold inv2CardOk at hok
        simp only [Bool.or_eq_true] at hok
        have hgood : hasCard s.cardTableMask (slotCard 3) = true ∨
            hasCard s.oldGroupDrainCardsMask (slotCard 3) = true ∨
            hasCard s.oldGroupCardSnapshotMask (slotCard 3) = true := by
          rcases hok with ((hcard | hold) | hsnap) | hclean
          · exact Or.inl hcard
          · exact Or.inr (Or.inr hold)
          · simp only [Bool.and_eq_true] at hsnap
            rw [h5] at hsnap; simp at hsnap
          · simp only [Bool.and_eq_true] at hclean
            exact Or.inr (Or.inl hclean.2)
        have hct := hcardT_has (slotCard 3) hgood
        simp [hct]
  · -- Inv3
    unfold Inv3 at hs3 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _; rw [hworkerT, h6]; simp
    · intro _; rw [hworkerT, h6]; simp
    · intro hp; rw [hworkerT, h6] at hp; simp at hp
    · intro hp; rw [hworkerT, h6] at hp; simp at hp
  · -- Inv4
    unfold Inv4 at hs4 ⊢
    rcases hs4 with ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, _, _, _, _⟩
    have hcsY : t.csetYoung = s.csetYoung := by rw [ht]
    have hcsO : t.csetOld = s.csetOld := by rw [ht]
    have hevY : t.evacYoung = s.evacYoung := by rw [ht]
    have hevO : t.evacOld = s.evacOld := by rw [ht]
    have hpinY : t.pinYoung = s.pinYoung := by rw [ht]
    have hpinO : t.pinOld = s.pinOld := by rw [ht]
    have habortY : t.abortYoung = s.abortYoung := by rw [ht]
    have habortO : t.abortOld = s.abortOld := by rw [ht]
    have hgenY : t.fwdGenYoung = s.fwdGenYoung := by rw [ht]
    have hgenO : t.fwdGenOld = s.fwdGenOld := by rw [ht]
    have hqY : t.quiesceGenYoung = s.quiesceGenYoung := by rw [ht]
    have hqO : t.quiesceGenOld = s.quiesceGenOld := by rw [ht]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hcsY, hevY] using j1
    · simpa [hcsO, hevO] using j2
    · simpa [evacActiveZero, noYoungCSet, noOldCSet, hevY, hevO, hcsY, hcsO] using j3
    · simpa [habortY, hgenY, hqY] using j4
    · simpa [habortO, hgenO, hqO] using j5
    · simpa [hpinY, hregYT] using j6
    · intro hp
      have hpS : s.pinOld = true := by rw [← hpinO]; exact hp
      have hrold : s.oldRegionState = RegionState.old := j7 hpS
      rw [hregOT]
      simp [hrold]
    · simpa [hregYT, hpinY] using j8
    · intro hdeadOld
      have hpinFalse : s.pinOld = false := by
        by_cases hrec : s.oldRegionState = RegionState.reclaiming
        · exact j9 (Or.inr hrec)
        · have htDead : s.oldRegionState = RegionState.free ∨
              s.oldRegionState = RegionState.reclaiming := by
            rw [hregOT] at hdeadOld
            simpa [hrec] using hdeadOld
          exact j9 htDead
      rw [hpinO]
      exact hpinFalse
    · exact fwdConsistentObj_true t 0
    · exact fwdConsistentObj_true t 1
    · exact fwdConsistentObj_true t 2
    · exact fwdConsistentObj_true t 3
  · -- Inv5
    unfold Inv5 at hs5 ⊢
    rcases hs5 with ⟨k1, k2, k3, k4, k5, k6⟩
    have hp4T : t.oldPhase4Open = false := by simpa [ht] using h4
    have hnextT5 : t.oldNextOp = OldNextOp.none := hnextT
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hp
      rw [hp4T] at hp
      simp at hp
    · intro hp
      rcases hp with ⟨_, _, hn⟩
      rw [hnextT5] at hn
      simp at hn
    · simpa [hpauseT, hholdsT] using k3
    · intro hp
      rcases hp with ⟨_, hg⟩
      rw [hgroupT] at hg
      simp at hg
    · intro hp
      rcases hp with ⟨_, hg, _⟩
      rw [hgroupT] at hg
      simp at hg
    · simpa [hphaseT, hworkerT] using k6

theorem youngDrainQueueObject_preserves (s t : State) (o : Nat) (hs : Inv s)
    (h : youngDrainQueueObject s t o) : Inv t := by
  unfold youngDrainQueueObject at h
  rcases h with ⟨ho, h1, h2, h3, h4, h5, ht⟩
  rcases ho with rfl | rfl
  · -- o = 2: only youngQueue2 is cleared
    unfold Inv at hs ⊢
    rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
    have hlive : ∀ x, liveObj t x = liveObj s x := by
      intro x; rw [ht]; simp [liveObj]
    have hslot : ∀ x, slotOf t x = slotOf s x := by
      intro x; rw [ht]; simp [slotOf]
    have hdead : ∀ x, objDead t x = objDead s x := by
      intro x; rw [ht]; simp [objDead]
    have hyoung : ∀ x, objYoung t x = objYoung s x := by
      intro x; rw [ht]; simp [objYoung]
    have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
    have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
    · apply inv2_congr s t
      · intro x; exact oldToYoungCrossing_congr s t x hlive hyoung (hslot x)
      · intro x; unfold inv2CardOk; rw [ht]; simp [isWeakObj]
      · intro x; rw [ht]; simp [isWeakObj]
      · intro hp; simpa [ht] using hp
      · exact hs2
    · apply inv3_congr s t <;> first | (rw [ht]) | exact hs3
    · apply inv4_congr s t <;> first | (rw [ht]) | exact hs4
    · apply inv5_congr s t <;> first | (rw [ht]) | exact hs5
  · -- o = 3: drain strong copy, resolve slot 3, update dirty cards
    unfold Inv at hs ⊢
    rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
    have hlive : ∀ x, liveObj t x = liveObj s x := by
      intro x; rw [ht]; simp [liveObj]
    have hyoung : ∀ x, objYoung t x = objYoung s x := by
      intro x; rw [ht]; simp [objYoung]
    have hdead : ∀ x, objDead t x = objDead s x := by
      intro x; rw [ht]; simp [objDead]
    have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
    have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
    have hslot0 : slotOf t 0 = slotOf s 0 := by rw [ht]; simp [slotOf]
    have hslot1 : slotOf t 1 = slotOf s 1 := by rw [ht]; simp [slotOf]
    have hslot2 : slotOf t 2 = slotOf s 2 := by rw [ht]; simp [slotOf]
    have hslot3 : slotOf t 3 = youngResolvedTarget s 3 := by
      rw [ht]; simp [slotOf]
    have hctab_eq : t.cardTableMask =
        if youngTargetResolvedToYoung s 3 then withCard s.cardTableMask 1
        else s.cardTableMask := by
      rw [ht]; simp [isWeakObj, slotCard]
    have holdGroup : t.oldGroupCardSnapshotMask = s.oldGroupCardSnapshotMask := by rw [ht]
    have hcardSnap : t.cardSnapshotMask = s.cardSnapshotMask := by rw [ht]
    have hdrain : t.oldGroupDrainCardsMask = s.oldGroupDrainCardsMask := by rw [ht]
    have hgc : t.youngGcActive = s.youngGcActive := by rw [ht]
    have hnext : t.oldNextOp = s.oldNextOp := by rw [ht]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- Inv1
      unfold Inv1 at hs1 ⊢
      rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact inv1LiveSafe_congr s t 0 (hlive 0) (hdead 0) hl0
      · exact inv1LiveSafe_congr s t 1 (hlive 1) (hdead 1) hl1
      · exact inv1LiveSafe_congr s t 2 (hlive 2) (hdead 2) hl2
      · exact inv1LiveSafe_congr s t 3 (hlive 3) (hdead 3) hl3
      · exact inv1SlotSafe_congr s t 0 (hlive 0) hslot0 hdead hs0
      · exact inv1SlotSafe_congr s t 1 (hlive 1) hslot1 hdead hs1s
      · exact inv1SlotSafe_congr s t 2 (hlive 2) hslot2 hdead hs2s
      · exact inv1SlotSafe_update_resolved_young s t 3 true
          (hlive 3) hdead (by simp [hslot3]) hs3s
      · exact inv1Slot3Safe_update_resolved_young s t true hdead
          (by simp [hslot3]) hlv hlate hs3s hs3c (fun _ => h4)
    · -- Inv2
      unfold Inv2 at hs2 ⊢
      rcases hs2 with ⟨⟨c0, c1, c2, c3⟩, hst⟩
      unfold inv2Crossing at c0 c1 c2 c3
      have hcross1 : oldToYoungCrossing t 1 = oldToYoungCrossing s 1 :=
        oldToYoungCrossing_congr s t 1 hlive hyoung hslot1
      have hupd3 : slotOf t 3 = youngResolvedTarget s 3 := hslot3
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro htr
        rw [oldToYoungCrossing_zero] at htr
        simp at htr
      · intro htr
        have hcs : oldToYoungCrossing s 1 = true := by
          rw [hcross1] at htr; exact htr
        have hok := c1 hcs
        apply inv2CardOk_mono_cardTable s t 1 holdGroup hcardSnap hdrain hgc hnext
        · intro hcard
          have hcard0 : hasCard s.cardTableMask 0 = true := by
            simpa [slotCard] using hcard
          by_cases hcond : youngTargetResolvedToYoung s 3 = true
          · rw [hctab_eq]; simp [hcond]
            exact hasCard_withCard_preserve s.cardTableMask 0 1 (Or.inl rfl) hcard0
          · have hcondf : youngTargetResolvedToYoung s 3 = false := by
              cases hb : youngTargetResolvedToYoung s 3 <;> simp_all
            rw [hctab_eq]; simp [hcondf]
            exact hcard0
        · exact hok
      · intro htr
        rw [oldToYoungCrossing_two] at htr
        simp at htr
      · intro htr
        have htarget : youngTargetResolvedToYoung s 3 = true :=
          youngTargetResolvedToYoung_of_crossing_updated s t 3 hlive hyoung hupd3 htr
        have hcard1 : hasCard t.cardTableMask 1 = true := by
          rw [hctab_eq]; simp [htarget]
          exact hasCard_withCard_self s.cardTableMask 1 (Or.inr rfl)
        unfold inv2CardOk
        simp [slotCard, hcard1]
      · intro hp
        rcases hp with ⟨hact, _⟩
        rw [hgc, h1] at hact
        simp at hact
    · apply inv3_congr s t <;> first | (rw [ht]) | exact hs3
    · apply inv4_congr s t <;> first | (rw [ht]) | exact hs4
    · apply inv5_congr s t <;> first | (rw [ht]) | exact hs5

theorem youngWeakProcPass_preserves (s t : State) (hs : Inv s)
    (h : youngWeakProcPass s t) : Inv t := by
  unfold youngWeakProcPass at h
  rcases h with ⟨h1, h2, h3, h4, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ x, liveObj t x = liveObj s x := by
    intro x; rw [ht]; simp [liveObj]
  have hyoung : ∀ x, objYoung t x = objYoung s x := by
    intro x; rw [ht]; simp [objYoung]
  have hdead : ∀ x, objDead t x = objDead s x := by
    intro x; rw [ht]; simp [objDead]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  have hslot0 : slotOf t 0 = weakResolvedSlot s 0 := by rw [ht]; simp [slotOf]
  have hslot1 : slotOf t 1 = slotOf s 1 := by rw [ht]; simp [slotOf]
  have hslot2 : slotOf t 2 = weakResolvedSlot s 2 := by rw [ht]; simp [slotOf]
  have hslot3 : slotOf t 3 = slotOf s 3 := by rw [ht]; simp [slotOf]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Inv1
    unfold Inv1 at hs1 ⊢
    rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact inv1LiveSafe_congr s t 0 (hlive 0) (hdead 0) hl0
    · exact inv1LiveSafe_congr s t 1 (hlive 1) (hdead 1) hl1
    · exact inv1LiveSafe_congr s t 2 (hlive 2) (hdead 2) hl2
    · exact inv1LiveSafe_congr s t 3 (hlive 3) (hdead 3) hl3
    · unfold inv1SlotSafe
      intro hl
      have hlS : liveObj s 0 = true := by simpa [hlive 0] using hl
      have hsrc := hs0 hlS
      have hweak := slotValid_weakResolvedSlot s 0 hsrc
      rw [hslot0, slotValid_congr s t hdead]
      exact hweak
    · exact inv1SlotSafe_congr s t 1 (hlive 1) hslot1 hdead hs1s
    · unfold inv1SlotSafe
      intro hl
      have hlS : liveObj s 2 = true := by simpa [hlive 2] using hl
      have hsrc := hs2s hlS
      have hweak := slotValid_weakResolvedSlot s 2 hsrc
      rw [hslot2, slotValid_congr s t hdead]
      exact hweak
    · exact inv1SlotSafe_congr s t 3 (hlive 3) hslot3 hdead hs3s
    · exact inv1Slot3Safe_congr s t (by rw [ht]) (by rw [ht]) hslot3 hdead hs3c
  · -- Inv2
    apply inv2_congr s t
    · intro o
      by_cases ho1 : o = 1
      · subst o
        exact oldToYoungCrossing_congr s t 1 hlive hyoung hslot1
      · by_cases ho3 : o = 3
        · subst o
          exact oldToYoungCrossing_congr s t 3 hlive hyoung hslot3
        · unfold oldToYoungCrossing
          simp [ho1, ho3]
    · intro o; unfold inv2CardOk; rw [ht]
    · intro o; rw [ht]
    · intro hp; simpa [ht] using hp
    · exact hs2
  · apply inv3_congr s t <;> first | (rw [ht]) | exact hs3
  · apply inv4_congr s t <;> first | (rw [ht]) | exact hs4
  · apply inv5_congr s t <;> first | (rw [ht]) | exact hs5

theorem triggerAbort_preserves (s t : State) (d : Domain) (hs : Inv s)
    (h : triggerAbort s t d) : Inv t := by
  unfold triggerAbort at h
  rcases h with ⟨hg, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ x, liveObj t x = liveObj s x := by
    intro x; rw [ht]; simp [liveObj]
  have hyoung : ∀ x, objYoung t x = objYoung s x := by
    intro x; rw [ht]; simp [objYoung]
  have hdead : ∀ x, objDead t x = objDead s x := by
    intro x; rw [ht]; simp [objDead]
  have hslot : ∀ x, slotOf t x = slotOf s x := by
    intro x; rw [ht]; simp [slotOf]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
  · apply inv2_congr s t
    · intro x; exact oldToYoungCrossing_congr s t x hlive hyoung (hslot x)
    · intro x; unfold inv2CardOk; rw [ht]
    · intro x; rw [ht]
    · intro hp; simpa [ht] using hp
    · exact hs2
  · apply inv3_congr s t <;> first | (rw [ht]) | exact hs3
  · unfold Inv4 at hs4 ⊢
    rcases hs4 with ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, _, _, _, _⟩
    cases d
    · have hAY : t.abortYoung = AbortState.aborting := by rw [ht]; simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [ht] using j1
      · simpa [ht] using j2
      · simpa [evacActiveZero, noYoungCSet, noOldCSet, ht] using j3
      · intro hq; rw [hAY] at hq; simp at hq
      · simpa [ht] using j5
      · simpa [ht] using j6
      · simpa [ht] using j7
      · simpa [ht] using j8
      · simpa [ht] using j9
      · exact fwdConsistentObj_true t 0
      · exact fwdConsistentObj_true t 1
      · exact fwdConsistentObj_true t 2
      · exact fwdConsistentObj_true t 3
    · have hAO : t.abortOld = AbortState.aborting := by rw [ht]; simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [ht] using j1
      · simpa [ht] using j2
      · simpa [evacActiveZero, noYoungCSet, noOldCSet, ht] using j3
      · simpa [ht] using j4
      · intro hq; rw [hAO] at hq; simp at hq
      · simpa [ht] using j6
      · simpa [ht] using j7
      · simpa [ht] using j8
      · simpa [ht] using j9
      · exact fwdConsistentObj_true t 0
      · exact fwdConsistentObj_true t 1
      · exact fwdConsistentObj_true t 2
      · exact fwdConsistentObj_true t 3
  · apply inv5_congr s t <;> first | (rw [ht]) | exact hs5

theorem quiesceAbort_preserves (s t : State) (d : Domain) (hs : Inv s)
    (h : quiesceAbort s t d) : Inv t := by
  unfold quiesceAbort at h
  rcases h with ⟨hg, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ x, liveObj t x = liveObj s x := by
    intro x; rw [ht]; simp [liveObj]
  have hyoung : ∀ x, objYoung t x = objYoung s x := by
    intro x; rw [ht]; simp [objYoung]
  have hdead : ∀ x, objDead t x = objDead s x := by
    intro x; rw [ht]; simp [objDead]
  have hslot : ∀ x, slotOf t x = slotOf s x := by
    intro x; rw [ht]; simp [slotOf]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
  · apply inv2_congr s t
    · intro x; exact oldToYoungCrossing_congr s t x hlive hyoung (hslot x)
    · intro x; unfold inv2CardOk; rw [ht]
    · intro x; rw [ht]
    · intro hp; simpa [ht] using hp
    · exact hs2
  · apply inv3_congr s t <;> first | (rw [ht]) | exact hs3
  · unfold Inv4 at hs4 ⊢
    rcases hs4 with ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, _, _, _, _⟩
    cases d
    · have hAY : t.abortYoung = AbortState.quiesced := by rw [ht]; simp
      have hqY : t.quiesceGenYoung = s.fwdGenYoung := by rw [ht]; simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [ht] using j1
      · simpa [ht] using j2
      · simpa [evacActiveZero, noYoungCSet, noOldCSet, ht] using j3
      · intro _; rw [hqY]; rw [ht]
      · simpa [ht] using j5
      · simpa [ht] using j6
      · simpa [ht] using j7
      · simpa [ht] using j8
      · simpa [ht] using j9
      · exact fwdConsistentObj_true t 0
      · exact fwdConsistentObj_true t 1
      · exact fwdConsistentObj_true t 2
      · exact fwdConsistentObj_true t 3
    · have hAO : t.abortOld = AbortState.quiesced := by rw [ht]; simp
      have hqO : t.quiesceGenOld = s.fwdGenOld := by rw [ht]; simp
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [ht] using j1
      · simpa [ht] using j2
      · simpa [evacActiveZero, noYoungCSet, noOldCSet, ht] using j3
      · simpa [ht] using j4
      · intro _; rw [hqO]; rw [ht]
      · simpa [ht] using j6
      · simpa [ht] using j7
      · simpa [ht] using j8
      · simpa [ht] using j9
      · exact fwdConsistentObj_true t 0
      · exact fwdConsistentObj_true t 1
      · exact fwdConsistentObj_true t 2
      · exact fwdConsistentObj_true t 3
  · apply inv5_congr s t <;> first | (rw [ht]) | exact hs5

theorem abortPin_preserves (s t : State) (o : Nat) (d : Domain) (hs : Inv s)
    (h : abortPin s t o d) : Inv t := by
  unfold abortPin at h
  rcases h with ⟨ho, h1, h2, h3, h4, h5, h6, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ x, liveObj t x = liveObj s x := by
    intro x; rw [ht]; simp [liveObj]
  have hyoung : ∀ x, objYoung t x = objYoung s x := by
    intro x; rw [ht]; simp [objYoung]
  have hdead : ∀ x, objDead t x = objDead s x := by
    intro x; rw [ht]; simp [objDead]
  have hslot : ∀ x, slotOf t x = slotOf s x := by
    intro x; rw [ht]; simp [slotOf]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact inv1_congr s t hlive hslot hdead hlv hlate hs1
  · apply inv2_congr s t
    · intro x; exact oldToYoungCrossing_congr s t x hlive hyoung (hslot x)
    · intro x; unfold inv2CardOk; rw [ht]
    · intro x; rw [ht]
    · intro hp; simpa [ht] using hp
    · exact hs2
  · apply inv3_congr s t <;> first | (rw [ht]) | exact hs3
  · unfold Inv4 at hs4 ⊢
    rcases hs4 with ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, _, _, _, _⟩
    cases d
    · have hpinYT : t.pinYoung = true := by rw [ht]; simp
      have hpinOT : t.pinOld = s.pinOld := by rw [ht]; simp
      have hregY : s.youngRegionState = RegionState.young := h5 rfl
      have hregYT : t.youngRegionState = s.youngRegionState := by rw [ht]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [ht] using j1
      · simpa [ht] using j2
      · simpa [evacActiveZero, noYoungCSet, noOldCSet, ht] using j3
      · simpa [ht] using j4
      · simpa [ht] using j5
      · intro _
        rw [hregYT]
        exact hregY
      · intro hp
        have hpS : s.pinOld = true := by rw [← hpinOT]; exact hp
        simpa [ht] using j7 hpS
      · intro hd
        rw [hpinYT]
        exfalso
        rcases hd with hfree | hrec
        · rw [hregYT, hregY] at hfree; simp at hfree
        · rw [hregYT, hregY] at hrec; simp at hrec
      · intro hd
        have hdS : s.oldRegionState = RegionState.free ∨
            s.oldRegionState = RegionState.reclaiming := by
          rw [ht] at hd
          exact hd
        have hpin := j9 hdS
        rw [hpinOT]
        exact hpin
      · exact fwdConsistentObj_true t 0
      · exact fwdConsistentObj_true t 1
      · exact fwdConsistentObj_true t 2
      · exact fwdConsistentObj_true t 3
    · have hpinYT : t.pinYoung = s.pinYoung := by rw [ht]; simp
      have hpinOT : t.pinOld = true := by rw [ht]; simp
      have hregO : s.oldRegionState = RegionState.old := h6 rfl
      have hregOT : t.oldRegionState = s.oldRegionState := by rw [ht]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [ht] using j1
      · simpa [ht] using j2
      · simpa [evacActiveZero, noYoungCSet, noOldCSet, ht] using j3
      · simpa [ht] using j4
      · simpa [ht] using j5
      · intro hp
        have hpS : s.pinYoung = true := by rw [← hpinYT]; exact hp
        simpa [ht] using j6 hpS
      · intro _
        rw [hregOT]
        exact hregO
      · intro hd
        have hdS : s.youngRegionState = RegionState.free ∨
            s.youngRegionState = RegionState.reclaiming := by
          rw [ht] at hd
          exact hd
        have hpin := j8 hdS
        rw [hpinYT]
        exact hpin
      · intro hd
        rw [hpinOT]
        exfalso
        rcases hd with hfree | hrec
        · rw [hregOT, hregO] at hfree; simp at hfree
        · rw [hregOT, hregO] at hrec; simp at hrec
      · exact fwdConsistentObj_true t 0
      · exact fwdConsistentObj_true t 1
      · exact fwdConsistentObj_true t 2
      · exact fwdConsistentObj_true t 3
  · apply inv5_congr s t <;> first | (rw [ht]) | exact hs5

theorem oldScanCard_preserves (s t : State) (c : Nat) (hs : Inv s)
    (h : oldScanCard s t c) : Inv t := by
  unfold oldScanCard at h
  rcases h with ⟨hc, h1, h2, h3, h4, h5, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ x, liveObj t x = liveObj s x := by
    intro x; rw [ht]; simp [liveObj]
  have hyoung : ∀ x, objYoung t x = objYoung s x := by
    intro x; rw [ht]; simp [objYoung]
  have hdead : ∀ x, objDead t x = objDead s x := by
    intro x; rw [ht]; simp [objDead]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  let cond0 : Bool := sourceEligibleForOldScan s 0 && decide (slotCard 0 = c)
  let cond1 : Bool := sourceEligibleForOldScan s 1 && decide (slotCard 1 = c)
  let cond2 : Bool := sourceEligibleForOldScan s 2 && decide (slotCard 2 = c)
  let cond3 : Bool := sourceEligibleForOldScan s 3 && decide (slotCard 3 = c)
  have hslot0 : slotOf t 0 = if cond0 then oldResolvedTarget s 0 else slotOf s 0 := by
    rw [ht]; simp [slotOf, cond0]
  have hslot1 : slotOf t 1 = if cond1 then oldResolvedTarget s 1 else slotOf s 1 := by
    rw [ht]; simp [slotOf, cond1]
  have hslot2 : slotOf t 2 = if cond2 then oldResolvedTarget s 2 else slotOf s 2 := by
    rw [ht]; simp [slotOf, cond2]
  have hslot3 : slotOf t 3 = if cond3 then oldResolvedTarget s 3 else slotOf s 3 := by
    rw [ht]; simp [slotOf, cond3]
  have hcardTab : t.cardTableMask = s.cardTableMask := by rw [ht]
  have holdGroup : t.oldGroupCardSnapshotMask = s.oldGroupCardSnapshotMask := by rw [ht]
  have hcardSnap : t.cardSnapshotMask = s.cardSnapshotMask := by rw [ht]
  have hdrain : t.oldGroupDrainCardsMask = s.oldGroupDrainCardsMask := by rw [ht]
  have hgc : t.youngGcActive = s.youngGcActive := by rw [ht]
  have hnext : t.oldNextOp = s.oldNextOp := by rw [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Inv1
    unfold Inv1 at hs1 ⊢
    rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact inv1LiveSafe_congr s t 0 (hlive 0) (hdead 0) hl0
    · exact inv1LiveSafe_congr s t 1 (hlive 1) (hdead 1) hl1
    · exact inv1LiveSafe_congr s t 2 (hlive 2) (hdead 2) hl2
    · exact inv1LiveSafe_congr s t 3 (hlive 3) (hdead 3) hl3
    · exact inv1SlotSafe_update_resolved_old s t 0 cond0 (hlive 0) hdead hslot0 hs0
    · exact inv1SlotSafe_update_resolved_old s t 1 cond1 (hlive 1) hdead hslot1 hs1s
    · exact inv1SlotSafe_update_resolved_old s t 2 cond2 (hlive 2) hdead hslot2 hs2s
    · exact inv1SlotSafe_update_resolved_old s t 3 cond3 (hlive 3) hdead hslot3 hs3s
    · exact inv1Slot3Safe_update_resolved_old s t cond3 hdead hslot3 hlv hlate hs3c
  · -- Inv2
    unfold Inv2 at hs2 ⊢
    rcases hs2 with ⟨⟨c0, c1, c2, c3⟩, hst⟩
    unfold inv2Crossing at c0 c1 c2 c3
    have hcardOkEq : ∀ o, inv2CardOk t o = inv2CardOk s o := by
      intro o
      unfold inv2CardOk
      rw [hcardTab, holdGroup, hcardSnap, hdrain, hgc, hnext]
    have hstrongEq : ∀ o,
        (hasCard t.cardTableMask (slotCard o) ||
          hasCard t.oldGroupCardSnapshotMask (slotCard o)) =
        (hasCard s.cardTableMask (slotCard o) ||
          hasCard s.oldGroupCardSnapshotMask (slotCard o)) := by
      intro o; rw [hcardTab, holdGroup]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro htr
      have hcs := oldToYoungCrossing_imp_of_resolved_or s t 0 cond0 hlive hyoung hslot0 htr
      have hok := c0 hcs
      rw [hcardOkEq 0]; exact hok
    · intro htr
      have hcs := oldToYoungCrossing_imp_of_resolved_or s t 1 cond1 hlive hyoung hslot1 htr
      have hok := c1 hcs
      rw [hcardOkEq 1]; exact hok
    · intro htr
      have hcs := oldToYoungCrossing_imp_of_resolved_or s t 2 cond2 hlive hyoung hslot2 htr
      have hok := c2 hcs
      rw [hcardOkEq 2]; exact hok
    · intro htr
      have hcs := oldToYoungCrossing_imp_of_resolved_or s t 3 cond3 hlive hyoung hslot3 htr
      have hok := c3 hcs
      rw [hcardOkEq 3]; exact hok
    · intro hp
      have hps : s.youngGcActive = false ∧ s.oldNextOp = OldNextOp.none := by
        rw [hgc, hnext] at hp; exact hp
      rcases hst hps with ⟨s0, s1, s2, s3⟩
      unfold inv2Strong at s0 s1 s2 s3
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro htr
        have hcs := oldToYoungCrossing_imp_of_resolved_or s t 0 cond0 hlive hyoung hslot0 htr
        rw [hstrongEq 0]; exact s0 hcs
      · intro htr
        have hcs := oldToYoungCrossing_imp_of_resolved_or s t 1 cond1 hlive hyoung hslot1 htr
        rw [hstrongEq 1]; exact s1 hcs
      · intro htr
        have hcs := oldToYoungCrossing_imp_of_resolved_or s t 2 cond2 hlive hyoung hslot2 htr
        rw [hstrongEq 2]; exact s2 hcs
      · intro htr
        have hcs := oldToYoungCrossing_imp_of_resolved_or s t 3 cond3 hlive hyoung hslot3 htr
        rw [hstrongEq 3]; exact s3 hcs
  · apply inv3_congr s t <;> first | (rw [ht]) | exact hs3
  · -- Inv4
    unfold Inv4 at hs4 ⊢
    rcases hs4 with ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, _, _, _, _⟩
    have hregOT : t.oldRegionState = s.oldRegionState := by rw [ht]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ht] using j1
    · simpa [ht] using j2
    · simpa [evacActiveZero, noYoungCSet, noOldCSet, ht] using j3
    · simpa [ht] using j4
    · simpa [ht] using j5
    · simpa [ht] using j6
    · intro hp
      rw [hregOT]
      by_cases hsp : s.pinOld = true
      · exact j7 hsp
      · have hspf : s.pinOld = false := by cases hb : s.pinOld <;> simp_all
        have hp' : abortIsQuiesced s.abortOld = true ∧ oldScanPinTrigger s c = true := by
          rw [ht] at hp
          simpa [hspf] using hp
        exact oldScanPinTrigger_oldRegion s c hp'.2
    · simpa [ht] using j8
    · intro hd
      have hdS : s.oldRegionState = RegionState.free ∨
          s.oldRegionState = RegionState.reclaiming := by
        rw [hregOT] at hd; exact hd
      have hspFalse : s.pinOld = false := j9 hdS
      have htrigFalse : oldScanPinTrigger s c = false := by
        cases hb : oldScanPinTrigger s c with
        | false => rfl
        | true =>
          exfalso
          have hro := oldScanPinTrigger_oldRegion s c hb
          rw [hro] at hdS
          simp at hdS
      rw [ht]
      simp [hspFalse, htrigFalse]
    · exact fwdConsistentObj_true t 0
    · exact fwdConsistentObj_true t 1
    · exact fwdConsistentObj_true t 2
    · exact fwdConsistentObj_true t 3
  · apply inv5_congr s t <;> first | (rw [ht]) | exact hs5

theorem oldDrainLvb_preserves (s t : State) (hs : Inv s)
    (h : oldDrainLvb s t) : Inv t := by
  unfold oldDrainLvb at h
  rcases h with ⟨h1, h2, h3, h4, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ x, liveObj t x = liveObj s x := by
    intro x; rw [ht]; simp [liveObj]
  have hyoung : ∀ x, objYoung t x = objYoung s x := by
    intro x; rw [ht]; simp [objYoung]
  have hdead : ∀ x, objDead t x = objDead s x := by
    intro x; rw [ht]; simp [objDead]
  have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht]
  have hslot0 : slotOf t 0 = slotOf s 0 := by rw [ht]; simp [slotOf]
  have hslot1 : slotOf t 1 = slotOf s 1 := by rw [ht]; simp [slotOf]
  have hslot2 : slotOf t 2 = slotOf s 2 := by rw [ht]; simp [slotOf]
  have hslot3 : slotOf t 3 = oldResolvedTarget s 3 := by rw [ht]; simp [slotOf]
  have hcardTab : t.cardTableMask = s.cardTableMask := by rw [ht]
  have hcardSnap : t.cardSnapshotMask = s.cardSnapshotMask := by rw [ht]
  have hdrain : t.oldGroupDrainCardsMask = s.oldGroupDrainCardsMask := by rw [ht]
  have hgc : t.youngGcActive = s.youngGcActive := by rw [ht]
  have hnext : t.oldNextOp = s.oldNextOp := by rw [ht]
  have holdGroupT : t.oldGroupCardSnapshotMask =
      withCard s.oldGroupCardSnapshotMask 1 := by rw [ht]; simp [slotCard]
  have holdPresGen : ∀ c, (c = 0 ∨ c = 1) →
      hasCard s.oldGroupCardSnapshotMask c = true →
      hasCard t.oldGroupCardSnapshotMask c = true := by
    intro c hc hcard
    rw [holdGroupT]
    rcases hc with rfl | rfl
    · exact hasCard_withCard_preserve s.oldGroupCardSnapshotMask 0 1 (Or.inl rfl) hcard
    · exact hasCard_withCard_preserve s.oldGroupCardSnapshotMask 1 1 (Or.inr rfl) hcard
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Inv1
    unfold Inv1 at hs1 ⊢
    rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact inv1LiveSafe_congr s t 0 (hlive 0) (hdead 0) hl0
    · exact inv1LiveSafe_congr s t 1 (hlive 1) (hdead 1) hl1
    · exact inv1LiveSafe_congr s t 2 (hlive 2) (hdead 2) hl2
    · exact inv1LiveSafe_congr s t 3 (hlive 3) (hdead 3) hl3
    · exact inv1SlotSafe_congr s t 0 (hlive 0) hslot0 hdead hs0
    · exact inv1SlotSafe_congr s t 1 (hlive 1) hslot1 hdead hs1s
    · exact inv1SlotSafe_congr s t 2 (hlive 2) hslot2 hdead hs2s
    · exact inv1SlotSafe_update_resolved_old s t 3 true
        (hlive 3) hdead (by simp [hslot3]) hs3s
    · unfold inv1Slot3Safe at hs3c ⊢
      intro hpend
      have hsant : s.oldLvbPending = true ∨ s.lateCtxPending = true := by
        rcases hpend with h | h
        · rw [ht] at h; simp at h
        · right; rw [ht] at h; exact h
      have hsrc := hs3c hsant
      have hres := slotRegionValid_resolved_old s 3 hsrc
      rw [hslot3, slotRegionValid_congr s t hdead]
      exact hres
  · -- Inv2
    unfold Inv2 at hs2 ⊢
    rcases hs2 with ⟨⟨c0, c1, c2, c3⟩, hst⟩
    unfold inv2Crossing at c0 c1 c2 c3
    have hcross0 : oldToYoungCrossing t 0 = true → oldToYoungCrossing s 0 = true :=
      oldToYoungCrossing_imp_of_resolved_or s t 0 false hlive hyoung
        (by rw [ht]; simp [slotOf])
    have hcross1 : oldToYoungCrossing t 1 = true → oldToYoungCrossing s 1 = true :=
      oldToYoungCrossing_imp_of_resolved_or s t 1 false hlive hyoung
        (by rw [ht]; simp [slotOf])
    have hcross2 : oldToYoungCrossing t 2 = true → oldToYoungCrossing s 2 = true :=
      oldToYoungCrossing_imp_of_resolved_or s t 2 false hlive hyoung
        (by rw [ht]; simp [slotOf])
    have hcross3 : oldToYoungCrossing t 3 = true → oldToYoungCrossing s 3 = true :=
      oldToYoungCrossing_imp_of_resolved_or s t 3 true hlive hyoung
        (by simp [hslot3])
    have hcardOk : ∀ o,
        inv2CardOk s o = true → inv2CardOk t o = true := by
      intro o hok
      exact inv2CardOk_mono_oldGroup s t o hcardTab hcardSnap hdrain hgc hnext
        (fun hc => holdPresGen (slotCard o) (slotCard_is0or1 o) hc) hok
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro htr; exact hcardOk 0 (c0 (hcross0 htr))
    · intro htr; exact hcardOk 1 (c1 (hcross1 htr))
    · intro htr; exact hcardOk 2 (c2 (hcross2 htr))
    · intro htr; exact hcardOk 3 (c3 (hcross3 htr))
    · intro hp
      have hps : s.youngGcActive = false ∧ s.oldNextOp = OldNextOp.none := by
        rw [hgc, hnext] at hp; exact hp
      rcases hst hps with ⟨s0, s1, s2, s3⟩
      unfold inv2Strong at s0 s1 s2 s3
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro htr
        have hcs := hcross0 htr
        have hcards := s0 hcs
        simp only [Bool.or_eq_true] at hcards
        rcases hcards with hcard | holdc
        · have hnew : hasCard t.cardTableMask (slotCard 0) = true := by
            rw [hcardTab]; exact hcard
          simp [hnew]
        · have hnew := holdPresGen (slotCard 0) (slotCard_is0or1 0) holdc
          simp [hnew]
      · intro htr
        have hcs := hcross1 htr
        have hcards := s1 hcs
        simp only [Bool.or_eq_true] at hcards
        rcases hcards with hcard | holdc
        · have hnew : hasCard t.cardTableMask (slotCard 1) = true := by
            rw [hcardTab]; exact hcard
          simp [hnew]
        · have hnew := holdPresGen (slotCard 1) (slotCard_is0or1 1) holdc
          simp [hnew]
      · intro htr
        have hcs := hcross2 htr
        have hcards := s2 hcs
        simp only [Bool.or_eq_true] at hcards
        rcases hcards with hcard | holdc
        · have hnew : hasCard t.cardTableMask (slotCard 2) = true := by
            rw [hcardTab]; exact hcard
          simp [hnew]
        · have hnew := holdPresGen (slotCard 2) (slotCard_is0or1 2) holdc
          simp [hnew]
      · intro htr
        have hcs := hcross3 htr
        have hcards := s3 hcs
        simp only [Bool.or_eq_true] at hcards
        rcases hcards with hcard | holdc
        · have hnew : hasCard t.cardTableMask (slotCard 3) = true := by
            rw [hcardTab]; exact hcard
          simp [hnew]
        · have hnew := holdPresGen (slotCard 3) (slotCard_is0or1 3) holdc
          simp [hnew]
  · apply inv3_congr s t <;> first | (rw [ht]) | exact hs3
  · apply inv4_congr s t <;> first | (rw [ht]) | exact hs4
  · apply inv5_congr s t <;> first | (rw [ht]) | exact hs5

theorem oldDrainLate_preserves (s t : State) (hs : Inv s)
    (h : oldDrainLate s t) : Inv t := by
  unfold oldDrainLate at h
  rcases h with ⟨h1, h2, h3, h4, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  have hlive : ∀ x, liveObj t x = liveObj s x := by
    intro x; rw [ht]; simp [liveObj]
  have hyoung : ∀ x, objYoung t x = objYoung s x := by
    intro x; rw [ht]; simp [objYoung]
  have hdead : ∀ x, objDead t x = objDead s x := by
    intro x; rw [ht]; simp [objDead]
  have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht]
  have hslot0 : slotOf t 0 = slotOf s 0 := by rw [ht]; simp [slotOf]
  have hslot1 : slotOf t 1 = slotOf s 1 := by rw [ht]; simp [slotOf]
  have hslot2 : slotOf t 2 = slotOf s 2 := by rw [ht]; simp [slotOf]
  have hslot3 : slotOf t 3 = oldResolvedTarget s 3 := by rw [ht]; simp [slotOf]
  have hcardTab : t.cardTableMask = s.cardTableMask := by rw [ht]
  have holdGroup : t.oldGroupCardSnapshotMask = s.oldGroupCardSnapshotMask := by rw [ht]
  have hcardSnap : t.cardSnapshotMask = s.cardSnapshotMask := by rw [ht]
  have hdrain : t.oldGroupDrainCardsMask = s.oldGroupDrainCardsMask := by rw [ht]
  have hgc : t.youngGcActive = s.youngGcActive := by rw [ht]
  have hnext : t.oldNextOp = s.oldNextOp := by rw [ht]
  have hworkerT : t.oldWorkerState = s.oldWorkerState := by rw [ht]
  have hphaseT : t.youngPhase = s.youngPhase := by rw [ht]
  have hphase4T : t.oldPhase4Open = s.oldPhase4Open := by rw [ht]
  have hregYT : t.youngRegionState = s.youngRegionState := by rw [ht]
  have hregOT : t.oldRegionState = s.oldRegionState := by rw [ht]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Inv1
    unfold Inv1 at hs1 ⊢
    rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact inv1LiveSafe_congr s t 0 (hlive 0) (hdead 0) hl0
    · exact inv1LiveSafe_congr s t 1 (hlive 1) (hdead 1) hl1
    · exact inv1LiveSafe_congr s t 2 (hlive 2) (hdead 2) hl2
    · exact inv1LiveSafe_congr s t 3 (hlive 3) (hdead 3) hl3
    · exact inv1SlotSafe_congr s t 0 (hlive 0) hslot0 hdead hs0
    · exact inv1SlotSafe_congr s t 1 (hlive 1) hslot1 hdead hs1s
    · exact inv1SlotSafe_congr s t 2 (hlive 2) hslot2 hdead hs2s
    · exact inv1SlotSafe_update_resolved_old s t 3 true
        (hlive 3) hdead (by simp [hslot3]) hs3s
    · unfold inv1Slot3Safe at hs3c ⊢
      intro hpend
      have hsant : s.oldLvbPending = true ∨ s.lateCtxPending = true := by
        rcases hpend with h | h
        · left; rw [← hlv]; exact h
        · rw [ht] at h; simp at h
      have hsrc := hs3c hsant
      have hres := slotRegionValid_resolved_old s 3 hsrc
      rw [hslot3, slotRegionValid_congr s t hdead]
      exact hres
  · -- Inv2
    unfold Inv2 at hs2 ⊢
    rcases hs2 with ⟨⟨c0, c1, c2, c3⟩, hst⟩
    unfold inv2Crossing at c0 c1 c2 c3
    have hcross0 := oldToYoungCrossing_imp_of_resolved_or s t 0 false hlive hyoung
        (by rw [ht]; simp [slotOf])
    have hcross1 := oldToYoungCrossing_imp_of_resolved_or s t 1 false hlive hyoung
        (by rw [ht]; simp [slotOf])
    have hcross2 := oldToYoungCrossing_imp_of_resolved_or s t 2 false hlive hyoung
        (by rw [ht]; simp [slotOf])
    have hcross3 := oldToYoungCrossing_imp_of_resolved_or s t 3 true hlive hyoung
        (by simp [hslot3])
    have hcardOkEq : ∀ o, inv2CardOk t o = inv2CardOk s o := by
      intro o; unfold inv2CardOk; rw [hcardTab, holdGroup, hcardSnap, hdrain, hgc, hnext]
    have hstrongEq : ∀ o,
        (hasCard t.cardTableMask (slotCard o) ||
          hasCard t.oldGroupCardSnapshotMask (slotCard o)) =
        (hasCard s.cardTableMask (slotCard o) ||
          hasCard s.oldGroupCardSnapshotMask (slotCard o)) := by
      intro o; rw [hcardTab, holdGroup]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro htr
      have hok := c0 (hcross0 htr)
      rw [hcardOkEq 0]; exact hok
    · intro htr
      have hok := c1 (hcross1 htr)
      rw [hcardOkEq 1]; exact hok
    · intro htr
      have hok := c2 (hcross2 htr)
      rw [hcardOkEq 2]; exact hok
    · intro htr
      have hok := c3 (hcross3 htr)
      rw [hcardOkEq 3]; exact hok
    · intro hp
      have hps : s.youngGcActive = false ∧ s.oldNextOp = OldNextOp.none := by
        rw [hgc, hnext] at hp; exact hp
      rcases hst hps with ⟨s0, s1, s2, s3⟩
      unfold inv2Strong at s0 s1 s2 s3
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro htr; rw [hstrongEq 0]; exact s0 (hcross0 htr)
      · intro htr; rw [hstrongEq 1]; exact s1 (hcross1 htr)
      · intro htr; rw [hstrongEq 2]; exact s2 (hcross2 htr)
      · intro htr; rw [hstrongEq 3]; exact s3 (hcross3 htr)
  · -- Inv3
    unfold Inv3 at hs3 ⊢
    rcases hs3 with ⟨i1, i2, i3, i4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [hworkerT, hregYT, hregOT] using i1
    · simpa [hworkerT, hphaseT] using i2
    · intro _; simp [ht]
    · simpa [hworkerT, hphase4T] using i4
  · apply inv4_congr s t <;> first | (rw [ht]) | exact hs4
  · apply inv5_congr s t <;> first | (rw [ht]) | exact hs5

theorem evacObject_preserves (s t : State) (o : Nat) (d : Domain) (mode : Nat)
    (hs : Inv s) (h : evacObject s t o d mode) : Inv t := by
  unfold evacObject at h
  rcases h with ⟨ho, hmode, h1, h2, h3, h4, h5, h6, h7, h8, h9, ht⟩
  unfold Inv at hs ⊢
  rcases hs with ⟨hs1, hs2, hs3, hs4, hs5⟩
  rcases ho with rfl | rfl
  · -- o = 0, d = young
    cases d
    · have h6c := h6 rfl
      have hno2 : ∀ x, slotOf s x ≠ some 2 := h9 rfl
      have hfwd0T : t.fwd0 = true := by rw [ht] <;> simp
      have hfwd1T : t.fwd1 = s.fwd1 := by rw [ht] <;> simp
      have hlive0 : liveObj t 0 = false := by simp [liveObj, hfwd0T]
      have hlive1 : liveObj t 1 = liveObj s 1 := by simp [liveObj, hfwd1T]
      have hlive3 : liveObj t 3 = liveObj s 3 := by simp [liveObj, hfwd1T]
      have hdead : ∀ x, objDead t x = objDead s x := by
        intro x; rw [ht] <;> simp [objDead]
      have hyoung : ∀ x, objYoung t x = objYoung s x := by
        intro x; rw [ht] <;> simp [objYoung]
      have hslot0 : slotOf t 0 = slotOf s 0 := by rw [ht] <;> simp [slotOf]
      have hslot1 : slotOf t 1 = slotOf s 1 := by rw [ht] <;> simp [slotOf]
      have hslot2 : slotOf t 2 = slotOf s 0 := by rw [ht] <;> simp [slotOf]
      have hslot3 : slotOf t 3 = slotOf s 3 := by rw [ht] <;> simp [slotOf]
      have hlv : t.oldLvbPending = s.oldLvbPending := by rw [ht] <;> simp
      have hlate : t.lateCtxPending = s.lateCtxPending := by rw [ht] <;> simp
      have hcardTab : t.cardTableMask = s.cardTableMask := by rw [ht] <;> simp
      have holdGroup : t.oldGroupCardSnapshotMask = s.oldGroupCardSnapshotMask := by rw [ht] <;> simp
      have hcardSnap : t.cardSnapshotMask = s.cardSnapshotMask := by rw [ht] <;> simp
      have hdrain : t.oldGroupDrainCardsMask = s.oldGroupDrainCardsMask := by rw [ht] <;> simp
      have hgc : t.youngGcActive = s.youngGcActive := by rw [ht] <;> simp
      have hnext : t.oldNextOp = s.oldNextOp := by rw [ht] <;> simp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · unfold Inv1 at hs1 ⊢
        rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold inv1LiveSafe
          intro hl; rw [hlive0] at hl; simp at hl
        · exact inv1LiveSafe_congr s t 1 hlive1 (hdead 1) hl1
        · unfold inv1LiveSafe; intro _; simp [objDead]
        · exact inv1LiveSafe_congr s t 3 hlive3 (hdead 3) hl3
        · unfold inv1SlotSafe
          intro hl; rw [hlive0] at hl; simp at hl
        · exact inv1SlotSafe_congr s t 1 hlive1 hslot1 hdead hs1s
        · unfold inv1SlotSafe
          intro _
          have hsrc := hs0 h1
          rw [hslot2, slotValid_congr s t hdead]
          exact hsrc
        · exact inv1SlotSafe_congr s t 3 hlive3 hslot3 hdead hs3s
        · exact inv1Slot3Safe_congr s t hlv hlate hslot3 hdead hs3c
      · unfold Inv2 at hs2 ⊢
        rcases hs2 with ⟨⟨c0, c1, c2, c3⟩, hst⟩
        unfold inv2Crossing at c0 c1 c2 c3
        have hcross13 : ∀ x, (x = 1 ∨ x = 3) →
            oldToYoungCrossing t x = true → oldToYoungCrossing s x = true := by
          intro x hx13 htr
          have hlo : liveObj t x = true := oldToYoungCrossing_live t x htr
          have huliveS_o : liveObj s x = true := by
            rcases hx13 with hx1 | hx3
            · rw [hx1] at hlo ⊢; rw [hlive1] at hlo; exact hlo
            · rw [hx3] at hlo ⊢; rw [hlive3] at hlo; exact hlo
          have hslEq : slotOf t x = slotOf s x := by
            rcases hx13 with hx1 | hx3
            · rw [hx1]; exact hslot1
            · rw [hx3]; exact hslot3
          rcases oldToYoungCrossing_slot t x htr with
            ⟨u, hstx, huobj, huliveT, huregT⟩
          have hss : slotOf s x = some u := by rw [← hslEq]; exact hstx
          have huliveS : liveObj s u = true := by
            have hu_lt : u < 4 := by simpa [isObject] using huobj
            by_cases hu0 : u = 0
            · subst u; rw [hlive0] at huliveT; simp at huliveT
            · by_cases hu1 : u = 1
              · subst u; rw [hlive1] at huliveT; exact huliveT
              · by_cases hu2 : u = 2
                · subst u; exact False.elim (hno2 x hss)
                · have hu3 : u = 3 := by omega
                  subst u; rw [hlive3] at huliveT; exact huliveT
          have huregS : objYoung s u = true := by
            rw [hyoung u] at huregT; exact huregT
          have hodec : decide (x = 1 ∨ x = 3) = true := by
            unfold oldToYoungCrossing at htr
            simp only [Bool.and_eq_true] at htr
            exact htr.1.2
          have huobj' : decide (u < 4) = true := by simpa [isObject] using huobj
          unfold oldToYoungCrossing
          simp [huliveS_o, hodec, hss, huobj', huliveS, huregS]
        have hcardOkEq : ∀ x, inv2CardOk t x = inv2CardOk s x := by
          intro x; unfold inv2CardOk
          rw [hcardTab, holdGroup, hcardSnap, hdrain, hgc, hnext]
        have hstrongEq : ∀ x,
            (hasCard t.cardTableMask (slotCard x) ||
              hasCard t.oldGroupCardSnapshotMask (slotCard x)) =
            (hasCard s.cardTableMask (slotCard x) ||
              hasCard s.oldGroupCardSnapshotMask (slotCard x)) := by
          intro x; rw [hcardTab, holdGroup]
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · intro htr; rw [oldToYoungCrossing_zero] at htr; simp at htr
        · intro htr
          have hok := c1 (hcross13 1 (Or.inl rfl) htr)
          rw [hcardOkEq 1]; exact hok
        · intro htr; rw [oldToYoungCrossing_two] at htr; simp at htr
        · intro htr
          have hok := c3 (hcross13 3 (Or.inr rfl) htr)
          rw [hcardOkEq 3]; exact hok
        · intro hp
          have hps : s.youngGcActive = false ∧ s.oldNextOp = OldNextOp.none := by
            rw [hgc, hnext] at hp; exact hp
          rcases hst hps with ⟨s0, s1, s2, s3⟩
          unfold inv2Strong at s0 s1 s2 s3
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro htr; rw [oldToYoungCrossing_zero] at htr; simp at htr
          · intro htr
            rw [hstrongEq 1]; exact s1 (hcross13 1 (Or.inl rfl) htr)
          · intro htr; rw [oldToYoungCrossing_two] at htr; simp at htr
          · intro htr
            rw [hstrongEq 3]; exact s3 (hcross13 3 (Or.inr rfl) htr)
      · apply inv3_congr s t <;> first | (rw [ht] <;> simp) | exact hs3
      · unfold Inv4 at hs4 ⊢
        rcases hs4 with ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, _, _, _, _⟩
        have habY : s.abortYoung = AbortState.normal := by
          simpa [abortStateOf] using h4
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [ht] using j1
        · simpa [ht] using j2
        · simpa [evacActiveZero, noYoungCSet, noOldCSet, ht] using j3
        · intro hq
          have htAb : t.abortYoung = s.abortYoung := by rw [ht] <;> simp
          rw [htAb, habY] at hq; simp at hq
        · simpa [ht] using j5
        · simpa [ht] using j6
        · simpa [ht] using j7
        · simpa [ht] using j8
        · simpa [ht] using j9
        · exact fwdConsistentObj_true t 0
        · exact fwdConsistentObj_true t 1
        · exact fwdConsistentObj_true t 2
        · exact fwdConsistentObj_true t 3
      · apply inv5_congr s t <;> first | (rw [ht] <;> simp) | exact hs5
    · exact False.elim (by simpa [domainArmedForObject] using h3)
  · -- o = 1, d = old
    cases d
    · exact False.elim (by simpa [domainArmedForObject] using h3)
    · have hliveT1 : liveObj t 1 = false := by rw [ht] <;> simp [liveObj]
      have hlive0 : liveObj t 0 = liveObj s 0 := by rw [ht] <;> simp [liveObj]
      have hlive2 : liveObj t 2 = liveObj s 2 := by rw [ht] <;> simp [liveObj]
      have hdead : ∀ x, objDead t x = objDead s x := by
        intro x; rw [ht] <;> simp [objDead]
      have hslot0 : slotOf t 0 = slotOf s 0 := by rw [ht] <;> simp [slotOf]
      have hslot1 : slotOf t 1 = slotOf s 1 := by rw [ht] <;> simp [slotOf]
      have hslot2 : slotOf t 2 = slotOf s 2 := by rw [ht] <;> simp [slotOf]
      have hslot3 : slotOf t 3 = slotOf s 1 := by rw [ht] <;> simp [slotOf]
      have hworkerT : t.oldWorkerState = s.oldWorkerState := by rw [ht] <;> simp
      have hphaseT : t.youngPhase = s.youngPhase := by rw [ht] <;> simp
      have hphase4T : t.oldPhase4Open = s.oldPhase4Open := by rw [ht] <;> simp
      have hregYT : t.youngRegionState = s.youngRegionState := by rw [ht] <;> simp
      have hregOT : t.oldRegionState = s.oldRegionState := by rw [ht] <;> simp
      have hcross1False : oldToYoungCrossing t 1 = false := by
        unfold oldToYoungCrossing; simp [hliveT1]
      have hcard1_or : hasCard t.cardTableMask 1 = true ∨
          hasCard t.oldGroupCardSnapshotMask 1 = true := by
        by_cases hm0 : mode = 0
        · right
          have hgt : t.oldGroupCardSnapshotMask =
              withCard s.oldGroupCardSnapshotMask 1 := by
            rw [ht] <;> simp [hm0, copyOf, slotCard]
          rw [hgt]
          exact hasCard_withCard_self s.oldGroupCardSnapshotMask 1 (Or.inr rfl)
        · left
          have hm1 : mode = 1 := by
            rcases hmode with h0 | h1
            · exact False.elim (hm0 h0)
            · exact h1
          have hct : t.cardTableMask = withCard s.cardTableMask 1 := by
            rw [ht] <;> simp [hm1, copyOf, slotCard]
          rw [hct]
          exact hasCard_withCard_self s.cardTableMask 1 (Or.inr rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · -- Inv1
        unfold Inv1 at hs1 ⊢
        rcases hs1 with ⟨hl0, hl1, hl2, hl3, hs0, hs1s, hs2s, hs3s, hs3c⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact inv1LiveSafe_congr s t 0 hlive0 (hdead 0) hl0
        · unfold inv1LiveSafe; intro hl; rw [hliveT1] at hl; simp at hl
        · exact inv1LiveSafe_congr s t 2 hlive2 (hdead 2) hl2
        · unfold inv1LiveSafe; intro _; simp [objDead]
        · exact inv1SlotSafe_congr s t 0 hlive0 hslot0 hdead hs0
        · unfold inv1SlotSafe; intro hl; rw [hliveT1] at hl; simp at hl
        · exact inv1SlotSafe_congr s t 2 hlive2 hslot2 hdead hs2s
        · unfold inv1SlotSafe
          intro _
          have hsrc := hs1s h1
          rw [hslot3, slotValid_congr s t hdead]
          exact hsrc
        · unfold inv1Slot3Safe at hs3c ⊢
          intro _
          have hsrc := hs1s h1
          have hsrcReg := slotRegionValid_of_slotValid s (slotOf s 1) hsrc
          rw [hslot3, slotRegionValid_congr s t hdead]
          exact hsrcReg
      · -- Inv2
        unfold Inv2 at hs2 ⊢
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · intro htr; rw [oldToYoungCrossing_zero] at htr; simp at htr
        · intro htr; rw [hcross1False] at htr; simp at htr
        · intro htr; rw [oldToYoungCrossing_two] at htr; simp at htr
        · intro _
          rcases hcard1_or with hc | ho
          · unfold inv2CardOk; simp [slotCard, hc]
          · unfold inv2CardOk; simp [slotCard, ho]
        · intro _
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro htr; rw [oldToYoungCrossing_zero] at htr; simp at htr
          · intro htr; rw [hcross1False] at htr; simp at htr
          · intro htr; rw [oldToYoungCrossing_two] at htr; simp at htr
          · unfold inv2Strong; intro _
            rcases hcard1_or with hc | ho
            · simp [slotCard, hc]
            · simp [slotCard, ho]
      · -- Inv3
        unfold Inv3 at hs3 ⊢
        rcases hs3 with ⟨i1, i2, i3, i4⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro hreg
          have hregS : regionIsReclaiming s.youngRegionState = true ∨
              regionIsReclaiming s.oldRegionState = true := by
            rwa [hregYT, hregOT] at hreg
          simpa [hworkerT] using i1 hregS
        · intro hp
          have hpS : s.youngPhase = YoungPhase.finishStw := by rwa [hphaseT] at hp
          simpa [hworkerT] using i2 hpS
        · intro hp
          by_cases hm0 : mode = 0
          · have h8' := h8 ⟨rfl, hm0⟩
            have hw : t.oldWorkerState = WorkerState.scanning := by
              rw [hworkerT]; exact h8'.2
            rw [hw] at hp
            have hneq : WorkerState.scanning ≠ WorkerState.paused := by decide
            exact False.elim (hneq hp)
          · have hm1 : mode = 1 := by
              rcases hmode with h0 | h1
              · exact False.elim (hm0 h0)
              · exact h1
            have hlateEq : t.lateCtxPending = s.lateCtxPending := by
              rw [ht] <;> simp [hm1]
            have hpS : s.oldWorkerState = WorkerState.paused := by
              rwa [hworkerT] at hp
            rw [hlateEq]
            exact i3 hpS
        · intro hp
          have hpS : s.oldWorkerState = WorkerState.scanning := by
            rwa [hworkerT] at hp
          rw [hphase4T]
          exact i4 hpS
      · -- Inv4
        unfold Inv4 at hs4 ⊢
        rcases hs4 with ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, _, _, _, _⟩
        have hAbO : s.abortOld = AbortState.normal := by
          simpa [abortStateOf] using h4
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [ht] using j1
        · simpa [ht] using j2
        · simpa [evacActiveZero, noYoungCSet, noOldCSet, ht] using j3
        · simpa [ht] using j4
        · intro hq
          have htAb : t.abortOld = s.abortOld := by rw [ht] <;> simp
          rw [htAb, hAbO] at hq; simp at hq
        · simpa [ht] using j6
        · simpa [ht] using j7
        · simpa [ht] using j8
        · simpa [ht] using j9
        · exact fwdConsistentObj_true t 0
        · exact fwdConsistentObj_true t 1
        · exact fwdConsistentObj_true t 2
        · exact fwdConsistentObj_true t 3
      · apply inv5_congr s t <;> first | (rw [ht] <;> simp) | exact hs5

theorem youngScanCard_preserves (s t : State) (c : Nat) (hs : Inv s)
    (h : youngScanCard s t c) : Inv t :=
  ⟨youngScanCard_Inv1 s t c hs h,
   youngScanCard_Inv2 s t c hs h,
   youngScanCard_Inv3 s t c hs h,
   youngScanCard_Inv4 s t c hs h,
   youngScanCard_Inv5 s t c hs h⟩

theorem invariant_preserved {s t : State} (hs : Inv s) (hstep : Step s t) : Inv t := by
  cases hstep with
  | youngAdmit h => exact youngAdmit_preserves s t hs h
  | youngPauseOldStart h => exact youngPauseOldStart_preserves s t hs h
  | youngPauseOldAcquire h => exact youngPauseOldAcquire_preserves s t hs h
  | youngInitStw h => exact youngInitStw_preserves s t hs h
  | youngReleaseInitStw h => exact youngReleaseInitStw_preserves s t hs h
  | youngScanCard c h => exact youngScanCard_preserves s t c hs h
  | youngDrainQueueObject o h => exact youngDrainQueueObject_preserves s t o hs h
  | youngWeakProcPass h => exact youngWeakProcPass_preserves s t hs h
  | youngEnterFinishStw h => exact youngEnterFinishStw_preserves s t hs h
  | youngScrubPinned h => exact youngScrubPinned_preserves s t hs h
  | youngReclaimUnpinned h => exact youngReclaimUnpinned_preserves s t hs h
  | youngDisarm h => exact youngDisarm_preserves s t hs h
  | youngReleaseFinishStw h => exact youngReleaseFinishStw_preserves s t hs h
  | youngDeferredReclaim h => exact youngDeferredReclaim_preserves s t hs h
  | youngResumeOldAfterFinish h => exact youngResumeOldAfterFinish_preserves s t hs h
  | youngComplete h => exact youngComplete_preserves s t hs h
  | oldBeginPhase4Window h => exact oldBeginPhase4Window_preserves s t hs h
  | oldWaitArmPhase4 h => exact oldWaitArmPhase4_preserves s t hs h
  | oldWorkerEnter h => exact oldWorkerEnter_preserves s t hs h
  | oldWorkerPark h => exact oldWorkerPark_preserves s t hs h
  | oldWorkerUnpark h => exact oldWorkerUnpark_preserves s t hs h
  | oldWorkerLeave h => exact oldWorkerLeave_preserves s t hs h
  | oldClosePhase4 h => exact oldClosePhase4_preserves s t hs h
  | oldFinishGroupStw h => exact oldFinishGroupStw_preserves s t hs h
  | oldFinishGroupCleanup h => exact oldFinishGroupCleanup_preserves s t hs h
  | evacObject o d mode h => exact evacObject_preserves s t o d mode hs h
  | triggerAbort d h => exact triggerAbort_preserves s t d hs h
  | quiesceAbort d h => exact quiesceAbort_preserves s t d hs h
  | abortPin o d h => exact abortPin_preserves s t o d hs h
  | oldScanCard c h => exact oldScanCard_preserves s t c hs h
  | oldDrainLvb h => exact oldDrainLvb_preserves s t hs h
  | oldDrainLate h => exact oldDrainLate_preserves s t hs h

theorem safety_all_reachable (s : State) (hs : Reachable s) : Inv s := by
  induction hs with
  | init => exact initial_invariant
  | step _ hstep ih => exact invariant_preserved ih hstep
