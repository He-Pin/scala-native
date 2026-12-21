---- MODULE HelixConcurrentGC ----
(*
  Formal safety model for concurrent Young GC during an active Old Group
  evacuation cycle (Old Phase 4.2 / 4.3 / 4.3b) in Helix GC.

  The state space is deliberately compact (scalar flags, 2-bit card masks,
  4 objects / 4 regions / 2 cards / 1 Old worker) while retaining the real
  protocol structure and C linearization points:

  1. Admission gate: `youngGcBlocked` + seq_cst `youngGcActive` CAS,
     Old Init/Final-Mark and Init/Finish-Group blocking windows.
  2. Old Phase 4 worker rendezvous: `oldPauseRequested` /
     `youngHoldsOldPause`, worker enters/pauses only at safe boundaries after
     draining private lateCtx (`OldDrainLate`).
  3. Independent `oldGroupCardSnapshot` swap at Init-Group-g, Young union
     scanning of `cardSnapshot \/ oldGroupCardSnapshot` (Young only clears
     its own snapshot), Finish-Group swap to `oldGroupDrainCards` and merge.
  4. Dual-domain `evacActive` bitmask, dual-domain abort state machine
     (`abortYoung` / `abortOld` with `fwdGen` vs `quiesceGen` proving zero
     forwarding installation after QUIESCED), dual-domain cycle pins
     (`pinYoung` / `pinOld`).
  5. Bidirectional cross-generation closure: `YoungScanCard` resolves both
     HELIX_CSET_YOUNG and HELIX_CSET_OLD targets, redirected Old forwarded-
     shell slots map to the canonical copy (cross-card SlotCard mapping) and
     dirty the copy card; `YoungDrainQueueObject` / `YoungWeakProcPass` close
     Window B and WeakReference referents; `OldScanCard` / `OldDrainLvb` /
     `OldDrainLate` close Old Phase 4.3 / 4.3b outgoing slots; Finish-Young
     fixed point drains all queues before reclamation.

  Object layout:
    0 = live Young WeakReference, referent slot -> Old Group object 1
    1 = live Old Group strong object, slot -> Young object 0
    2 = Young Survivor copy of object 0 (slot intentionally on other card)
    3 = Old To-Space copy of object 1 (slot intentionally on other card)
    SlotCard(s) = 1 for s in {0,3}, 0 for s in {1,2}: forwarding an Old shell
    and scanning its source card maps [loOff, hiOff) onto the canonical copy
    whose SlotCard differs (cross-card array/object redirect).
*)

EXTENDS Integers

CONSTANTS
  \* @type: Int;
  NumRegions,
  \* @type: Int;
  NumObjects,
  \* @type: Int;
  NumCards,
  \* @type: Int;
  NumWorkers

\* @type: Set(Int);
Regions == 0 .. NumRegions - 1
\* @type: Set(Int);
Objects == 0 .. NumObjects - 1
\* @type: Set(Int);
Cards == 0 .. NumCards - 1
\* @type: Set(Int);
Domains == 0 .. 1

\* @type: Int;
R_FREE == 0
\* @type: Int;
R_YOUNG == 1
\* @type: Int;
R_OLD == 2
\* @type: Int;
R_RECLAIMING == 3

\* @type: Int;
C_NONE == 0
\* @type: Int;
C_YOUNG == 1
\* @type: Int;
C_OLD == 2

\* @type: Int;
D_YOUNG == 0
\* @type: Int;
D_OLD == 1

\* @type: Int;
A_NORMAL == 0
\* @type: Int;
A_ABORTING == 1
\* @type: Int;
A_QUIESCED == 2

\* @type: Int;
EV_YOUNG == 1
\* @type: Int;
EV_OLD == 2

\* @type: Int;
OP_NONE == 0
\* @type: Int;
OP_INIT_GROUP == 1
\* @type: Int;
OP_FINISH_GROUP == 2
\* @type: Int;
OP_FINISH_CLEANUP == 3

\* @type: Int;
W_INACTIVE == 0
\* @type: Int;
W_SCANNING == 1
\* @type: Int;
W_PAUSED == 2

\* @type: Int;
YP_IDLE == 0
\* @type: Int;
YP_INIT_STW == 1
\* @type: Int;
YP_CONCURRENT == 2
\* @type: Int;
YP_FINISH_STW == 3
\* @type: Int;
YP_DEFERRED_RECLAIM == 4

\* Object / card geometry
\* @type: (Int) => Int;
SlotCard(s) == IF s = 0 \/ s = 3 THEN 1 ELSE 0
\* @type: (Int) => Int;
CopyOf(o) == o + 2
\* @type: (Int) => Bool;
IsWeakObj(o) == o = 0 \/ o = 2
\* @type: (Int) => Int;
ObjRegion(o) ==
  IF o = 0 THEN 0 ELSE IF o = 1 THEN 1 ELSE IF o = 2 THEN 2 ELSE 3
\* @type: (Int) => Int;
CardBit(c) == IF c = 0 THEN 1 ELSE 2
\* @type: (Int, Int) => Bool;
HasCard(t, c) == IF c = 0 THEN t \in {1, 3} ELSE t \in {2, 3}
\* @type: (Int, Int) => Int;
OrMask(a, b) ==
  IF (HasCard(a, 0) \/ HasCard(b, 0))
  THEN (IF HasCard(a, 1) \/ HasCard(b, 1) THEN 3 ELSE 1)
  ELSE (IF HasCard(a, 1) \/ HasCard(b, 1) THEN 2 ELSE 0)
\* @type: (Int, Int) => Int;
WithCard(t, c) == IF HasCard(t, c) THEN t ELSE t + CardBit(c)
\* @type: (Int, Int) => Int;
WithoutCard(t, c) == IF HasCard(t, c) THEN t - CardBit(c) ELSE t
\* @type: (Int) => Int;
YoungBitMask(x) == IF x = 1 \/ x = 3 THEN x - 1 ELSE x
\* @type: (Int) => Int;
OldBitMask(x) == IF x = 2 \/ x = 3 THEN x - 2 ELSE x
\* @type: (Int) => Int;
SetYoungBitMask(x) == IF x = 0 \/ x = 2 THEN x + 1 ELSE x
\* @type: (Int) => Int;
SetOldBitMask(x) == IF x = 0 \/ x = 1 THEN x + 2 ELSE x

\* ---------------------------------------------------------------------------
\* State variables
\* ---------------------------------------------------------------------------
VARIABLES
  \* @type: Int;
  youngRegionState,
  \* @type: Int;
  oldRegionState,
  \* @type: Bool;
  csetYoung,
  \* @type: Bool;
  csetOld,
  \* @type: Int;
  evacActive,
  \* @type: Bool;
  pinYoung,
  \* @type: Bool;
  pinOld,
  \* @type: Int;
  abortYoung,
  \* @type: Int;
  abortOld,
  \* @type: Int;
  fwdGenYoung,
  \* @type: Int;
  fwdGenOld,
  \* @type: Int;
  quiesceGenYoung,
  \* @type: Int;
  quiesceGenOld,
  \* @type: Bool;
  fwd0,
  \* @type: Bool;
  fwd1,
  \* @type: Int -> Int;
  slotTarget,
  \* @type: Int;
  cardTableMask,
  \* @type: Int;
  cardSnapshotMask,
  \* @type: Int;
  oldGroupCardSnapshotMask,
  \* @type: Int;
  oldDeltaCardsMask,
  \* @type: Int;
  oldGroupDrainCardsMask,
  \* @type: Bool;
  youngQueue2,
  \* @type: Bool;
  youngQueue3,
  \* @type: Bool;
  oldLvbPending,
  \* @type: Bool;
  lateCtxPending,
  \* @type: Int;
  youngScannedMask,
  \* @type: Int;
  oldScannedMask,
  \* @type: Bool;
  youngWeakProcDone,
  \* @type: Bool;
  youngGcBlocked,
  \* @type: Bool;
  youngGcActive,
  \* @type: Bool;
  oldGcActive,
  \* @type: Bool;
  oldGroupEvacActive,
  \* @type: Bool;
  youngHoldsOldPause,
  \* @type: Bool;
  oldPauseRequested,
  \* @type: Int;
  oldNextOp,
  \* @type: Bool;
  oldPhase4Open,
  \* @type: Bool;
  oldDriverManaged,
  \* @type: Int;
  oldWorkerState,
  \* @type: Int;
  youngPhase

\* ---------------------------------------------------------------------------
\* Derived state
\* ---------------------------------------------------------------------------
\* @type: (Int) => Int;
RegionState(r) ==
  IF r = 0 THEN youngRegionState
  ELSE IF r = 1 THEN oldRegionState
  ELSE IF r = 2 THEN R_YOUNG
  ELSE R_OLD

\* @type: (Int) => Int;
CsetTag(r) ==
  IF r = 0 /\ csetYoung THEN C_YOUNG
  ELSE IF r = 1 /\ csetOld THEN C_OLD
  ELSE C_NONE

\* @type: (Int) => Int;
FwdOf(o) ==
  IF o = 0 /\ fwd0 THEN 2
  ELSE IF o = 1 /\ fwd1 THEN 3
  ELSE -1

\* @type: (Int) => Bool;
LiveObj(o) ==
  IF o = 0 THEN ~fwd0
  ELSE IF o = 1 THEN ~fwd1
  ELSE IF o = 2 THEN fwd0
  ELSE fwd1

\* @type: (Int) => Bool;
OldMarked(o) == o = 1 \/ o = 3

\* @type: () => Bool;
NoYoungQueue == ~youngQueue2 /\ ~youngQueue3

\* @type: () => Bool;
NoOldLvbQueue == ~oldLvbPending

\* @type: () => Bool;
NoLateCtx == ~lateCtxPending

\* @type: () => Bool;
NoYoungCSet == ~csetYoung

\* @type: () => Bool;
NoOldCSet == ~csetOld

\* @type: () => Bool;
NoReclaiming ==
  youngRegionState # R_RECLAIMING /\ oldRegionState # R_RECLAIMING

\* @type: () => Bool;
YoungEvacArmed == evacActive \in {1, 3}

\* @type: () => Bool;
OldEvacArmed == evacActive \in {2, 3}

\* @type: () => Bool;
AllYoungCardsScanned == youngScannedMask = 3

\* @type: () => Bool;
AllOldCardsScanned == oldScannedMask = 3

\* @type: () => Bool;
AnyOldWorkerScanning == oldWorkerState = W_SCANNING

\* @type: (Int, Int) => Bool;
DomainArmedForObject(d, o) ==
  IF d = D_YOUNG
    THEN o = 0 /\ csetYoung /\ YoungEvacArmed
    ELSE o = 1 /\ csetOld /\ OldEvacArmed

\* @type: (Int) => Int;
AbortStateOf(d) == IF d = D_YOUNG THEN abortYoung ELSE abortOld

\* @type: (Int) => Int;
FwdGenOf(d) == IF d = D_YOUNG THEN fwdGenYoung ELSE fwdGenOld

\* @type: (Int) => Int;
QuiesceGenOf(d) == IF d = D_YOUNG THEN quiesceGenYoung ELSE quiesceGenOld

\* @type: (Int) => Bool;
ObjInYoungQueue(o) ==
  IF o = 2 THEN youngQueue2 ELSE IF o = 3 THEN youngQueue3 ELSE FALSE

\* @type: (Int) => Bool;
SourceEligibleForOldScan(o) ==
  /\ LiveObj(o)
  /\ CsetTag(ObjRegion(o)) = C_NONE
  /\ RegionState(ObjRegion(o)) \in {R_YOUNG, R_OLD}

\* ---------------------------------------------------------------------------
\* Slot resolution helpers
\* ---------------------------------------------------------------------------
\* @type: (Int) => Int;
YoungResolvedTarget(s) ==
  LET t == slotTarget[s] IN
    IF t = -1 THEN -1
    ELSE IF LiveObj(t) /\ CsetTag(ObjRegion(t)) = C_YOUNG
      THEN IF FwdOf(t) # -1 THEN FwdOf(t) ELSE t
    ELSE IF oldGroupEvacActive /\ OldMarked(t) /\
            CsetTag(ObjRegion(t)) = C_OLD
      THEN IF FwdOf(t) # -1 THEN FwdOf(t) ELSE t
    ELSE t

\* @type: (Int) => Int;
OldResolvedTarget(s) ==
  LET t == slotTarget[s] IN
    IF t # -1 /\ oldGroupEvacActive /\ OldMarked(t) /\
       CsetTag(ObjRegion(t)) = C_OLD /\ FwdOf(t) # -1
    THEN FwdOf(t)
    ELSE t

\* @type: (Int) => Bool;
YoungTargetResolvedToYoung(s) ==
  LET t == YoungResolvedTarget(s) IN
    t # -1 /\ LiveObj(t) /\ RegionState(ObjRegion(t)) = R_YOUNG

\* @type: (Int, Int) => Bool;
YoungScanHandlesSlot(c, s) ==
  \/ (LiveObj(s) /\ SlotCard(s) = c /\ CsetTag(ObjRegion(s)) # C_YOUNG /\
      RegionState(ObjRegion(s)) \in {R_YOUNG, R_OLD})
  \/ (s \in {2, 3}
      /\ \E o \in {0, 1} :
           SlotCard(o) = c /\ FwdOf(o) = s /\
           CsetTag(ObjRegion(o)) = C_OLD /\ oldGroupEvacActive)

\* @type: (Int, Int) => Bool;
YoungScanReady(c, s) ==
  LET t == YoungResolvedTarget(s) IN
    /\ ((t = -1) \/ (~LiveObj(t)) \/
        (((CsetTag(ObjRegion(t)) = C_YOUNG) =>
           (FwdOf(t) # -1 \/
            (abortYoung = A_QUIESCED /\ pinYoung /\ ObjRegion(t) = 0)))
         /\ ((oldGroupEvacActive /\ OldMarked(t) /\
              CsetTag(ObjRegion(t)) = C_OLD) =>
           (FwdOf(t) # -1 \/
            (abortOld = A_QUIESCED /\ pinOld /\ ObjRegion(t) = 1)))))
    /\ ((s \in {0, 1} /\ LiveObj(s) /\ oldGroupEvacActive /\
         CsetTag(ObjRegion(s)) = C_OLD /\ FwdOf(s) = -1) =>
          (abortOld = A_QUIESCED /\ pinOld))

\* @type: (Int) => Bool;
AllYoungSlotsReady(c) ==
  \A s \in Objects : YoungScanHandlesSlot(c, s) => YoungScanReady(c, s)

\* @type: (Int) => Bool;
OldSlotReady(s) ==
  LET t == slotTarget[s] IN
    t = -1 \/ (~LiveObj(t)) \/
    (~(oldGroupEvacActive /\ OldMarked(t) /\
       CsetTag(ObjRegion(t)) = C_OLD)) \/
    FwdOf(t) # -1 \/
    (abortOld = A_QUIESCED /\ pinOld /\ ObjRegion(t) = 1)

\* ---------------------------------------------------------------------------
\* Initial state
\* ---------------------------------------------------------------------------
\* @type: () => Bool;
Init ==
  /\ NumRegions = 4 /\ NumObjects = 4 /\ NumCards = 2 /\ NumWorkers = 1
  /\ youngRegionState = R_YOUNG
  /\ oldRegionState = R_OLD
  /\ csetYoung = FALSE
  /\ csetOld = FALSE
  /\ evacActive = 0
  /\ pinYoung = FALSE
  /\ pinOld = FALSE
  /\ abortYoung = A_NORMAL
  /\ abortOld = A_NORMAL
  /\ fwdGenYoung = 0
  /\ fwdGenOld = 0
  /\ quiesceGenYoung = 0
  /\ quiesceGenOld = 0
  /\ fwd0 = FALSE
  /\ fwd1 = FALSE
  /\ slotTarget = [s \in Objects |->
        IF s = 0 THEN 1 ELSE IF s = 1 THEN 0 ELSE -1]
  /\ cardTableMask = WithCard(0, SlotCard(1))
  /\ cardSnapshotMask = 0
  /\ oldGroupCardSnapshotMask = 0
  /\ oldDeltaCardsMask = 0
  /\ oldGroupDrainCardsMask = 0
  /\ youngQueue2 = FALSE
  /\ youngQueue3 = FALSE
  /\ oldLvbPending = FALSE
  /\ lateCtxPending = FALSE
  /\ youngScannedMask = 0
  /\ oldScannedMask = 0
  /\ youngWeakProcDone = FALSE
  /\ youngGcBlocked = FALSE
  /\ youngGcActive = FALSE
  /\ oldGcActive = FALSE
  /\ oldGroupEvacActive = FALSE
  /\ youngHoldsOldPause = FALSE
  /\ oldPauseRequested = FALSE
  /\ oldNextOp = OP_NONE
  /\ oldPhase4Open = FALSE
  /\ oldDriverManaged = FALSE
  /\ oldWorkerState = W_INACTIVE
  /\ youngPhase = YP_IDLE

\* ---------------------------------------------------------------------------
\* Actions: Young admission, rendezvous, Init / Finish STW
\* ---------------------------------------------------------------------------
\* @type: () => Bool;
YoungAdmit ==
  /\ ~youngGcBlocked
  /\ ~youngGcActive
  /\ youngPhase = YP_IDLE
  /\ youngGcActive' = TRUE
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
YoungPauseOldStart ==
  /\ youngGcActive
  /\ oldGroupEvacActive
  /\ youngPhase \in {YP_IDLE, YP_CONCURRENT}
  /\ ~youngHoldsOldPause
  /\ ~oldPauseRequested
  /\ oldPauseRequested' = TRUE
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
YoungPauseOldAcquire ==
  /\ oldPauseRequested
  /\ ~youngHoldsOldPause
  /\ oldWorkerState # W_SCANNING
  /\ youngHoldsOldPause' = TRUE
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
YoungInitSTW ==
  /\ youngGcActive
  /\ youngPhase = YP_IDLE
  /\ (~oldGroupEvacActive \/ youngHoldsOldPause)
  /\ youngPhase' = YP_INIT_STW
  /\ cardTableMask' = cardSnapshotMask
  /\ cardSnapshotMask' = cardTableMask
  /\ csetYoung' = TRUE
  /\ evacActive' = SetYoungBitMask(evacActive)
  /\ pinYoung' = FALSE
  /\ abortYoung' = A_NORMAL
  /\ youngScannedMask' = 0
  /\ youngWeakProcDone' = FALSE
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetOld, pinOld, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, oldScannedMask, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState>>

\* @type: () => Bool;
YoungReleaseInitSTW ==
  /\ youngGcActive
  /\ youngPhase = YP_INIT_STW
  /\ (~oldGroupEvacActive \/ youngHoldsOldPause)
  /\ youngPhase' = YP_CONCURRENT
  /\ oldPauseRequested' = IF oldGroupEvacActive THEN FALSE ELSE oldPauseRequested
  /\ youngHoldsOldPause' = IF oldGroupEvacActive THEN FALSE ELSE youngHoldsOldPause
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState>>

\* ---------------------------------------------------------------------------
\* Actions: Young card union scan, queue fixed point, weak proc, reclaim
\* ---------------------------------------------------------------------------
\* @type: (Int) => Bool;
YoungScanCard(c) ==
  /\ c \in Cards
  /\ youngGcActive
  /\ youngPhase = YP_CONCURRENT
  /\ ~HasCard(youngScannedMask, c)
  /\ ((HasCard(cardSnapshotMask, c) \/
       (oldGroupEvacActive /\ HasCard(oldGroupCardSnapshotMask, c)))
      => AllYoungSlotsReady(c))
  /\ youngScannedMask' = WithCard(youngScannedMask, c)
  /\ cardSnapshotMask' = WithoutCard(cardSnapshotMask, c)
  /\ oldDeltaCardsMask' =
       IF oldGcActive /\
          (HasCard(cardSnapshotMask, c) \/
           (oldGroupEvacActive /\ HasCard(oldGroupCardSnapshotMask, c)))
       THEN WithCard(oldDeltaCardsMask, c)
       ELSE oldDeltaCardsMask
  /\ slotTarget' =
       [s \in Objects |->
         IF YoungScanHandlesSlot(c, s) /\ ~IsWeakObj(s)
           THEN YoungResolvedTarget(s)
           ELSE slotTarget[s]]
  /\ cardTableMask' =
       WithCard(
         IF \E s \in Objects :
              YoungScanHandlesSlot(c, s) /\ ~IsWeakObj(s) /\
              YoungTargetResolvedToYoung(s)
         THEN cardTableMask
         ELSE WithoutCard(cardTableMask, c),
         IF \E s \in Objects :
              YoungScanHandlesSlot(c, s) /\ ~IsWeakObj(s) /\
              YoungTargetResolvedToYoung(s)
         THEN SlotCard(
              CHOOSE s \in Objects :
                YoungScanHandlesSlot(c, s) /\ ~IsWeakObj(s) /\
                YoungTargetResolvedToYoung(s))
         ELSE 0)
  /\ pinOld' =
       (pinOld \/
       (abortOld = A_QUIESCED /\
        \E s \in Objects :
          (YoungScanHandlesSlot(c, s) /\ ~IsWeakObj(s)) /\ (
            (s \in {0, 1} /\ LiveObj(s) /\ oldGroupEvacActive /\
             CsetTag(ObjRegion(s)) = C_OLD /\ FwdOf(s) = -1) \/
            (slotTarget[s] # -1 /\ OldMarked(slotTarget[s]) /\
             oldGroupEvacActive /\
             CsetTag(ObjRegion(slotTarget[s])) = C_OLD /\
             FwdOf(slotTarget[s]) = -1))))
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, oldGroupCardSnapshotMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: (Int) => Bool;
YoungDrainQueueObject(o) ==
  /\ o \in {2, 3}
  /\ youngGcActive
  /\ youngPhase \in {YP_CONCURRENT, YP_FINISH_STW}
  /\ ObjInYoungQueue(o)
  /\ LiveObj(o)
  /\ (IsWeakObj(o) \/
      (slotTarget[o] = -1 \/
       ~LiveObj(slotTarget[o]) \/
       (((CsetTag(ObjRegion(slotTarget[o])) = C_YOUNG) =>
             (FwdOf(slotTarget[o]) # -1 \/
              (abortYoung = A_QUIESCED /\ pinYoung)))
        /\
        ((oldGroupEvacActive /\ OldMarked(slotTarget[o]) /\
          CsetTag(ObjRegion(slotTarget[o])) = C_OLD) =>
             (FwdOf(slotTarget[o]) # -1 \/
              (abortOld = A_QUIESCED /\ pinOld))))))
  /\ youngQueue2' = IF o = 2 THEN FALSE ELSE youngQueue2
  /\ youngQueue3' = IF o = 3 THEN FALSE ELSE youngQueue3
  /\ slotTarget' =
       [s \in Objects |->
         IF s = o /\ ~IsWeakObj(o)
           THEN YoungResolvedTarget(s)
           ELSE slotTarget[s]]
  /\ cardTableMask' =
       IF ~IsWeakObj(o) /\ YoungTargetResolvedToYoung(o)
       THEN WithCard(cardTableMask, SlotCard(o))
       ELSE cardTableMask
  /\ oldDeltaCardsMask' =
       IF oldGcActive /\ ~IsWeakObj(o) /\ YoungTargetResolvedToYoung(o)
       THEN WithCard(oldDeltaCardsMask, SlotCard(o))
       ELSE oldDeltaCardsMask
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, cardSnapshotMask, oldGroupCardSnapshotMask, oldGroupDrainCardsMask, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
YoungWeakProcPass ==
  /\ youngGcActive
  /\ youngPhase \in {YP_CONCURRENT, YP_FINISH_STW}
  /\ ~youngWeakProcDone
  /\ (\A w \in {0, 2} :
        (LiveObj(w) /\ IsWeakObj(w) /\ slotTarget[w] # -1 /\
         slotTarget[w] \in Objects /\ LiveObj(slotTarget[w])) =>
          (/\ ((CsetTag(ObjRegion(slotTarget[w])) = C_YOUNG) =>
                (FwdOf(slotTarget[w]) # -1 \/
                 pinYoung \/ abortYoung = A_QUIESCED))
             /\ ((oldGroupEvacActive /\ OldMarked(slotTarget[w]) /\
                  CsetTag(ObjRegion(slotTarget[w])) = C_OLD) =>
                (FwdOf(slotTarget[w]) # -1 \/
                 (abortOld = A_QUIESCED /\ pinOld)))))
  /\ slotTarget' =
       [s \in Objects |->
         IF LiveObj(s) /\ IsWeakObj(s) /\ slotTarget[s] # -1 /\
            slotTarget[s] \in Objects /\ LiveObj(slotTarget[s])
           THEN
             LET t == slotTarget[s] IN
               IF CsetTag(ObjRegion(t)) = C_YOUNG
                 THEN IF FwdOf(t) # -1 THEN FwdOf(t)
                      ELSE IF pinYoung THEN t ELSE -1
               ELSE IF oldGroupEvacActive /\ OldMarked(t) /\
                       CsetTag(ObjRegion(t)) = C_OLD
                 THEN IF FwdOf(t) # -1 THEN FwdOf(t)
                      ELSE IF abortOld = A_QUIESCED /\ pinOld THEN t
                      ELSE -1
               ELSE IF oldGroupEvacActive /\ ~OldMarked(t) /\
                       CsetTag(ObjRegion(t)) = C_OLD
                 THEN -1
               ELSE t
           ELSE slotTarget[s]]
  /\ youngWeakProcDone' = TRUE
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
YoungEnterFinishSTW ==
  /\ youngGcActive
  /\ youngPhase = YP_CONCURRENT
  /\ AllYoungCardsScanned
  /\ (~oldGroupEvacActive \/ youngHoldsOldPause)
  /\ youngPhase' = YP_FINISH_STW
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState>>

\* @type: () => Bool;
YoungScrubPinned ==
  /\ youngGcActive
  /\ youngPhase = YP_FINISH_STW
  /\ csetYoung
  /\ pinYoung
  /\ csetYoung' = FALSE
  /\ pinYoung' = FALSE
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetOld, evacActive, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
YoungReclaimUnpinned ==
  /\ youngGcActive
  /\ youngPhase = YP_FINISH_STW
  /\ csetYoung
  /\ ~pinYoung
  /\ youngRegionState = R_YOUNG
  /\ NoYoungQueue
  /\ youngWeakProcDone
  /\ oldWorkerState # W_SCANNING
  /\ youngRegionState' = R_RECLAIMING
  /\ csetYoung' = FALSE
  /\ pinYoung' = FALSE
  /\ UNCHANGED <<oldRegionState, csetOld, evacActive, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
YoungDisarm ==
  /\ youngGcActive
  /\ youngPhase = YP_FINISH_STW
  /\ NoYoungCSet
  /\ evacActive' = YoungBitMask(evacActive)
  /\ abortYoung' = A_NORMAL
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, pinYoung, pinOld, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
YoungReleaseFinishSTW ==
  /\ youngGcActive
  /\ youngPhase = YP_FINISH_STW
  /\ ~(evacActive \in {1, 3})
  /\ youngPhase' = YP_DEFERRED_RECLAIM
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState>>

\* @type: () => Bool;
YoungDeferredReclaim ==
  /\ youngGcActive
  /\ youngPhase = YP_DEFERRED_RECLAIM
  /\ youngRegionState = R_RECLAIMING
  /\ (~oldGroupEvacActive \/ youngHoldsOldPause)
  /\ youngRegionState' = R_FREE
  /\ UNCHANGED <<oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
YoungResumeOldAfterFinish ==
  /\ youngGcActive
  /\ youngPhase = YP_DEFERRED_RECLAIM
  /\ NoReclaiming
  /\ (~oldGroupEvacActive \/ youngHoldsOldPause)
  /\ oldPauseRequested' = FALSE
  /\ youngHoldsOldPause' = FALSE
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
YoungComplete ==
  /\ youngGcActive
  /\ youngPhase = YP_DEFERRED_RECLAIM
  /\ ~youngHoldsOldPause
  /\ ~oldPauseRequested
  /\ youngGcActive' = FALSE
  /\ youngPhase' = YP_IDLE
  /\ pinYoung' = FALSE
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState>>

\* ---------------------------------------------------------------------------
\* Actions: Old lifecycle blocking windows, Init/Finish Group STW, workers
\* ---------------------------------------------------------------------------
\* @type: () => Bool;
OldBeginPhase4Window ==
  /\ ~oldGcActive
  /\ ~oldGroupEvacActive
  /\ oldNextOp = OP_NONE
  /\ oldRegionState = R_OLD
  /\ ~youngGcBlocked
  /\ ~csetOld
  /\ oldWorkerState = W_INACTIVE
  /\ youngGcBlocked' = TRUE
  /\ oldNextOp' = OP_INIT_GROUP
  /\ oldDriverManaged' = TRUE
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldPhase4Open, oldWorkerState, youngPhase>>

\* @type: () => Bool;
OldWaitArmPhase4 ==
  /\ oldNextOp = OP_INIT_GROUP
  /\ ~youngGcActive
  /\ oldRegionState = R_OLD
  /\ oldWorkerState = W_INACTIVE
  /\ NoOldLvbQueue
  /\ NoLateCtx
  /\ oldNextOp' = OP_NONE
  /\ oldGcActive' = TRUE
  /\ oldGroupEvacActive' = TRUE
  /\ cardTableMask' = oldGroupCardSnapshotMask
  /\ oldGroupCardSnapshotMask' = cardTableMask
  /\ csetOld' = TRUE
  /\ evacActive' = SetOldBitMask(evacActive)
  /\ pinOld' = FALSE
  /\ abortOld' = A_NORMAL
  /\ oldScannedMask' = 0
  /\ youngGcBlocked' = FALSE
  /\ oldPhase4Open' = TRUE
  /\ oldDriverManaged' = FALSE
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, pinYoung, abortYoung, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, youngWeakProcDone, youngGcActive, youngHoldsOldPause, oldPauseRequested, oldWorkerState, youngPhase>>

\* @type: () => Bool;
OldWorkerEnter ==
  /\ oldPhase4Open
  /\ oldGroupEvacActive
  /\ ~oldPauseRequested
  /\ oldWorkerState = W_INACTIVE
  /\ oldWorkerState' = W_SCANNING
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, youngPhase>>

\* @type: () => Bool;
OldWorkerPark ==
  /\ oldWorkerState = W_SCANNING
  /\ oldPauseRequested
  /\ NoLateCtx
  /\ oldWorkerState' = W_PAUSED
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, youngPhase>>

\* @type: () => Bool;
OldWorkerUnpark ==
  /\ oldWorkerState = W_PAUSED
  /\ ~oldPauseRequested
  /\ oldWorkerState' = W_SCANNING
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, youngPhase>>

\* @type: () => Bool;
OldWorkerLeave ==
  /\ oldWorkerState = W_SCANNING
  /\ NoLateCtx
  /\ oldWorkerState' = W_INACTIVE
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, youngPhase>>

\* @type: () => Bool;
OldClosePhase4 ==
  /\ oldPhase4Open
  /\ oldGroupEvacActive
  /\ AllOldCardsScanned
  /\ oldWorkerState = W_INACTIVE
  /\ (fwd1 \/ (abortOld = A_QUIESCED /\ pinOld))
  /\ oldPhase4Open' = FALSE
  /\ oldDriverManaged' = TRUE
  /\ youngGcBlocked' = TRUE
  /\ oldNextOp' = OP_FINISH_GROUP
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldWorkerState, youngPhase>>

\* @type: () => Bool;
OldFinishGroupSTW ==
  /\ oldNextOp = OP_FINISH_GROUP
  /\ ~youngGcActive
  /\ oldGroupEvacActive
  /\ oldWorkerState = W_INACTIVE
  /\ NoOldLvbQueue
  /\ NoLateCtx
  /\ oldNextOp' = OP_FINISH_CLEANUP
  /\ cardTableMask' = oldGroupDrainCardsMask
  /\ oldGroupDrainCardsMask' = cardTableMask
  /\ csetOld' = FALSE
  /\ evacActive' = OldBitMask(evacActive)
  /\ oldRegionState' =
       IF pinOld THEN oldRegionState ELSE R_RECLAIMING
  /\ pinOld' = FALSE
  /\ UNCHANGED <<youngRegionState, csetYoung, pinYoung, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
OldFinishGroupCleanup ==
  /\ oldNextOp = OP_FINISH_CLEANUP
  /\ oldGroupEvacActive
  /\ youngGcBlocked
  /\ ~oldPhase4Open
  /\ ~youngGcActive
  /\ oldWorkerState = W_INACTIVE
  /\ NoLateCtx
  /\ oldNextOp' = OP_NONE
  /\ oldGroupEvacActive' = FALSE
  /\ youngGcBlocked' = FALSE
  /\ oldGcActive' = FALSE
  /\ oldDriverManaged' = FALSE
  /\ cardTableMask' =
       OrMask(OrMask(cardTableMask, oldGroupDrainCardsMask),
              oldGroupCardSnapshotMask)
  /\ oldDeltaCardsMask' =
       OrMask(oldDeltaCardsMask, oldGroupDrainCardsMask)
  /\ oldGroupDrainCardsMask' = 0
  /\ oldGroupCardSnapshotMask' = 0
  /\ oldRegionState' =
       IF oldRegionState = R_RECLAIMING THEN R_FREE ELSE oldRegionState
  /\ UNCHANGED <<youngRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardSnapshotMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcActive, youngHoldsOldPause, oldPauseRequested, oldPhase4Open, oldWorkerState, youngPhase>>

\* ---------------------------------------------------------------------------
\* Actions: Dual-domain evacuation, abort state machine, abort pinning
\* ---------------------------------------------------------------------------
\* @type: (Int, Int, Int) => Bool;
EvacObject(o, d, mode) ==
  /\ o \in {0, 1}
  /\ d \in Domains
  /\ mode \in {0, 1}
  /\ LiveObj(o)
  /\ FwdOf(o) = -1
  /\ DomainArmedForObject(d, o)
  /\ AbortStateOf(d) = A_NORMAL
  /\ ~LiveObj(CopyOf(o))
  /\ (d = D_YOUNG => (youngGcActive /\
        youngPhase \in {YP_CONCURRENT, YP_FINISH_STW}))
  /\ ~(d = D_OLD /\ youngGcActive /\
       youngPhase \in {YP_INIT_STW, YP_FINISH_STW})
  /\ (d = D_OLD /\ mode = 0 =>
        (oldPhase4Open /\ AnyOldWorkerScanning))
  /\ fwd0' = IF o = 0 THEN TRUE ELSE fwd0
  /\ fwd1' = IF o = 1 THEN TRUE ELSE fwd1
  /\ fwdGenYoung' =
       IF d = D_YOUNG THEN fwdGenYoung + 1 ELSE fwdGenYoung
  /\ fwdGenOld' =
       IF d = D_OLD THEN fwdGenOld + 1 ELSE fwdGenOld
  /\ slotTarget' =
       [s \in Objects |->
         IF s = CopyOf(o) THEN slotTarget[o] ELSE slotTarget[s]]
  /\ youngQueue2' =
       IF d = D_YOUNG /\ o = 0 THEN TRUE ELSE youngQueue2
  /\ youngQueue3' =
       IF d = D_OLD /\ evacActive \in {1, 3} THEN TRUE ELSE youngQueue3
  /\ cardTableMask' =
       IF d = D_OLD /\ mode = 1
       THEN WithCard(cardTableMask, SlotCard(CopyOf(o)))
       ELSE cardTableMask
  /\ oldDeltaCardsMask' =
       IF d = D_OLD /\ mode = 0
       THEN WithCard(oldDeltaCardsMask, SlotCard(CopyOf(o)))
       ELSE oldDeltaCardsMask
  /\ oldGroupCardSnapshotMask' =
       IF d = D_OLD /\ mode = 0
       THEN WithCard(oldGroupCardSnapshotMask, SlotCard(CopyOf(o)))
       ELSE oldGroupCardSnapshotMask
  /\ oldLvbPending' =
       IF d = D_OLD /\ mode = 1 THEN TRUE ELSE oldLvbPending
  /\ lateCtxPending' =
       IF d = D_OLD /\ mode = 0 THEN TRUE ELSE lateCtxPending
  /\ youngWeakProcDone' =
       IF d = D_YOUNG /\ IsWeakObj(CopyOf(o)) THEN FALSE
       ELSE youngWeakProcDone
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, quiesceGenYoung, quiesceGenOld, cardSnapshotMask, oldGroupDrainCardsMask, youngScannedMask, oldScannedMask, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: (Int) => Bool;
TriggerAbort(d) ==
  /\ d \in Domains
  /\ AbortStateOf(d) = A_NORMAL
  /\ abortYoung' =
       IF d = D_YOUNG THEN A_ABORTING ELSE abortYoung
  /\ abortOld' =
       IF d = D_OLD THEN A_ABORTING ELSE abortOld
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: (Int) => Bool;
QuiesceAbort(d) ==
  /\ d \in Domains
  /\ AbortStateOf(d) = A_ABORTING
  /\ abortYoung' = IF d = D_YOUNG THEN A_QUIESCED ELSE abortYoung
  /\ abortOld' = IF d = D_OLD THEN A_QUIESCED ELSE abortOld
  /\ quiesceGenYoung' =
       IF d = D_YOUNG THEN fwdGenYoung ELSE quiesceGenYoung
  /\ quiesceGenOld' =
       IF d = D_OLD THEN fwdGenOld ELSE quiesceGenOld
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, fwdGenYoung, fwdGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: (Int, Int) => Bool;
AbortPin(o, d) ==
  /\ o \in {0, 1}
  /\ d \in Domains
  /\ LiveObj(o)
  /\ FwdOf(o) = -1
  /\ DomainArmedForObject(d, o)
  /\ AbortStateOf(d) = A_QUIESCED
  /\ pinYoung' =
       IF d = D_YOUNG THEN TRUE ELSE pinYoung
  /\ pinOld' =
       IF d = D_OLD THEN TRUE ELSE pinOld
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, slotTarget, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* ---------------------------------------------------------------------------
\* Actions: Old Phase 4.3 UpdateRefs / 4.3b DrainLvb / lateCtx drain
\* ---------------------------------------------------------------------------
\* @type: (Int) => Bool;
OldScanCard(c) ==
  /\ c \in Cards
  /\ oldPhase4Open
  /\ oldGroupEvacActive
  /\ ~HasCard(oldScannedMask, c)
  /\ oldWorkerState = W_SCANNING
  /\ (\A s \in Objects :
        (SourceEligibleForOldScan(s) /\ SlotCard(s) = c) => OldSlotReady(s))
  /\ oldScannedMask' = WithCard(oldScannedMask, c)
  /\ slotTarget' =
       [s \in Objects |->
         IF SourceEligibleForOldScan(s) /\ SlotCard(s) = c
           THEN OldResolvedTarget(s)
           ELSE slotTarget[s]]
  /\ pinOld' =
       (pinOld \/
       (abortOld = A_QUIESCED /\
        \E s \in Objects :
          SourceEligibleForOldScan(s) /\ SlotCard(s) = c /\
          slotTarget[s] # -1 /\ slotTarget[s] \in Objects /\
          LiveObj(slotTarget[s]) /\ OldMarked(slotTarget[s]) /\
          CsetTag(ObjRegion(slotTarget[s])) = C_OLD /\
          FwdOf(slotTarget[s]) = -1 /\
          ObjRegion(slotTarget[s]) = 1))
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, lateCtxPending, youngScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
OldDrainLvb ==
  /\ oldGroupEvacActive
  /\ oldLvbPending
  /\ LiveObj(3)
  /\ OldSlotReady(3)
  /\ oldLvbPending' = FALSE
  /\ oldDeltaCardsMask' = WithCard(oldDeltaCardsMask, SlotCard(3))
  /\ oldGroupCardSnapshotMask' =
       WithCard(oldGroupCardSnapshotMask, SlotCard(3))
  /\ slotTarget' =
       [s \in Objects |->
         IF s = 3 THEN OldResolvedTarget(s) ELSE slotTarget[s]]
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, cardTableMask, cardSnapshotMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, lateCtxPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* @type: () => Bool;
OldDrainLate ==
  /\ oldGroupEvacActive
  /\ lateCtxPending
  /\ LiveObj(3)
  /\ OldSlotReady(3)
  /\ lateCtxPending' = FALSE
  /\ slotTarget' =
       [s \in Objects |->
         IF s = 3 THEN OldResolvedTarget(s) ELSE slotTarget[s]]
  /\ UNCHANGED <<youngRegionState, oldRegionState, csetYoung, csetOld, evacActive, pinYoung, pinOld, abortYoung, abortOld, fwdGenYoung, fwdGenOld, quiesceGenYoung, quiesceGenOld, fwd0, fwd1, cardTableMask, cardSnapshotMask, oldGroupCardSnapshotMask, oldDeltaCardsMask, oldGroupDrainCardsMask, youngQueue2, youngQueue3, oldLvbPending, youngScannedMask, oldScannedMask, youngWeakProcDone, youngGcBlocked, youngGcActive, oldGcActive, oldGroupEvacActive, youngHoldsOldPause, oldPauseRequested, oldNextOp, oldPhase4Open, oldDriverManaged, oldWorkerState, youngPhase>>

\* ---------------------------------------------------------------------------
\* Next relation
\* ---------------------------------------------------------------------------
\* @type: () => Bool;
Next ==
  \/ YoungAdmit
  \/ YoungPauseOldStart
  \/ YoungPauseOldAcquire
  \/ YoungInitSTW
  \/ YoungReleaseInitSTW
  \/ (\E c \in Cards : YoungScanCard(c))
  \/ (\E o \in {2, 3} : YoungDrainQueueObject(o))
  \/ YoungWeakProcPass
  \/ YoungEnterFinishSTW
  \/ YoungScrubPinned
  \/ YoungReclaimUnpinned
  \/ YoungDisarm
  \/ YoungReleaseFinishSTW
  \/ YoungDeferredReclaim
  \/ YoungResumeOldAfterFinish
  \/ YoungComplete
  \/ OldBeginPhase4Window
  \/ OldWaitArmPhase4
  \/ OldWorkerEnter
  \/ OldWorkerPark
  \/ OldWorkerUnpark
  \/ OldWorkerLeave
  \/ OldClosePhase4
  \/ OldFinishGroupSTW
  \/ OldFinishGroupCleanup
  \/ (\E o \in {0, 1} : \E d \in Domains : \E m \in {0, 1} :
       EvacObject(o, d, m))
  \/ (\E d \in Domains : TriggerAbort(d))
  \/ (\E d \in Domains : QuiesceAbort(d))
  \/ (\E o \in {0, 1} : \E d \in Domains : AbortPin(o, d))
  \/ (\E c \in Cards : OldScanCard(c))
  \/ OldDrainLvb
  \/ OldDrainLate

\* ---------------------------------------------------------------------------
\* Invariants
\* ---------------------------------------------------------------------------
\* @type: () => Bool;
Inv1 ==
  /\ (\A o \in Objects :
        LiveObj(o) => RegionState(ObjRegion(o)) \notin {R_FREE, R_RECLAIMING})
  /\ (\A s \in Objects :
        (LiveObj(s) /\ slotTarget[s] # -1) =>
          (/\ slotTarget[s] \in Objects
           /\ RegionState(ObjRegion(slotTarget[s])) \notin
                {R_FREE, R_RECLAIMING}))
  /\ ((oldLvbPending \/ lateCtxPending) /\ slotTarget[3] # -1 =>
        RegionState(ObjRegion(slotTarget[3])) \notin
          {R_FREE, R_RECLAIMING})

\* @type: () => Bool;
Inv2 ==
  /\ (\A o \in {0, 1, 2, 3} :
        (LiveObj(o) /\ ObjRegion(o) \in {1, 3} /\
         slotTarget[o] # -1 /\ slotTarget[o] \in Objects /\
         LiveObj(slotTarget[o]) /\
         RegionState(ObjRegion(slotTarget[o])) = R_YOUNG)
          =>
            HasCard(cardTableMask, SlotCard(o)) \/
            HasCard(oldGroupCardSnapshotMask, SlotCard(o)) \/
            (youngGcActive /\ HasCard(cardSnapshotMask, SlotCard(o))) \/
            (oldNextOp = OP_FINISH_CLEANUP /\
             HasCard(oldGroupDrainCardsMask, SlotCard(o))))
  /\ ((~youngGcActive /\ oldNextOp = OP_NONE) =>
        \A o \in {0, 1, 2, 3} :
          (LiveObj(o) /\ ObjRegion(o) \in {1, 3} /\
           slotTarget[o] # -1 /\ slotTarget[o] \in Objects /\
           LiveObj(slotTarget[o]) /\
           RegionState(ObjRegion(slotTarget[o])) = R_YOUNG
            => HasCard(cardTableMask, SlotCard(o)) \/
               HasCard(oldGroupCardSnapshotMask, SlotCard(o))))

\* @type: () => Bool;
Inv3 ==
  /\ ((youngRegionState = R_RECLAIMING \/
       oldRegionState = R_RECLAIMING) =>
        oldWorkerState # W_SCANNING)
  /\ (youngPhase = YP_FINISH_STW => oldWorkerState # W_SCANNING)
  /\ (oldWorkerState = W_PAUSED => NoLateCtx)
  /\ (oldWorkerState = W_SCANNING => oldPhase4Open)

\* @type: () => Bool;
Inv4 ==
  /\ (csetYoung => evacActive \in {1, 3})
  /\ (csetOld => evacActive \in {2, 3})
  /\ (evacActive = 0 => NoYoungCSet /\ NoOldCSet)
  /\ (abortYoung = A_QUIESCED => fwdGenYoung = quiesceGenYoung)
  /\ (abortOld = A_QUIESCED => fwdGenOld = quiesceGenOld)
  /\ (pinYoung => youngRegionState = R_YOUNG)
  /\ (pinOld => oldRegionState = R_OLD)
  /\ (youngRegionState \in {R_FREE, R_RECLAIMING} => ~pinYoung)
  /\ (oldRegionState \in {R_FREE, R_RECLAIMING} => ~pinOld)
  /\ (\A o \in Objects :
        FwdOf(o) # -1 => CsetTag(ObjRegion(o)) # C_NONE \/
                         LiveObj(FwdOf(o)))

\* @type: () => Bool;
Inv5 ==
  /\ (oldPhase4Open => ~oldDriverManaged)
  /\ ~((oldPauseRequested /\ ~youngHoldsOldPause) /\
       oldNextOp \in {OP_INIT_GROUP, OP_FINISH_GROUP})
  /\ (((oldPauseRequested /\ ~youngHoldsOldPause) \/ youngHoldsOldPause)
       => oldPauseRequested)
  /\ ((youngPhase \in {YP_INIT_STW, YP_FINISH_STW} /\ oldGroupEvacActive)
       => youngHoldsOldPause)
  /\ ((youngPhase = YP_DEFERRED_RECLAIM /\ oldGroupEvacActive /\
       youngRegionState = R_RECLAIMING)
       => youngHoldsOldPause)
  /\ (youngPhase = YP_FINISH_STW => oldWorkerState # W_SCANNING)

\* @type: () => Bool;
Inv ==
  /\ Inv1
  /\ Inv2
  /\ Inv3
  /\ Inv4
  /\ Inv5

====
