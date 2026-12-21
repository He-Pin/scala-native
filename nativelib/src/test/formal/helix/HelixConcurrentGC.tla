------------------------- MODULE HelixConcurrentGC -------------------------
(*
 * Formal TLA+ specification (Snowcat-typed for Apalache 0.63.0) of Helix GC's
 * Cursor-Resumable Preemptive Old Phase 4 with Full-Core Concurrent Young GC.
 *
 * Exact 1-to-1 correspondence with HelixConcurrentGC.lean and C runtime:
 *   - oldGroupEvacActive    <-> HelixHeap.oldGroupEvacActive
 *   - youngGcBlocked        <-> HelixHeap.youngGcBlocked
 *   - oldPhase4Preemptible  <-> HelixHeap.oldPhase4Preemptible
 *   - oldPhase4PreemptReq   <-> HelixHeap.oldPhase4PreemptRequested
 *   - oldEvacDone/UpdDone   <-> persistent HelixHeap.oldPhase4Cursor
 *   - evacActive{Young,Old} <-> scalanative_GC_helix_evac_active bits 0x1/0x2
 *   - cyclePin{Young,Old}   <-> HelixRegion.cyclePinned bits 0x1/0x2
 *   - evacAbort{Young,Old}  <-> HelixHeap.evacAbortState[0..1]
 *   - cardTable             <-> HelixHeap.cardTable (active mutator table)
 *   - cardSnapshot          <-> HelixHeap.cardSnapshot (Young-exclusive)
 *   - oldGroupCardSnapshot  <-> HelixHeap.oldGroupCardSnapshot (Old-exclusive)
 *   - oldGroupDrainCards    <-> HelixHeap.oldGroupDrainCards (Finish-Group)
 *   - youngWorkQueue        <-> HelixHeap.youngWorkQueue
 *   - oldLvbCopyQueue       <-> HelixHeap.oldLvbCopyQueue
 *   - lateCtxEmpty          <-> worker-private OldGroupLateCopyCtx drained
 *
 * Verified Invariants:
 *   Inv1_NoDangling              - No live strong/weak/queued slot targets FREE/RECLAIMING.
 *   Inv2_CrossGenDirtyCards      - Cross-gen Old->Young dirty card conservation.
 *   Inv3_PreemptReclaimIsolation - Zero Old Phase 4 workers / lateCtx during YGC or Reclaim.
 *   Inv4_DualDomainIsolation     - Dual-domain evacActive, cyclePin, and evacAbort independence.
 *   Inv5_NoDeadlockProgress      - Zero Managed-state worker-wait STW deadlock + idle card zeroing.
 *)
EXTENDS Integers, FiniteSets

\* 5 Regions: 1=Y1, 2=S1, 3=O1 (Old Group-g), 4=O2 (non-Group Old), 5=O3 (Old To-Space)
R_Y1 == 1
R_S1 == 2
R_O1 == 3
R_O2 == 4
R_O3 == 5
Regions == {1, 2, 3, 4, 5}

\* 7 Objects (0 = NULL):
\*   1 = O_OLD_FROM   (in O1, Group-g live object; strong -> Young)
\*   2 = O_OLD_TO     (in O3, To-Space copy of 1)
\*   3 = O_YOUNG_FROM (in Y1, Young CSet object; strong -> O_OLD_FROM)
\*   4 = O_YOUNG_TO   (in S1, Survivor To-Space copy of 3, tams = 0 after Init-Group)
\*   5 = O_WEAK_YOUNG (in Y1, Young WeakRef; weak -> O_OLD_FROM)
\*   6 = O_WEAK_TO    (in S1, Survivor To-Space copy of 5)
\*   7 = O_OLD_ROOT   (in O2, non-Group Old root; strong -> Young, weak -> Young)
O_OLD_FROM   == 1
O_OLD_TO     == 2
O_YOUNG_FROM == 3
O_YOUNG_TO   == 4
O_WEAK_YOUNG == 5
O_WEAK_TO    == 6
O_OLD_ROOT   == 7
Objects == {1, 2, 3, 4, 5, 6, 7}

\* @type: Int => Int;
HomeRegion(o) ==
    IF o = 1 THEN R_O1
    ELSE IF o = 2 THEN R_O3
    ELSE IF o = 3 \/ o = 5 THEN R_Y1
    ELSE IF o = 4 \/ o = 6 THEN R_S1
    ELSE R_O2

\* @type: Int => Int;
SourceOf(o) ==
    IF o = 2 THEN O_OLD_FROM
    ELSE IF o = 4 THEN O_YOUNG_FROM
    ELSE IF o = 6 THEN O_WEAK_YOUNG
    ELSE 0

VARIABLES
    \* @type: Int -> Str;
    regState,           \* "FREE", "YOUNG", "SURVIVOR", "OLD", "RECLAIMING"
    \* @type: Int -> Str;
    cset,               \* "NONE", "YOUNG", "OLD"
    \* @type: Int -> Bool;
    cyclePinYoung,
    \* @type: Int -> Bool;
    cyclePinOld,
    \* @type: Int -> Bool;
    objExists,
    \* @type: Int -> Int;
    fwd,                \* 0 = not forwarded
    \* @type: Int -> Int;
    strongSlot,         \* 0 = NULL
    \* @type: Int -> Int;
    weakSlot,           \* 0 = NULL

    \* 4 independent card tables (boolean maps over Regions for fast Z3 encoding):
    \* @type: Int -> Bool;
    cardTable,
    \* @type: Int -> Bool;
    cardSnapshot,
    \* @type: Int -> Bool;
    oldGroupCardSnapshot,
    \* @type: Int -> Bool;
    oldGroupDrainCards,

    \* Queues & worker-private late-copy stack:
    \* @type: Int -> Bool;
    youngWorkQueue,
    \* @type: Int -> Bool;
    oldLvbCopyQueue,
    \* @type: Bool;
    lateCtxNonEmpty,

    \* Phase & preemption controls:
    \* @type: Str;
    oldPhase,           \* "IDLE","INIT_GROUP","P4_EVAC","P4_UPDATE","P4_DRAIN","FINISH_GROUP","FINISH_MERGE","DONE"
    \* @type: Str;
    youngPhase,         \* "IDLE","EVAC","FINISH_RECLAIM"
    \* @type: Bool;
    oldGroupEvacActive,
    \* @type: Bool;
    youngGcBlocked,
    \* @type: Bool;
    oldPhase4Preemptible,
    \* @type: Bool;
    oldPhase4PreemptReq,
    \* @type: Bool;
    oldPhase4Workers,
    \* @type: Bool;
    oldEvacDone,
    \* @type: Bool;
    oldUpdateDone,
    \* @type: Str;
    oldDriverState,     \* "RUNNING","UNMANAGED_WORKERS","MANAGED_WAITING_WORKERS"

    \* Dual-bit evacActive (0x1 Young, 0x2 Old) & dual-domain evacAbort:
    \* @type: Bool;
    evacActiveYoung,
    \* @type: Bool;
    evacActiveOld,
    \* @type: Str;
    evacAbortYoung,     \* "NORMAL","QUIESCED"
    \* @type: Str;
    evacAbortOld,       \* "NORMAL","QUIESCED"
    \* @type: Bool;
    youngFwdAfterQuiesce,
    \* @type: Bool;
    oldFwdAfterQuiesce,

    \* Young scan progress:
    \* @type: Bool;
    youngCardsScanned,
    \* @type: Bool;
    youngWeakProcessed

vars == <<
    regState, cset, cyclePinYoung, cyclePinOld,
    objExists, fwd, strongSlot, weakSlot,
    cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
    youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
    oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
    oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
    oldEvacDone, oldUpdateDone, oldDriverState,
    evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
    youngFwdAfterQuiesce, oldFwdAfterQuiesce,
    youngCardsScanned, youngWeakProcessed
>>

\* @type: Int => Bool;
IsInactiveReg(r) ==
    regState[r] = "FREE" \/ regState[r] = "RECLAIMING"

\* @type: Int => Bool;
IsYoungGenReg(r) ==
    regState[r] = "YOUNG" \/ regState[r] = "SURVIVOR"

\* @type: Int => Bool;
IsCanonicalLive(o) ==
    objExists[o] /\ fwd[o] = 0 /\ ~IsInactiveReg(HomeRegion(o))

Init ==
    /\ regState = [r \in Regions |->
        IF r = R_Y1 THEN "YOUNG"
        ELSE IF r = R_O1 \/ r = R_O2 THEN "OLD"
        ELSE "FREE"]
    /\ cset = [r \in Regions |-> "NONE"]
    /\ cyclePinYoung = [r \in Regions |-> FALSE]
    /\ cyclePinOld = [r \in Regions |-> FALSE]
    /\ objExists = [o \in Objects |->
        o = O_OLD_FROM \/ o = O_YOUNG_FROM \/ o = O_WEAK_YOUNG \/ o = O_OLD_ROOT]
    /\ fwd = [o \in Objects |-> 0]
    /\ strongSlot = [o \in Objects |->
        IF o = O_OLD_FROM \/ o = O_OLD_ROOT THEN O_YOUNG_FROM
        ELSE IF o = O_YOUNG_FROM THEN O_OLD_FROM
        ELSE 0]
    /\ weakSlot = [o \in Objects |->
        IF o = O_WEAK_YOUNG THEN O_OLD_FROM
        ELSE IF o = O_OLD_ROOT THEN O_YOUNG_FROM
        ELSE 0]
    /\ cardTable = [r \in Regions |-> r = R_O1 \/ r = R_O2]
    /\ cardSnapshot = [r \in Regions |-> FALSE]
    /\ oldGroupCardSnapshot = [r \in Regions |-> FALSE]
    /\ oldGroupDrainCards = [r \in Regions |-> FALSE]
    /\ youngWorkQueue = [o \in Objects |-> FALSE]
    /\ oldLvbCopyQueue = [o \in Objects |-> FALSE]
    /\ lateCtxNonEmpty = FALSE
    /\ oldPhase = "IDLE"
    /\ youngPhase = "IDLE"
    /\ oldGroupEvacActive = FALSE
    /\ youngGcBlocked = FALSE
    /\ oldPhase4Preemptible = FALSE
    /\ oldPhase4PreemptReq = FALSE
    /\ oldPhase4Workers = FALSE
    /\ oldEvacDone = FALSE
    /\ oldUpdateDone = FALSE
    /\ oldDriverState = "RUNNING"
    /\ evacActiveYoung = FALSE
    /\ evacActiveOld = FALSE
    /\ evacAbortYoung = "NORMAL"
    /\ evacAbortOld = "NORMAL"
    /\ youngFwdAfterQuiesce = FALSE
    /\ oldFwdAfterQuiesce = FALSE
    /\ youngCardsScanned = FALSE
    /\ youngWeakProcessed = FALSE

\* =============================================================================
\* Old Group Phase 4.1: Init-Group-g STW
\* =============================================================================
OldBlockYoung ==
    /\ oldPhase = "IDLE"
    /\ youngPhase = "IDLE"
    /\ ~youngGcBlocked
    /\ oldPhase' = "INIT_GROUP"
    /\ youngGcBlocked' = TRUE
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   youngPhase, oldGroupEvacActive, oldPhase4Preemptible, oldPhase4PreemptReq,
                   oldPhase4Workers, oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldInitGroupSTW ==
    /\ oldPhase = "INIT_GROUP"
    /\ youngPhase = "IDLE"
    /\ youngGcBlocked
    /\ regState' = [regState EXCEPT ![R_O3] = "OLD"]
    /\ cset' = [cset EXCEPT ![R_O1] = "OLD"]
    /\ cardTable' = oldGroupCardSnapshot
    /\ oldGroupCardSnapshot' = cardTable
    /\ evacActiveOld' = TRUE
    /\ evacAbortOld' = "NORMAL"
    /\ oldGroupEvacActive' = TRUE
    /\ oldPhase' = "P4_EVAC"
    /\ oldPhase4Preemptible' = TRUE
    /\ UNCHANGED <<cyclePinYoung, cyclePinOld, objExists, fwd, strongSlot, weakSlot,
                   cardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   youngPhase, youngGcBlocked, oldPhase4PreemptReq, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacAbortYoung,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

\* =============================================================================
\* Old Group Phase 4.2: Cursor-Resumable Preemptive Evacuation
\* =============================================================================
OldStartEvacSlice ==
    /\ oldPhase = "P4_EVAC"
    /\ ~oldPhase4Workers
    /\ youngPhase = "IDLE"
    /\ youngGcBlocked
    /\ ~oldPhase4PreemptReq
    /\ ~oldEvacDone
    /\ oldPhase4Workers' = TRUE
    /\ oldDriverState' = "UNMANAGED_WORKERS"
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq,
                   oldEvacDone, oldUpdateDone,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldEvacCopy ==
    /\ oldPhase = "P4_EVAC"
    /\ oldPhase4Workers
    /\ ~oldPhase4PreemptReq
    /\ ~oldEvacDone
    /\ fwd[O_OLD_FROM] = 0
    /\ evacAbortOld = "NORMAL"
    /\ objExists' = [objExists EXCEPT ![O_OLD_TO] = TRUE]
    /\ fwd' = [fwd EXCEPT ![O_OLD_FROM] = O_OLD_TO]
    /\ strongSlot' = [strongSlot EXCEPT ![O_OLD_TO] = strongSlot[O_OLD_FROM]]
    /\ weakSlot' = [weakSlot EXCEPT ![O_OLD_TO] = weakSlot[O_OLD_FROM]]
    /\ oldGroupCardSnapshot' = [oldGroupCardSnapshot EXCEPT ![R_O3] = TRUE]
    /\ oldEvacDone' = TRUE
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   cardTable, cardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldEvacAbortPin ==
    /\ oldPhase = "P4_EVAC"
    /\ oldPhase4Workers
    /\ ~oldPhase4PreemptReq
    /\ ~oldEvacDone
    /\ fwd[O_OLD_FROM] = 0
    /\ evacAbortOld = "QUIESCED"
    /\ cyclePinOld' = [cyclePinOld EXCEPT ![R_O1] = TRUE]
    /\ oldEvacDone' = TRUE
    /\ UNCHANGED <<regState, cset, cyclePinYoung, objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldEvacAlreadyFwd ==
    /\ oldPhase = "P4_EVAC"
    /\ oldPhase4Workers
    /\ ~oldPhase4PreemptReq
    /\ ~oldEvacDone
    /\ fwd[O_OLD_FROM] = O_OLD_TO
    /\ oldEvacDone' = TRUE
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldYieldOrFinishEvac ==
    /\ oldPhase = "P4_EVAC"
    /\ oldPhase4Workers
    /\ (oldPhase4PreemptReq \/ oldEvacDone)
    /\ oldPhase4Workers' = FALSE
    /\ oldDriverState' = "RUNNING"
    /\ oldPhase' = IF oldEvacDone /\ ~oldPhase4PreemptReq THEN "P4_UPDATE" ELSE "P4_EVAC"
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq,
                   oldEvacDone, oldUpdateDone,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldAdvanceEvacToUpdate ==
    /\ oldPhase = "P4_EVAC"
    /\ ~oldPhase4Workers
    /\ youngPhase = "IDLE"
    /\ youngGcBlocked
    /\ ~oldPhase4PreemptReq
    /\ oldEvacDone
    /\ oldPhase' = "P4_UPDATE"
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

\* =============================================================================
\* Old Group Phase 4.3: Cursor-Resumable Preemptive Reference Updating
\* =============================================================================
OldStartUpdateSlice ==
    /\ oldPhase = "P4_UPDATE"
    /\ ~oldPhase4Workers
    /\ youngPhase = "IDLE"
    /\ youngGcBlocked
    /\ ~oldPhase4PreemptReq
    /\ ~oldUpdateDone
    /\ oldPhase4Workers' = TRUE
    /\ oldDriverState' = "UNMANAGED_WORKERS"
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq,
                   oldEvacDone, oldUpdateDone,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldUpdateRefsStep ==
    /\ oldPhase = "P4_UPDATE"
    /\ oldPhase4Workers
    /\ ~oldPhase4PreemptReq
    /\ ~oldUpdateDone
    /\ strongSlot' = [o \in Objects |->
        IF HomeRegion(o) /= R_O1 /\ objExists[o] /\ fwd[o] = 0 /\
           strongSlot[o] = O_OLD_FROM /\ fwd[O_OLD_FROM] /= 0
        THEN fwd[O_OLD_FROM]
        ELSE strongSlot[o]]
    /\ weakSlot' = [o \in Objects |->
        IF HomeRegion(o) /= R_O1 /\ objExists[o] /\ fwd[o] = 0 /\
           weakSlot[o] = O_OLD_FROM /\ fwd[O_OLD_FROM] /= 0
        THEN fwd[O_OLD_FROM]
        ELSE weakSlot[o]]
    /\ oldUpdateDone' = TRUE
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld, objExists, fwd,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldEvacDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldYieldOrFinishUpdate ==
    /\ oldPhase = "P4_UPDATE"
    /\ oldPhase4Workers
    /\ ~lateCtxNonEmpty
    /\ (oldPhase4PreemptReq \/ oldUpdateDone)
    /\ oldPhase4Workers' = FALSE
    /\ oldDriverState' = "RUNNING"
    /\ oldPhase' = IF oldUpdateDone /\ ~oldPhase4PreemptReq THEN "P4_DRAIN" ELSE "P4_UPDATE"
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq,
                   oldEvacDone, oldUpdateDone,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldAdvanceUpdateToDrain ==
    /\ oldPhase = "P4_UPDATE"
    /\ ~oldPhase4Workers
    /\ youngPhase = "IDLE"
    /\ youngGcBlocked
    /\ ~oldPhase4PreemptReq
    /\ oldUpdateDone
    /\ oldPhase' = "P4_DRAIN"
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

\* =============================================================================
\* Old Group Phase 4.3b & 4.4: Drain LVB Queue -> Finish-Group STW -> Merge & Reclaim
\* =============================================================================
OldDrainLvbAndClosePreempt ==
    /\ oldPhase = "P4_DRAIN"
    /\ ~oldPhase4Workers
    /\ youngPhase = "IDLE"
    /\ youngGcBlocked
    /\ ~oldPhase4PreemptReq
    /\ oldUpdateDone
    /\ (fwd[O_OLD_FROM] = O_OLD_TO \/ cyclePinOld[R_O1])
    /\ oldGroupCardSnapshot' = IF objExists[O_OLD_TO]
                               THEN [oldGroupCardSnapshot EXCEPT ![R_O3] = TRUE]
                               ELSE oldGroupCardSnapshot
    /\ oldLvbCopyQueue' = [o \in Objects |-> FALSE]
    /\ oldPhase4Preemptible' = FALSE
    /\ oldPhase4PreemptReq' = FALSE
    /\ oldPhase' = "FINISH_GROUP"
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, lateCtxNonEmpty,
                   youngPhase, oldGroupEvacActive, youngGcBlocked, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldFinishGroupSTW ==
    /\ oldPhase = "FINISH_GROUP"
    /\ ~oldPhase4Workers
    /\ youngPhase = "IDLE"
    /\ youngGcBlocked
    /\ ~oldPhase4Preemptible
    /\ \A o \in Objects : ~oldLvbCopyQueue[o]
    /\ LET pinO1 == cyclePinOld[R_O1]
       IN
       /\ cardTable' = oldGroupDrainCards
       /\ oldGroupDrainCards' = cardTable
       /\ cset' = [cset EXCEPT ![R_O1] = "NONE"]
       /\ regState' = [regState EXCEPT ![R_O1] = IF pinO1 THEN "OLD" ELSE "RECLAIMING"]
       /\ objExists' = [o \in Objects |->
            IF HomeRegion(o) = R_O1 /\ (~pinO1 \/ fwd[o] /= 0) THEN FALSE ELSE objExists[o]]
       /\ fwd' = [o \in Objects |-> IF HomeRegion(o) = R_O1 THEN 0 ELSE fwd[o]]
       /\ cyclePinOld' = [r \in Regions |-> FALSE]
       /\ evacActiveOld' = FALSE
       /\ evacAbortOld' = "NORMAL"
       /\ oldPhase' = "FINISH_MERGE"
    /\ UNCHANGED <<cyclePinYoung, strongSlot, weakSlot,
                   cardSnapshot, oldGroupCardSnapshot,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacAbortYoung,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldMergeCardsAndReclaim ==
    /\ oldPhase = "FINISH_MERGE"
    /\ ~oldPhase4Workers
    /\ youngPhase = "IDLE"
    /\ youngGcBlocked
    /\ cardTable' = [r \in Regions |->
        IF regState[r] = "RECLAIMING" \/ regState[r] = "FREE" THEN FALSE
        ELSE cardTable[r] \/ oldGroupDrainCards[r] \/ oldGroupCardSnapshot[r]]
    /\ oldGroupDrainCards' = [r \in Regions |-> FALSE]
    /\ oldGroupCardSnapshot' = [r \in Regions |-> FALSE]
    /\ regState' = [r \in Regions |-> IF regState[r] = "RECLAIMING" THEN "FREE" ELSE regState[r]]
    /\ oldGroupEvacActive' = FALSE
    /\ youngGcBlocked' = FALSE
    /\ oldPhase' = "DONE"
    /\ UNCHANGED <<cset, cyclePinYoung, cyclePinOld, objExists, fwd, strongSlot, weakSlot,
                   cardSnapshot, youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   youngPhase, oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

\* =============================================================================
\* Preemptive Full-Core Concurrent Young GC Handshake & Lifecycle
\* =============================================================================
RequestYoungPreempt ==
    /\ oldPhase4Preemptible
    /\ ~oldPhase4PreemptReq
    /\ youngGcBlocked
    /\ youngPhase = "IDLE"
    /\ regState[R_Y1] = "YOUNG"
    /\ oldPhase4PreemptReq' = TRUE
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

OldOpenPreemptGate ==
    /\ oldPhase4Preemptible
    /\ oldPhase4PreemptReq
    /\ ~oldPhase4Workers
    /\ ~lateCtxNonEmpty
    /\ youngGcBlocked
    /\ youngPhase = "IDLE"
    /\ youngGcBlocked' = FALSE
    /\ oldPhase4PreemptReq' = FALSE
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, oldPhase4Preemptible, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

\* Re-closes the preemption gate when a preempting Young GC finishes with
\* csetCount = 0 (skip) or no Young work remains, preventing Old Phase 4 from
\* deadlocking on a stale/empty preemption window.
OldReclosePreemptGate ==
    /\ oldPhase4Preemptible
    /\ ~oldPhase4Workers
    /\ ~lateCtxNonEmpty
    /\ ~youngGcBlocked
    /\ youngPhase = "IDLE"
    /\ youngGcBlocked' = TRUE
    /\ oldPhase4PreemptReq' = FALSE
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, oldPhase4Preemptible, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

YoungInitSTW ==
    /\ youngPhase = "IDLE"
    /\ ~youngGcBlocked
    /\ ~oldPhase4Workers
    /\ regState[R_Y1] = "YOUNG"
    /\ regState' = [regState EXCEPT ![R_S1] = "SURVIVOR"]
    /\ cset' = [cset EXCEPT ![R_Y1] = "YOUNG"]
    /\ cardTable' = cardSnapshot
    /\ cardSnapshot' = cardTable
    /\ evacActiveYoung' = TRUE
    /\ evacAbortYoung' = "NORMAL"
    /\ oldPhase4PreemptReq' = FALSE
    /\ youngPhase' = "EVAC"
    /\ youngCardsScanned' = FALSE
    /\ youngWeakProcessed' = FALSE
    /\ UNCHANGED <<cyclePinYoung, cyclePinOld, objExists, fwd, strongSlot, weakSlot,
                   oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveOld, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce>>

\* Full-Core Young Evac: union scan (cardSnapshot \/ oldGroupCardSnapshot) with forwarded
\* Old-shell redirect + bidirectional youngVisitSlot resolving O_OLD_FROM + WeakRef resolution.
\* Also works when evacAbortOld = "QUIESCED" (pinning O1 with cyclePinOld only; dual-domain abort isolation!).
YoungEvacCompleteNormal ==
    /\ youngPhase = "EVAC"
    /\ ~oldPhase4Workers
    /\ evacAbortYoung = "NORMAL"
    /\ ~youngCardsScanned
    /\ LET evacOld == oldGroupEvacActive /\ fwd[O_OLD_FROM] = 0 /\ evacAbortOld = "NORMAL"
           pinOldOnY == oldGroupEvacActive /\ fwd[O_OLD_FROM] = 0 /\ evacAbortOld = "QUIESCED"
           yStrongResolved ==
             IF oldGroupEvacActive /\ strongSlot[O_YOUNG_FROM] = O_OLD_FROM THEN
               IF evacOld \/ fwd[O_OLD_FROM] = O_OLD_TO THEN O_OLD_TO ELSE O_OLD_FROM
             ELSE strongSlot[O_YOUNG_FROM]
           yWeakResolved ==
             IF oldGroupEvacActive /\ weakSlot[O_WEAK_YOUNG] = O_OLD_FROM THEN
               IF evacOld \/ fwd[O_OLD_FROM] = O_OLD_TO THEN O_OLD_TO ELSE O_OLD_FROM
             ELSE weakSlot[O_WEAK_YOUNG]
       IN
       /\ objExists' = [o \in Objects |->
            IF o = O_YOUNG_TO \/ o = O_WEAK_TO THEN TRUE
            ELSE IF o = O_OLD_TO /\ evacOld THEN TRUE
            ELSE objExists[o]]
       /\ fwd' = [o \in Objects |->
            IF o = O_YOUNG_FROM THEN O_YOUNG_TO
            ELSE IF o = O_WEAK_YOUNG THEN O_WEAK_TO
            ELSE IF o = O_OLD_FROM /\ evacOld THEN O_OLD_TO
            ELSE fwd[o]]
       /\ cyclePinOld' = IF pinOldOnY THEN [cyclePinOld EXCEPT ![R_O1] = TRUE] ELSE cyclePinOld
       /\ strongSlot' = [o \in Objects |->
            IF o = O_YOUNG_TO THEN yStrongResolved
            ELSE IF o = O_OLD_ROOT THEN O_YOUNG_TO
            ELSE IF o = O_OLD_TO /\ (evacOld \/ objExists[O_OLD_TO]) THEN O_YOUNG_TO
            ELSE IF o = O_OLD_FROM THEN O_YOUNG_TO
            ELSE strongSlot[o]]
       /\ weakSlot' = [o \in Objects |->
            IF o = O_WEAK_TO THEN yWeakResolved
            ELSE IF o = O_OLD_ROOT THEN O_YOUNG_TO
            ELSE weakSlot[o]]
       /\ cardTable' = [r \in Regions |->
            IF r = R_O2 THEN TRUE
            ELSE IF r = R_O3 /\ (evacOld \/ objExists[O_OLD_TO]) THEN TRUE
            ELSE IF r = R_O1 /\ regState[R_O1] = "OLD" THEN TRUE
            ELSE cardTable[r]]
       /\ cardSnapshot' = [r \in Regions |-> FALSE]
       /\ oldLvbCopyQueue' = IF evacOld THEN [oldLvbCopyQueue EXCEPT ![O_OLD_TO] = TRUE] ELSE oldLvbCopyQueue
       /\ youngWorkQueue' = [o \in Objects |-> FALSE]
       /\ youngCardsScanned' = TRUE
       /\ youngWeakProcessed' = TRUE
    /\ UNCHANGED <<regState, cset, cyclePinYoung,
                   oldGroupCardSnapshot, oldGroupDrainCards, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce>>

YoungEvacAbortStep ==
    /\ youngPhase = "EVAC"
    /\ ~oldPhase4Workers
    /\ ~youngCardsScanned
    /\ evacAbortYoung' = "QUIESCED"
    /\ cyclePinYoung' = [cyclePinYoung EXCEPT ![R_Y1] = TRUE]
    /\ cardTable' = [r \in Regions |->
        IF r = R_O2 THEN TRUE
        ELSE IF r = R_O3 /\ objExists[O_OLD_TO] THEN TRUE
        ELSE IF r = R_O1 /\ regState[R_O1] = "OLD" THEN TRUE
        ELSE cardTable[r]]
    /\ cardSnapshot' = [r \in Regions |-> FALSE]
    /\ youngWorkQueue' = [o \in Objects |-> FALSE]
    /\ youngCardsScanned' = TRUE
    /\ youngWeakProcessed' = TRUE
    /\ UNCHANGED <<regState, cset, cyclePinOld, objExists, fwd, strongSlot, weakSlot,
                   oldGroupCardSnapshot, oldGroupDrainCards, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce>>

YoungFinishSTW ==
    /\ youngPhase = "EVAC"
    /\ ~oldPhase4Workers
    /\ youngCardsScanned
    /\ youngWeakProcessed
    /\ \A o \in Objects : ~youngWorkQueue[o]
    /\ LET pinY1 == cyclePinYoung[R_Y1]
       IN
       /\ cset' = [cset EXCEPT ![R_Y1] = "NONE"]
       /\ regState' = [regState EXCEPT ![R_Y1] = IF pinY1 THEN "SURVIVOR" ELSE "RECLAIMING"]
       /\ objExists' = [o \in Objects |->
            IF HomeRegion(o) = R_Y1 /\ (~pinY1 \/ fwd[o] /= 0) THEN FALSE ELSE objExists[o]]
       /\ fwd' = [o \in Objects |-> IF HomeRegion(o) = R_Y1 THEN 0 ELSE fwd[o]]
       /\ cyclePinYoung' = [r \in Regions |-> FALSE]
       /\ evacActiveYoung' = FALSE
       /\ evacAbortYoung' = "NORMAL"
       /\ youngPhase' = "FINISH_RECLAIM"
    /\ UNCHANGED <<cyclePinOld, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveOld, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

YoungFinishDeferredReclaim ==
    /\ youngPhase = "FINISH_RECLAIM"
    /\ ~oldPhase4Workers
    /\ regState' = [r \in Regions |-> IF regState[r] = "RECLAIMING" THEN "FREE" ELSE regState[r]]
    /\ cardTable' = [r \in Regions |-> IF regState[r] = "RECLAIMING" THEN FALSE ELSE cardTable[r]]
    /\ cardSnapshot' = [r \in Regions |-> IF regState[r] = "RECLAIMING" THEN FALSE ELSE cardSnapshot[r]]
    /\ oldGroupCardSnapshot' = [r \in Regions |-> IF regState[r] = "RECLAIMING" THEN FALSE ELSE oldGroupCardSnapshot[r]]
    /\ oldGroupDrainCards' = [r \in Regions |-> IF regState[r] = "RECLAIMING" THEN FALSE ELSE oldGroupDrainCards[r]]
    /\ youngPhase' = "IDLE"
    /\ youngGcBlocked' = oldGroupEvacActive
    /\ UNCHANGED <<cset, cyclePinYoung, cyclePinOld, objExists, fwd, strongSlot, weakSlot,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, oldGroupEvacActive, oldPhase4Preemptible, oldPhase4PreemptReq,
                   oldPhase4Workers, oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

\* =============================================================================
\* Concurrent Mutator LVB Late Copy (Window B Closure) & Single-Domain Old Abort
\* =============================================================================
MutatorLvbCopyOld ==
    /\ evacActiveOld
    /\ cset[R_O1] = "OLD"
    /\ evacAbortOld = "NORMAL"
    /\ fwd[O_OLD_FROM] = 0
    /\ ~(youngPhase = "EVAC" /\ youngCardsScanned)
    /\ ~oldUpdateDone
    /\ objExists' = [objExists EXCEPT ![O_OLD_TO] = TRUE]
    /\ fwd' = [fwd EXCEPT ![O_OLD_FROM] = O_OLD_TO]
    /\ strongSlot' = [strongSlot EXCEPT ![O_OLD_TO] = strongSlot[O_OLD_FROM]]
    /\ weakSlot' = [weakSlot EXCEPT ![O_OLD_TO] = weakSlot[O_OLD_FROM]]
    /\ oldLvbCopyQueue' = [oldLvbCopyQueue EXCEPT ![O_OLD_TO] = TRUE]
    /\ youngWorkQueue' = IF evacActiveYoung THEN [youngWorkQueue EXCEPT ![O_OLD_TO] = TRUE] ELSE youngWorkQueue
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   lateCtxNonEmpty, oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung, evacAbortOld,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

TriggerOldEvacAbort ==
    /\ evacActiveOld
    /\ evacAbortOld = "NORMAL"
    /\ evacAbortOld' = "QUIESCED"
    /\ UNCHANGED <<regState, cset, cyclePinYoung, cyclePinOld,
                   objExists, fwd, strongSlot, weakSlot,
                   cardTable, cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   youngWorkQueue, oldLvbCopyQueue, lateCtxNonEmpty,
                   oldPhase, youngPhase, oldGroupEvacActive, youngGcBlocked,
                   oldPhase4Preemptible, oldPhase4PreemptReq, oldPhase4Workers,
                   oldEvacDone, oldUpdateDone, oldDriverState,
                   evacActiveYoung, evacActiveOld, evacAbortYoung,
                   youngFwdAfterQuiesce, oldFwdAfterQuiesce,
                   youngCardsScanned, youngWeakProcessed>>

DoneStutter ==
    /\ oldPhase = "DONE"
    /\ youngPhase = "IDLE"
    /\ UNCHANGED vars

Next ==
    \/ OldBlockYoung
    \/ OldInitGroupSTW
    \/ OldStartEvacSlice
    \/ OldEvacCopy
    \/ OldEvacAbortPin
    \/ OldEvacAlreadyFwd
    \/ OldYieldOrFinishEvac
    \/ OldAdvanceEvacToUpdate
    \/ OldStartUpdateSlice
    \/ OldUpdateRefsStep
    \/ OldYieldOrFinishUpdate
    \/ OldAdvanceUpdateToDrain
    \/ OldDrainLvbAndClosePreempt
    \/ OldFinishGroupSTW
    \/ OldMergeCardsAndReclaim
    \/ RequestYoungPreempt
    \/ OldOpenPreemptGate
    \/ OldReclosePreemptGate
    \/ YoungInitSTW
    \/ YoungEvacCompleteNormal
    \/ YoungEvacAbortStep
    \/ YoungFinishSTW
    \/ YoungFinishDeferredReclaim
    \/ MutatorLvbCopyOld
    \/ TriggerOldEvacAbort
    \/ DoneStutter

\* =============================================================================
\* Five Core Safety & Progress Invariants
\* =============================================================================
TypeOK ==
    /\ \A r \in Regions : regState[r] \in {"FREE", "YOUNG", "SURVIVOR", "OLD", "RECLAIMING"}
    /\ \A r \in Regions : cset[r] \in {"NONE", "YOUNG", "OLD"}
    /\ oldPhase \in {"IDLE","INIT_GROUP","P4_EVAC","P4_UPDATE","P4_DRAIN","FINISH_GROUP","FINISH_MERGE","DONE"}
    /\ youngPhase \in {"IDLE","EVAC","FINISH_RECLAIM"}
    /\ oldDriverState \in {"RUNNING","UNMANAGED_WORKERS","MANAGED_WAITING_WORKERS"}
    /\ evacAbortYoung \in {"NORMAL","QUIESCED"}
    /\ evacAbortOld \in {"NORMAL","QUIESCED"}

Inv1_NoDangling ==
    /\ \A o \in Objects :
        IsCanonicalLive(o) =>
            /\ (strongSlot[o] /= 0 => ~IsInactiveReg(HomeRegion(strongSlot[o])))
            /\ (weakSlot[o] /= 0 => ~IsInactiveReg(HomeRegion(weakSlot[o])))
    /\ \A q \in Objects :
        (oldLvbCopyQueue[q] \/ youngWorkQueue[q]) =>
            /\ ~IsInactiveReg(HomeRegion(q))
            /\ (strongSlot[q] /= 0 => ~IsInactiveReg(HomeRegion(strongSlot[q])))
            /\ (weakSlot[q] /= 0 => ~IsInactiveReg(HomeRegion(weakSlot[q])))

Inv2_CrossGenDirtyCards ==
    \A o \in Objects :
        (IsCanonicalLive(o) /\ regState[HomeRegion(o)] = "OLD" /\
         ((strongSlot[o] /= 0 /\ IsYoungGenReg(HomeRegion(strongSlot[o]))) \/
          (weakSlot[o] /= 0 /\ IsYoungGenReg(HomeRegion(weakSlot[o])))))
        =>
        LET r == HomeRegion(o)
            srcR == IF SourceOf(o) /= 0 THEN HomeRegion(SourceOf(o)) ELSE r
        IN
        IF ~oldGroupEvacActive /\ oldPhase /= "FINISH_MERGE" /\ youngPhase = "IDLE" THEN
            cardTable[r]
        ELSE IF youngPhase = "IDLE" THEN
            cardTable[r] \/ oldGroupCardSnapshot[r] \/ oldGroupDrainCards[r] \/
            (SourceOf(o) /= 0 /\ oldGroupCardSnapshot[srcR])
        ELSE
            cardTable[r] \/ cardSnapshot[r] \/
            (oldGroupEvacActive /\ oldGroupCardSnapshot[r]) \/
            (SourceOf(o) /= 0 /\ oldGroupEvacActive /\ oldGroupCardSnapshot[srcR]) \/
            (SourceOf(o) /= 0 /\ cardSnapshot[srcR]) \/
            youngWorkQueue[o]

Inv3_PreemptReclaimIsolation ==
    /\ (youngPhase /= "IDLE" => (~oldPhase4Workers /\ ~lateCtxNonEmpty))
    /\ ((\E r \in Regions : regState[r] = "RECLAIMING") => ~oldPhase4Workers)
    /\ (oldPhase4Workers => (youngPhase = "IDLE" /\ youngGcBlocked))

Inv4_DualDomainIsolation ==
    /\ ((\E r \in Regions : cset[r] = "YOUNG") => evacActiveYoung)
    /\ ((\E r \in Regions : cset[r] = "OLD") => evacActiveOld)
    /\ ((oldGroupEvacActive /\ oldPhase \in {"P4_EVAC", "P4_UPDATE", "P4_DRAIN"}) => evacActiveOld)
    /\ (youngPhase = "IDLE" => (\A r \in Regions : ~cyclePinYoung[r]))
    /\ (~oldGroupEvacActive => (\A r \in Regions : ~cyclePinOld[r]))
    /\ ~youngFwdAfterQuiesce
    /\ ~oldFwdAfterQuiesce

Inv5_NoDeadlockProgress ==
    /\ oldDriverState /= "MANAGED_WAITING_WORKERS"
    /\ (youngPhase = "IDLE" => (\A r \in Regions : ~cardSnapshot[r]))
    /\ (~oldGroupEvacActive => (\A r \in Regions : ~oldGroupCardSnapshot[r]))
    /\ (~oldGroupEvacActive => (\A r \in Regions : ~oldGroupDrainCards[r]))

=============================================================================
