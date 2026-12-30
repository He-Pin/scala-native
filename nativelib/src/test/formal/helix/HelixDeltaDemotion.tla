------------------------- MODULE HelixDeltaDemotion -------------------------
(*
 * Formal TLA+ specification (Snowcat-typed for Apalache 0.63.0) of Helix GC's
 * Phase 4 Double-Buffered Delta-to-RSet Demotion & 3-State Card Encoding.
 *
 * Exact 1-to-1 correspondence with HelixDeltaDemotion.lean and C runtime:
 *   - CardVal: "CLEAN" (0), "DIRTY" (1, mutator inline atomic monotonic store),
 *              "YOUNG_ONLY" (2, carried-over Old->Young, skipped by Old Phase 4.3)
 *   - CasDemoteYoungOnly: CAS(0 -> 2) in workerOldMergeCards & workerYoungEvac
 *   - Double-buffered oldDeltaCards <-> oldGroupDeltaSnap swapped at Init-Group-g STW
 *   - Phase 4.2 Group 0 To-Space evacuation copy (`C_G0_TO`, marked in
 *     `oldGroupCardSnapshot`) + Phase 4.3 future-group routing into `groupRSet1`
 *   - Rescued pinned Group 0 region (`C_G0`) marked into `oldDeltaCards` at
 *     Finish-Group-0 STW
 *   - Mid-Group-1 mutator writes (`MutatorWriteG1NewDuringG1` obeying LVB
 *     To-Space invariant) and preemptive Young GCs across PRE_G0, G0_ACTIVE,
 *     BETWEEN, and G1_ACTIVE.
 *
 * Verified Safety & Amortized Scan-Elimination Invariants:
 *   Inv1_NoDanglingFutureGroup  - Pre-reclaim coverage + zero dangling pointers
 *                                 to reclaimed Group 1 (matching Lean 1-to-1).
 *   Inv2_CrossGenYoungPreserved - Persistent Old->Young card cYoung never lost.
 *   Inv3_IdleCardTablesZero     - Auxiliary card tables strictly clean when idle.
 *   Inv4_NoSpuriousG1YoungRescan - Quiet persistent Old->Young card cYoung is
 *                                  NEVER rescanned by Group 1!
 *)
EXTENDS Integers, FiniteSets

\* 5 Representative Cards:
\*   1 = C_YOUNG (non-Group Old card with persistent Old->Young ref; quiet after Init-G0)
\*   2 = C_MUT   (non-Group Old card receiving mutator writes targeting Group 1)
\*   3 = C_G0    (card inside Group 0 region; skipped by G0 Phase 4.3; rescued if pinned)
\*   4 = C_G0_TO (card inside Group 0 To-Space copy created in Phase 4.2; routed in G0 Phase 4.3)
\*   5 = C_PROMO (non-Group Old card starting as YOUNG_ONLY (2) whose Young target is
\*                promoted into Group 1 during a co-running pre-G0 Young GC via either
\*                workerYoungEvac youngVisitSlot or mutator LVB helixLoadBarrierEvacSlow)
C_YOUNG   == 1
C_MUT     == 2
C_G0      == 3
C_G0_TO   == 4
C_G0_TO_Y == 5
C_PROMO   == 6
C_LATE_Y  == 7
Cards == {1, 2, 3, 4, 5, 6, 7}

VARIABLES
    \* @type: Str;
    phase,                \* "PRE_G0","G0_ACTIVE","G0_MERGE","BETWEEN","G1_ACTIVE","G1_MERGE","DONE"
    \* @type: Bool;
    ygcActive,
    \* @type: Bool;
    g0Pinned,
    \* @type: Bool;
    g0Exists,
    \* @type: Bool;
    g0ToCreated,
    \* @type: Bool;
    g0ToYCreated,
    \* @type: Bool;
    g0LateYCreated,
    \* @type: Bool;
    g1Reclaimed,
    \* @type: Bool;
    g0Scanned,
    \* @type: Bool;
    g1Scanned,
    \* @type: Bool;
    snapYoungConsumed,
    \* @type: Int;
    snapYoungScansInGroup,
    \* @type: Int -> Str;
    slotRef,              \* "NONE", "TO_G1_OLD", "TO_G1_NEW"
    \* @type: Int -> Str;
    cardTable,            \* "CLEAN", "DIRTY", "YOUNG_ONLY"
    \* @type: Int -> Str;
    cardSnapshot,         \* "CLEAN", "DIRTY", "YOUNG_ONLY"
    \* @type: Int -> Str;
    oldGroupCardSnapshot, \* "CLEAN", "DIRTY", "YOUNG_ONLY"
    \* @type: Int -> Str;
    oldGroupDrainCards,   \* "CLEAN", "DIRTY", "YOUNG_ONLY"
    \* @type: Int -> Bool;
    oldDeltaCards,
    \* @type: Int -> Bool;
    oldGroupDeltaSnap,
    \* @type: Int -> Bool;
    groupRSet1,
    \* @type: Bool;
    g1ScannedCYoung

vars == <<
    phase, ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
    g0LateYCreated, g1Reclaimed, g0Scanned, g1Scanned, snapYoungConsumed,
    snapYoungScansInGroup, slotRef, cardTable, cardSnapshot,
    oldGroupCardSnapshot, oldGroupDrainCards, oldDeltaCards,
    oldGroupDeltaSnap, groupRSet1, g1ScannedCYoung
>>

\* @type: Str => Bool;
IsNonZero(v) == v /= "CLEAN"

\* @type: Str => Str;
CasDemoteYoungOnly(cur) ==
    IF cur = "CLEAN" THEN "YOUNG_ONLY" ELSE cur

\* @type: Int => Bool;
YoungScansCard(c) ==
    IsNonZero(cardSnapshot[c]) \/ (~snapYoungConsumed /\ IsNonZero(oldGroupCardSnapshot[c]))

\* @type: Int => Bool;
IsYoungCovered(c) ==
    \/ IsNonZero(cardTable[c])
    \/ IsNonZero(cardSnapshot[c])
    \/ (~snapYoungConsumed /\ IsNonZero(oldGroupCardSnapshot[c]))
    \/ IsNonZero(oldGroupDrainCards[c])

\* @type: Int => Bool;
IsCoveredForG1(c) ==
    \/ groupRSet1[c]
    \/ cardTable[c] = "DIRTY"
    \/ cardSnapshot[c] = "DIRTY"
    \/ oldGroupDrainCards[c] = "DIRTY"
    \/ oldDeltaCards[c]
    \/ (phase = "G0_ACTIVE" /\ ~g0Scanned /\
        (oldGroupCardSnapshot[c] = "DIRTY" \/ oldGroupDeltaSnap[c]))
    \/ (phase = "G1_ACTIVE" /\ ~g1Scanned /\
        (oldGroupCardSnapshot[c] = "DIRTY" \/ oldGroupDeltaSnap[c]))

Init ==
    /\ phase = "PRE_G0"
    /\ ygcActive = FALSE
    /\ g0Pinned = FALSE
    /\ g0Exists = TRUE
    /\ g0ToCreated = FALSE
    /\ g0ToYCreated = FALSE
    /\ g0LateYCreated = FALSE
    /\ g1Reclaimed = FALSE
    /\ g0Scanned = FALSE
    /\ g1Scanned = FALSE
    /\ snapYoungConsumed = FALSE
    /\ snapYoungScansInGroup = 0
    /\ slotRef = [c \in Cards |-> IF c = C_G0 THEN "TO_G1_OLD" ELSE "NONE"]
    /\ cardTable = [c \in Cards |->
        IF c = C_YOUNG THEN "DIRTY"
        ELSE IF c = C_PROMO THEN "YOUNG_ONLY"
        ELSE "CLEAN"]
    /\ cardSnapshot = [c \in Cards |-> "CLEAN"]
    /\ oldGroupCardSnapshot = [c \in Cards |-> "CLEAN"]
    /\ oldGroupDrainCards = [c \in Cards |-> "CLEAN"]
    /\ oldDeltaCards = [c \in Cards |-> c = C_G0]
    /\ oldGroupDeltaSnap = [c \in Cards |-> FALSE]
    /\ groupRSet1 = [c \in Cards |-> FALSE]
    /\ g1ScannedCYoung = FALSE

\* Mutator writes a reference targeting future Group 1 into C_MUT before Group 1
\* starts and executes the 2-instruction inline atomic monotonic write barrier.
MutatorWriteFutureG1 ==
    /\ phase \in {"PRE_G0", "G0_ACTIVE", "G0_MERGE", "BETWEEN"}
    /\ slotRef' = [slotRef EXCEPT ![C_MUT] = "TO_G1_OLD"]
    /\ cardTable' = [cardTable EXCEPT ![C_MUT] = "DIRTY"]
    /\ UNCHANGED <<phase, ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, g1Scanned,
                   snapYoungConsumed, snapYoungScansInGroup, cardSnapshot,
                   oldGroupCardSnapshot, oldGroupDrainCards, oldDeltaCards,
                   oldGroupDeltaSnap, groupRSet1, g1ScannedCYoung>>

\* During Group 1 active phase, Init-Group-1 STW pinned conservative roots and
\* armed HELIX_EVAC_ACTIVE_OLD, so the LVB enforces the To-Space invariant: any
\* Group 1 pointer loaded & written by a mutator is TO_G1_NEW (never TO_G1_OLD).
MutatorWriteG1NewDuringG1 ==
    /\ phase = "G1_ACTIVE"
    /\ slotRef' = [slotRef EXCEPT ![C_MUT] = "TO_G1_NEW"]
    /\ cardTable' = [cardTable EXCEPT ![C_MUT] = "DIRTY"]
    /\ UNCHANGED <<phase, ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, g1Scanned,
                   snapYoungConsumed, snapYoungScansInGroup, cardSnapshot,
                   oldGroupCardSnapshot, oldGroupDrainCards, oldDeltaCards,
                   oldGroupDeltaSnap, groupRSet1, g1ScannedCYoung>>

InitGroup0STW ==
    /\ phase = "PRE_G0"
    /\ ~ygcActive
    /\ phase' = "G0_ACTIVE"
    /\ g0Scanned' = FALSE
    /\ snapYoungConsumed' = FALSE
    /\ snapYoungScansInGroup' = 0
    /\ cardTable' = oldGroupCardSnapshot
    /\ oldGroupCardSnapshot' = cardTable
    /\ oldDeltaCards' = oldGroupDeltaSnap
    /\ oldGroupDeltaSnap' = oldDeltaCards
    /\ UNCHANGED <<ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g1Scanned, slotRef, cardSnapshot,
                   oldGroupDrainCards, groupRSet1, g1ScannedCYoung>>

\* Phase 4.2 (`workerOldEvacGroup`): copies live Group 0 object from C_G0 to
\* To-Space C_G0_TO and marks `oldGroupCardSnapshot[C_G0_TO] = "DIRTY"`
\* (`inOldPhase4EvacWorker` path in HelixCollector.c); if a preemptive Young GC
\* already consumed `oldGroupCardSnapshot`, also dual-marks `cardTable` via
\* `CAS(0 -> 2)`.
Group0EvacCopy ==
    /\ phase = "G0_ACTIVE"
    /\ ~ygcActive
    /\ ~g0ToCreated
    /\ ~g0Scanned
    /\ g0ToCreated' = TRUE
    /\ slotRef' = [slotRef EXCEPT ![C_G0_TO] = slotRef[C_G0]]
    /\ oldGroupCardSnapshot' = [oldGroupCardSnapshot EXCEPT ![C_G0_TO] = "DIRTY"]
    /\ cardTable' = IF snapYoungConsumed
                    THEN [cardTable EXCEPT ![C_G0_TO] = CasDemoteYoungOnly(cardTable[C_G0_TO])]
                    ELSE cardTable
    /\ UNCHANGED <<phase, ygcActive, g0Pinned, g0Exists, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, g1Scanned,
                   snapYoungConsumed, snapYoungScansInGroup, cardSnapshot,
                   oldGroupDrainCards, oldDeltaCards, oldGroupDeltaSnap,
                   groupRSet1, g1ScannedCYoung>>

\* Phase 4.2 copy carrying an Old->Young edge (`C_G0_TO_Y`): dual-marks
\* `cardTable` via `CAS(0 -> 2)` whenever `snapYoungConsumed = TRUE`.
Group0EvacCopyWithYoung ==
    /\ phase = "G0_ACTIVE"
    /\ ~ygcActive
    /\ ~g0ToYCreated
    /\ ~g0Scanned
    /\ g0ToYCreated' = TRUE
    /\ oldGroupCardSnapshot' = [oldGroupCardSnapshot EXCEPT ![C_G0_TO_Y] = "DIRTY"]
    /\ cardTable' = IF snapYoungConsumed
                    THEN [cardTable EXCEPT ![C_G0_TO_Y] = CasDemoteYoungOnly(cardTable[C_G0_TO_Y])]
                    ELSE cardTable
    /\ UNCHANGED <<phase, ygcActive, g0Pinned, g0Exists, g0ToCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, g1Scanned,
                   snapYoungConsumed, snapYoungScansInGroup, slotRef, cardSnapshot,
                   oldGroupDrainCards, oldDeltaCards, oldGroupDeltaSnap,
                   groupRSet1, g1ScannedCYoung>>

\* Phase 4.3 late copy carrying an Old->Young edge (`C_LATE_Y`): marks ONLY
\* `cardTable` via `CAS(0 -> 2)` (never mutating `oldGroupCardSnapshot`).
Group0Phase43LateCopyWithYoung ==
    /\ phase = "G0_ACTIVE"
    /\ ~ygcActive
    /\ ~g0LateYCreated
    /\ ~g0Scanned
    /\ g0LateYCreated' = TRUE
    /\ cardTable' = [cardTable EXCEPT ![C_LATE_Y] = CasDemoteYoungOnly(cardTable[C_LATE_Y])]
    /\ UNCHANGED <<phase, ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g1Reclaimed, g0Scanned, g1Scanned, snapYoungConsumed,
                   snapYoungScansInGroup, slotRef, cardSnapshot,
                   oldGroupCardSnapshot, oldGroupDrainCards, oldDeltaCards,
                   oldGroupDeltaSnap, groupRSet1, g1ScannedCYoung>>

PinGroup0MidEvac ==
    /\ phase = "G0_ACTIVE"
    /\ ~g0Pinned
    /\ g0Pinned' = TRUE
    /\ UNCHANGED <<phase, ygcActive, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, g1Scanned,
                   snapYoungConsumed, snapYoungScansInGroup, slotRef, cardTable,
                   cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   oldDeltaCards, oldGroupDeltaSnap, groupRSet1, g1ScannedCYoung>>

\* Phase 4.3 (`workerOldUpdateRefs`): demotes future-group edges into groupRSet1
\* and, when `~snapYoungConsumed`, prunes scanned pure-Old cards (`C_MUT`,
\* `C_G0_TO`, `C_PROMO`) out of `oldGroupCardSnapshot` (`!sawYoungTarget`).
Group0UpdateAndDemote ==
    /\ phase = "G0_ACTIVE"
    /\ ~ygcActive
    /\ ~g0Scanned
    /\ (g0Pinned \/ g0ToCreated)
    /\ g0Scanned' = TRUE
    /\ groupRSet1' = [c \in Cards |->
        IF (c = C_MUT \/ c = C_G0_TO \/ c = C_PROMO) /\
           (oldGroupCardSnapshot[c] = "DIRTY" \/ oldGroupDeltaSnap[c]) /\
           slotRef[c] = "TO_G1_OLD"
        THEN TRUE
        ELSE groupRSet1[c]]
    /\ oldGroupCardSnapshot' =
        IF ~snapYoungConsumed
        THEN [oldGroupCardSnapshot EXCEPT
            ![C_MUT]   = IF oldGroupCardSnapshot[C_MUT] = "DIRTY" \/ oldGroupDeltaSnap[C_MUT]
                         THEN "CLEAN" ELSE oldGroupCardSnapshot[C_MUT],
            ![C_G0_TO] = IF oldGroupCardSnapshot[C_G0_TO] = "DIRTY" \/ oldGroupDeltaSnap[C_G0_TO]
                         THEN "CLEAN" ELSE oldGroupCardSnapshot[C_G0_TO],
            ![C_PROMO] = IF oldGroupCardSnapshot[C_PROMO] = "DIRTY" \/ oldGroupDeltaSnap[C_PROMO]
                         THEN "CLEAN" ELSE oldGroupCardSnapshot[C_PROMO]]
        ELSE oldGroupCardSnapshot
    /\ UNCHANGED <<phase, ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g1Scanned, snapYoungConsumed,
                   snapYoungScansInGroup, slotRef, cardTable, cardSnapshot,
                   oldGroupDrainCards, oldDeltaCards, oldGroupDeltaSnap,
                   g1ScannedCYoung>>

FinishGroup0STW ==
    /\ phase = "G0_ACTIVE"
    /\ ~ygcActive
    /\ g0Scanned
    /\ phase' = "G0_MERGE"
    /\ cardTable' = oldGroupDrainCards
    /\ oldGroupDrainCards' = cardTable
    /\ g0Exists' = g0Pinned
    /\ oldDeltaCards' = IF g0Pinned THEN [oldDeltaCards EXCEPT ![C_G0] = TRUE] ELSE oldDeltaCards
    /\ UNCHANGED <<ygcActive, g0Pinned, g0ToCreated, g0ToYCreated, g0LateYCreated,
                   g1Reclaimed, g0Scanned, g1Scanned, snapYoungConsumed,
                   snapYoungScansInGroup, slotRef, cardSnapshot,
                   oldGroupCardSnapshot, oldGroupDeltaSnap, groupRSet1,
                   g1ScannedCYoung>>

MergeCardsAfterG0 ==
    /\ phase = "G0_MERGE"
    /\ ~ygcActive
    /\ phase' = "BETWEEN"
    /\ snapYoungConsumed' = FALSE
    /\ cardTable' = [c \in Cards |->
        IF IsNonZero(oldGroupDrainCards[c]) \/
           (~snapYoungConsumed /\ IsNonZero(oldGroupCardSnapshot[c]))
        THEN CasDemoteYoungOnly(cardTable[c])
        ELSE cardTable[c]]
    /\ oldDeltaCards' = [c \in Cards |->
        oldDeltaCards[c] \/ (oldGroupDrainCards[c] = "DIRTY")]
    /\ oldGroupDrainCards' = [c \in Cards |-> "CLEAN"]
    /\ oldGroupCardSnapshot' = [c \in Cards |-> "CLEAN"]
    /\ oldGroupDeltaSnap' = [c \in Cards |-> FALSE]
    /\ UNCHANGED <<ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, g1Scanned,
                   snapYoungScansInGroup, slotRef, cardSnapshot, groupRSet1,
                   g1ScannedCYoung>>

\* Preemptive / between-group Young GC can run during PRE_G0, G0_ACTIVE,
\* BETWEEN, AND G1_ACTIVE!
YoungInitSTW ==
    /\ phase \in {"PRE_G0", "G0_ACTIVE", "BETWEEN", "G1_ACTIVE"}
    /\ ~ygcActive
    /\ ygcActive' = TRUE
    /\ cardTable' = cardSnapshot
    /\ cardSnapshot' = cardTable
    /\ UNCHANGED <<phase, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, g1Scanned,
                   snapYoungConsumed, snapYoungScansInGroup, slotRef,
                   oldGroupCardSnapshot, oldGroupDrainCards, oldDeltaCards,
                   oldGroupDeltaSnap, groupRSet1, g1ScannedCYoung>>

\* Co-running Young GC in PRE_G0 (`workerYoungEvac` `youngVisitSlot` or mutator
\* LVB `helixLoadBarrierEvacSlow`) promotes a Young CSet target referenced by
\* `C_PROMO` into a fresh Old region later grouped into Group 1.
YoungPromoteToG1InPreG0 ==
    /\ phase = "PRE_G0"
    /\ ygcActive
    /\ slotRef[C_PROMO] = "NONE"
    /\ slotRef' = [slotRef EXCEPT ![C_PROMO] = "TO_G1_OLD"]
    /\ oldDeltaCards' = [oldDeltaCards EXCEPT ![C_PROMO] = TRUE]
    /\ UNCHANGED <<phase, ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, g1Scanned,
                   snapYoungConsumed, snapYoungScansInGroup, cardTable,
                   cardSnapshot, oldGroupCardSnapshot, oldGroupDrainCards,
                   oldGroupDeltaSnap, groupRSet1, g1ScannedCYoung>>

YoungEvacAndFinish ==
    /\ ygcActive
    /\ ygcActive' = FALSE
    /\ snapYoungConsumed' = IF phase \in {"G0_ACTIVE", "G1_ACTIVE"}
                            THEN TRUE ELSE snapYoungConsumed
    /\ snapYoungScansInGroup' = IF (phase \in {"G0_ACTIVE", "G1_ACTIVE"}) /\ ~snapYoungConsumed
                                THEN snapYoungScansInGroup + 1
                                ELSE snapYoungScansInGroup
    /\ oldDeltaCards' = [c \in Cards |->
        oldDeltaCards[c] \/ (cardSnapshot[c] = "DIRTY")]
    /\ cardTable' = [cardTable EXCEPT
        ![C_YOUNG]   = IF YoungScansCard(C_YOUNG)
                       THEN CasDemoteYoungOnly(cardTable[C_YOUNG])
                       ELSE cardTable[C_YOUNG],
        ![C_G0_TO_Y] = IF g0ToYCreated /\ YoungScansCard(C_G0_TO_Y)
                       THEN CasDemoteYoungOnly(cardTable[C_G0_TO_Y])
                       ELSE cardTable[C_G0_TO_Y],
        ![C_LATE_Y]  = IF g0LateYCreated /\ YoungScansCard(C_LATE_Y)
                       THEN CasDemoteYoungOnly(cardTable[C_LATE_Y])
                       ELSE cardTable[C_LATE_Y]]
    /\ cardSnapshot' = [c \in Cards |-> "CLEAN"]
    /\ UNCHANGED <<phase, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, g1Scanned, slotRef,
                   oldGroupCardSnapshot, oldGroupDrainCards, oldGroupDeltaSnap,
                   groupRSet1, g1ScannedCYoung>>

InitGroup1STW ==
    /\ phase = "BETWEEN"
    /\ ~ygcActive
    /\ phase' = "G1_ACTIVE"
    /\ g1Scanned' = FALSE
    /\ snapYoungConsumed' = FALSE
    /\ snapYoungScansInGroup' = 0
    /\ cardTable' = oldGroupCardSnapshot
    /\ oldGroupCardSnapshot' = cardTable
    /\ oldDeltaCards' = oldGroupDeltaSnap
    /\ oldGroupDeltaSnap' = oldDeltaCards
    /\ UNCHANGED <<ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, slotRef, cardSnapshot,
                   oldGroupDrainCards, groupRSet1, g1ScannedCYoung>>

Group1UpdateRefs ==
    /\ phase = "G1_ACTIVE"
    /\ ~ygcActive
    /\ ~g1Scanned
    /\ g1Scanned' = TRUE
    /\ g1ScannedCYoung' = (g1ScannedCYoung \/
        groupRSet1[C_YOUNG] \/ oldGroupCardSnapshot[C_YOUNG] = "DIRTY" \/
        oldGroupDeltaSnap[C_YOUNG])
    /\ slotRef' = [c \in Cards |->
        IF (groupRSet1[c] \/ oldGroupCardSnapshot[c] = "DIRTY" \/ oldGroupDeltaSnap[c]) /\
           slotRef[c] = "TO_G1_OLD"
        THEN "TO_G1_NEW"
        ELSE slotRef[c]]
    /\ oldGroupCardSnapshot' =
        IF ~snapYoungConsumed
        THEN [oldGroupCardSnapshot EXCEPT
            ![C_MUT]   = IF oldGroupCardSnapshot[C_MUT] = "DIRTY" \/ oldGroupDeltaSnap[C_MUT]
                         THEN "CLEAN" ELSE oldGroupCardSnapshot[C_MUT],
            ![C_G0_TO] = IF oldGroupCardSnapshot[C_G0_TO] = "DIRTY" \/ oldGroupDeltaSnap[C_G0_TO]
                         THEN "CLEAN" ELSE oldGroupCardSnapshot[C_G0_TO],
            ![C_PROMO] = IF oldGroupCardSnapshot[C_PROMO] = "DIRTY" \/ oldGroupDeltaSnap[C_PROMO]
                         THEN "CLEAN" ELSE oldGroupCardSnapshot[C_PROMO]]
        ELSE oldGroupCardSnapshot
    /\ UNCHANGED <<phase, ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, snapYoungConsumed,
                   snapYoungScansInGroup, cardTable, cardSnapshot,
                   oldGroupDrainCards, oldDeltaCards, oldGroupDeltaSnap,
                   groupRSet1>>

FinishGroup1STW ==
    /\ phase = "G1_ACTIVE"
    /\ ~ygcActive
    /\ g1Scanned
    /\ phase' = "G1_MERGE"
    /\ g1Reclaimed' = TRUE
    /\ cardTable' = oldGroupDrainCards
    /\ oldGroupDrainCards' = cardTable
    /\ UNCHANGED <<ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g0Scanned, g1Scanned, snapYoungConsumed,
                   snapYoungScansInGroup, slotRef, cardSnapshot,
                   oldGroupCardSnapshot, oldDeltaCards, oldGroupDeltaSnap,
                   groupRSet1, g1ScannedCYoung>>

MergeCardsAfterG1 ==
    /\ phase = "G1_MERGE"
    /\ ~ygcActive
    /\ phase' = "DONE"
    /\ snapYoungConsumed' = FALSE
    /\ cardTable' = [c \in Cards |->
        IF IsNonZero(oldGroupDrainCards[c]) \/
           (~snapYoungConsumed /\ IsNonZero(oldGroupCardSnapshot[c]))
        THEN CasDemoteYoungOnly(cardTable[c])
        ELSE cardTable[c]]
    /\ oldGroupDrainCards' = [c \in Cards |-> "CLEAN"]
    /\ oldGroupCardSnapshot' = [c \in Cards |-> "CLEAN"]
    /\ oldGroupDeltaSnap' = [c \in Cards |-> FALSE]
    /\ UNCHANGED <<ygcActive, g0Pinned, g0Exists, g0ToCreated, g0ToYCreated,
                   g0LateYCreated, g1Reclaimed, g0Scanned, g1Scanned,
                   snapYoungScansInGroup, slotRef, cardSnapshot, oldDeltaCards,
                   groupRSet1, g1ScannedCYoung>>

DoneStutter ==
    /\ phase = "DONE"
    /\ UNCHANGED vars

Next ==
    \/ MutatorWriteFutureG1
    \/ MutatorWriteG1NewDuringG1
    \/ InitGroup0STW
    \/ Group0EvacCopy
    \/ Group0EvacCopyWithYoung
    \/ Group0Phase43LateCopyWithYoung
    \/ PinGroup0MidEvac
    \/ Group0UpdateAndDemote
    \/ FinishGroup0STW
    \/ MergeCardsAfterG0
    \/ YoungInitSTW
    \/ YoungPromoteToG1InPreG0
    \/ YoungEvacAndFinish
    \/ InitGroup1STW
    \/ Group1UpdateRefs
    \/ FinishGroup1STW
    \/ MergeCardsAfterG1
    \/ DoneStutter

\* Exact 1-to-1 parity with Lean's Inv1_NoDanglingFutureGroup (post-reclaim
\* safety AND pre-reclaim coverage across C_MUT, C_G0, and C_G0_TO).
Inv1_NoDanglingFutureGroup ==
    /\ (g1Reclaimed =>
        /\ slotRef[C_MUT] /= "TO_G1_OLD"
        /\ slotRef[C_PROMO] /= "TO_G1_OLD"
        /\ (g0Exists => slotRef[C_G0] /= "TO_G1_OLD")
        /\ (g0ToCreated => slotRef[C_G0_TO] /= "TO_G1_OLD"))
    /\ (slotRef[C_MUT] = "TO_G1_OLD" =>
        /\ ~(phase = "G1_ACTIVE" /\ g1Scanned)
        /\ phase /= "G1_MERGE" /\ phase /= "DONE"
        /\ IsCoveredForG1(C_MUT))
    /\ (slotRef[C_PROMO] = "TO_G1_OLD" =>
        /\ ~(phase = "G1_ACTIVE" /\ g1Scanned)
        /\ phase /= "G1_MERGE" /\ phase /= "DONE"
        /\ IsCoveredForG1(C_PROMO))
    /\ ((g0Exists /\ slotRef[C_G0] = "TO_G1_OLD") =>
        /\ ~(phase = "G1_ACTIVE" /\ g1Scanned)
        /\ phase /= "G1_MERGE" /\ phase /= "DONE"
        /\ (phase = "G0_ACTIVE" \/ IsCoveredForG1(C_G0)))
    /\ ((g0ToCreated /\ slotRef[C_G0_TO] = "TO_G1_OLD") =>
        /\ ~(phase = "G1_ACTIVE" /\ g1Scanned)
        /\ phase /= "G1_MERGE" /\ phase /= "DONE"
        /\ IsCoveredForG1(C_G0_TO))

Inv2_CrossGenYoungPreserved ==
    /\ IsYoungCovered(C_YOUNG)
    /\ (g0ToYCreated => IsYoungCovered(C_G0_TO_Y))
    /\ (g0LateYCreated => IsYoungCovered(C_LATE_Y))

Inv3_IdleCardTablesZero ==
    /\ (~ygcActive => \A c \in Cards : cardSnapshot[c] = "CLEAN")
    /\ (phase \in {"PRE_G0", "BETWEEN", "DONE"} =>
        /\ \A c \in Cards : oldGroupCardSnapshot[c] = "CLEAN"
        /\ \A c \in Cards : oldGroupDrainCards[c] = "CLEAN"
        /\ \A c \in Cards : ~oldGroupDeltaSnap[c]
        /\ ~snapYoungConsumed)
    /\ (phase \in {"G0_ACTIVE", "G1_ACTIVE"} =>
        \A c \in Cards : oldGroupDrainCards[c] = "CLEAN")

Inv4_NoSpuriousG1YoungRescan ==
    ~g1ScannedCYoung

Inv5_AtMostOneSnapYoungScan ==
    snapYoungScansInGroup <= 1

Safety ==
    /\ Inv1_NoDanglingFutureGroup
    /\ Inv2_CrossGenYoungPreserved
    /\ Inv3_IdleCardTablesZero
    /\ Inv4_NoSpuriousG1YoungRescan
    /\ Inv5_AtMostOneSnapYoungScan

=============================================================================
