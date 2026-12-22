-------------------------- MODULE HelixPinRescue --------------------------
(*
 * Abstract TLA+ specification (Snowcat-typed for Apalache 0.63.0) of Helix GC's
 * Pin-Aware Full STW Partial Evacuation, In-Place Dead Sweep, and Immix-Style
 * Recycled Free-Gap Allocation (HelixRecycledGap).
 *
 * Abstraction scope (representative 3-region topology; multi-region MT & bitmap
 * mechanics are proven in HelixConcurrentGC.tla / HelixPinRescue.lean and tested
 * by helix_gc_test Test 41):
 *   - rPin    (1): Conservatively pinned sparse region (4-word layout:
 *                    word 0 = dead interior, word 1 = oUnpinned live,
 *                    word 2 = oPinned live, word 3 = dead tail)
 *   - rOld    (2): Surviving Old region holding strong refs to oPinned & oUnpinned
 *   - rTarget (3): Fresh compactPlab To-Space Old region (tams = 0 < top, allocate-black)
 *
 * Verified Safety Invariants:
 *   Inv_NoPinnedObjectMoved      - oPinned never moves and stays in active rPin.
 *   Inv_NoDanglingRef            - Scrubbing forwarded shell never leaves dangling ref.
 *   Inv_GapDisjointAndZeroed     - Active recycled gaps are zeroed, in YOUNG rPin, never touch oPinned.
 *   Inv_GapLifecycleCSetSafe     - Zero active gaps outside sweptWithGaps or in any CSet/inactive region.
 *   Inv_CompactTargetNeverSwept  - tams == top guard never sweeps allocate-black rTarget copies.
 *   Inv_CrossGenCardsPreserved   - Converting rPin OLD -> YOUNG dirties rOld card before mutator resume.
 *   Inv_TopCoversAllocated       - rPin top always covers oPinned (>=3) and claimed tail (4).
 *   Inv_NoProactiveGapThrashing  - Stale bg requests are cleared at Full STW release and proactive GC
 *                                  triggers never fire or wipe recycledGaps while gaps remain available.
 *)
EXTENDS Integers, FiniteSets

R_PIN    == 1
R_OLD    == 2
R_TARGET == 3
Regions  == {1, 2, 3}

O_PINNED    == 1
O_UNPINNED  == 2
O_EVAC_COPY == 3
O_HOLDER    == 4

VARIABLES
    \* @type: Str;
    phase,
    \* @type: Int -> Str;
    rState,
    \* @type: Int -> Str;
    cset,
    \* @type: Int -> Bool;
    tamsEqTop,
    \* @type: Int -> Int;
    topWord,
    \* @type: Int -> Bool;
    cardDirty,
    \* @type: Bool;
    pinnedMoved,
    \* @type: Bool;
    unpinnedForwarded,
    \* @type: Bool;
    shellScrubbed,
    \* @type: Bool;
    evacCopyLive,
    \* @type: Bool;
    evacCopySwept,
    \* @type: Int;
    holderRefToPin,
    \* @type: Int;
    holderRefToMov,
    \* @type: Bool;
    gapInteriorAvail,
    \* @type: Bool;
    gapTailAvail,
    \* @type: Bool;
    gapInteriorZeroed,
    \* @type: Bool;
    gapTailZeroed,
    \* @type: Bool;
    mutatorClaimedInt,
    \* @type: Bool;
    mutatorClaimedTail,
    \* @type: Bool;
    mutatorOverlappedPin,
    \* @type: Bool;
    mutatorGapInCSet,
    \* @type: Bool;
    bgRequestPending,
    \* @type: Bool;
    staleMutatorGcWaiting,
    \* @type: Int;
    unfitMisses,
    \* @type: Bool;
    proactiveWastedGaps,
    \* @type: Bool;
    holderMovedInCompact,
    \* @type: Bool;
    consPinDiscovered

vars == <<
    phase, rState, cset, tamsEqTop, topWord, cardDirty,
    pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
    holderRefToPin, holderRefToMov,
    gapInteriorAvail, gapTailAvail, gapInteriorZeroed, gapTailZeroed,
    mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
    bgRequestPending, staleMutatorGcWaiting, unfitMisses, proactiveWastedGaps,
    holderMovedInCompact, consPinDiscovered
>>

Init ==
    /\ phase = "PRE_FULL"
    /\ rState = [r \in Regions |-> IF r = R_TARGET THEN "FREE" ELSE "OLD"]
    /\ cset = [r \in Regions |-> "NONE"]
    /\ tamsEqTop = [r \in Regions |-> FALSE]
    /\ topWord = [r \in Regions |-> IF r = R_PIN THEN 4 ELSE IF r = R_OLD THEN 1 ELSE 0]
    /\ cardDirty = [r \in Regions |-> FALSE]
    /\ pinnedMoved = FALSE
    /\ unpinnedForwarded = FALSE
    /\ shellScrubbed = FALSE
    /\ evacCopyLive = FALSE
    /\ evacCopySwept = FALSE
    /\ holderRefToPin = O_PINNED
    /\ holderRefToMov = O_UNPINNED
    /\ gapInteriorAvail = FALSE
    /\ gapTailAvail = FALSE
    /\ gapInteriorZeroed = FALSE
    /\ gapTailZeroed = FALSE
    /\ mutatorClaimedInt = FALSE
    /\ mutatorClaimedTail = FALSE
    /\ mutatorOverlappedPin = FALSE
    /\ mutatorGapInCSet = FALSE
    /\ bgRequestPending = TRUE
    /\ staleMutatorGcWaiting = TRUE
    /\ unfitMisses = 0
    /\ proactiveWastedGaps = FALSE
    /\ holderMovedInCompact = FALSE
    /\ consPinDiscovered = FALSE

FullMark ==
    /\ phase = "PRE_FULL"
    /\ phase' = "MARKED"
    /\ tamsEqTop' = [r \in Regions |-> r = R_PIN \/ r = R_OLD]
    /\ gapInteriorAvail' = FALSE
    /\ gapTailAvail' = FALSE
    /\ holderMovedInCompact' = TRUE
    /\ consPinDiscovered' = FALSE
    /\ UNCHANGED <<rState, cset, topWord, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   bgRequestPending, staleMutatorGcWaiting, unfitMisses, proactiveWastedGaps>>

MarkExactPins ==
    /\ phase = "MARKED"
    /\ phase' = "EXACT_PINNED"
    /\ consPinDiscovered' = TRUE
    /\ UNCHANGED <<rState, cset, tamsEqTop, topWord, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorAvail, gapTailAvail, gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   bgRequestPending, staleMutatorGcWaiting, unfitMisses, proactiveWastedGaps,
                   holderMovedInCompact>>

PartialEvacUnpinned ==
    /\ phase = "EXACT_PINNED"
    /\ ~unpinnedForwarded
    /\ phase' = "PARTIAL_EVAC"
    /\ rState' = [rState EXCEPT ![R_TARGET] = "OLD"]
    /\ cset' = [cset EXCEPT ![R_PIN] = "OLD"]
    /\ tamsEqTop' = [tamsEqTop EXCEPT ![R_TARGET] = FALSE]
    /\ topWord' = [topWord EXCEPT ![R_TARGET] = 1]
    /\ unpinnedForwarded' = TRUE
    /\ evacCopyLive' = TRUE
    /\ pinnedMoved' = IF consPinDiscovered THEN pinnedMoved ELSE TRUE
    /\ UNCHANGED <<cardDirty, shellScrubbed, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorAvail, gapTailAvail, gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   bgRequestPending, staleMutatorGcWaiting, unfitMisses, proactiveWastedGaps,
                   holderMovedInCompact, consPinDiscovered>>

SkipEvacZeroFree ==
    /\ phase = "EXACT_PINNED"
    /\ phase' = "PARTIAL_EVAC"
    /\ UNCHANGED <<rState, cset, tamsEqTop, topWord, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorAvail, gapTailAvail, gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   bgRequestPending, staleMutatorGcWaiting, unfitMisses, proactiveWastedGaps,
                   holderMovedInCompact, consPinDiscovered>>

UpdateRefs ==
    /\ phase = "PARTIAL_EVAC"
    /\ phase' = "REFS_UPDATED"
    /\ holderRefToMov' = IF unpinnedForwarded THEN O_EVAC_COPY ELSE holderRefToMov
    /\ UNCHANGED <<rState, cset, tamsEqTop, topWord, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin,
                   gapInteriorAvail, gapTailAvail, gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   bgRequestPending, staleMutatorGcWaiting, unfitMisses, proactiveWastedGaps,
                   holderMovedInCompact, consPinDiscovered>>

ScrubShells ==
    /\ phase = "REFS_UPDATED"
    /\ phase' = "SHELLS_SCRUBBED"
    /\ cset' = [r \in Regions |-> "NONE"]
    /\ shellScrubbed' = unpinnedForwarded
    /\ UNCHANGED <<rState, tamsEqTop, topWord, cardDirty,
                   pinnedMoved, unpinnedForwarded, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorAvail, gapTailAvail, gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   bgRequestPending, staleMutatorGcWaiting, unfitMisses, proactiveWastedGaps,
                   holderMovedInCompact, consPinDiscovered>>

SweepAndPublishGaps ==
    /\ phase = "SHELLS_SCRUBBED"
    /\ phase' = "SWEPT_WITH_GAPS"
    /\ rState' = [rState EXCEPT ![R_PIN] = "YOUNG"]
    /\ tamsEqTop' = [tamsEqTop EXCEPT ![R_PIN] = FALSE]
    /\ topWord' = [topWord EXCEPT ![R_PIN] = 3]
    /\ cardDirty' = [cardDirty EXCEPT ![R_OLD] = TRUE]
    /\ gapInteriorAvail' = TRUE
    /\ gapTailAvail' = TRUE
    /\ gapInteriorZeroed' = TRUE
    /\ gapTailZeroed' = TRUE
    /\ evacCopySwept' = IF tamsEqTop[R_TARGET] THEN TRUE ELSE evacCopySwept
    /\ bgRequestPending' = FALSE
    /\ unfitMisses' = 0
    /\ UNCHANGED <<cset, pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive,
                   holderRefToPin, holderRefToMov,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   staleMutatorGcWaiting, proactiveWastedGaps, holderMovedInCompact, consPinDiscovered>>

MutatorClaimInteriorGap ==
    /\ phase = "SWEPT_WITH_GAPS"
    /\ gapInteriorAvail
    /\ gapInteriorAvail' = FALSE
    /\ mutatorClaimedInt' = TRUE
    /\ unfitMisses' = 0
    /\ bgRequestPending' = FALSE
    /\ mutatorGapInCSet' = IF cset[R_PIN] /= "NONE" \/ rState[R_PIN] /= "YOUNG" THEN TRUE ELSE mutatorGapInCSet
    /\ UNCHANGED <<phase, rState, cset, tamsEqTop, topWord, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapTailAvail, gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedTail, mutatorOverlappedPin,
                   staleMutatorGcWaiting, proactiveWastedGaps, holderMovedInCompact, consPinDiscovered>>

MutatorClaimTailGap ==
    /\ phase = "SWEPT_WITH_GAPS"
    /\ gapTailAvail
    /\ gapTailAvail' = FALSE
    /\ mutatorClaimedTail' = TRUE
    /\ unfitMisses' = 0
    /\ bgRequestPending' = FALSE
    /\ topWord' = [topWord EXCEPT ![R_PIN] = 4]
    /\ mutatorGapInCSet' = IF cset[R_PIN] /= "NONE" \/ rState[R_PIN] /= "YOUNG" THEN TRUE ELSE mutatorGapInCSet
    /\ UNCHANGED <<phase, rState, cset, tamsEqTop, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorAvail, gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorOverlappedPin,
                   staleMutatorGcWaiting, proactiveWastedGaps, holderMovedInCompact, consPinDiscovered>>

MutatorUnfitMiss ==
    /\ phase = "SWEPT_WITH_GAPS"
    /\ (gapInteriorAvail \/ gapTailAvail)
    /\ unfitMisses < 4
    /\ unfitMisses' = unfitMisses + 1
    /\ UNCHANGED <<phase, rState, cset, tamsEqTop, topWord, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorAvail, gapTailAvail, gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   bgRequestPending, staleMutatorGcWaiting, proactiveWastedGaps,
                   holderMovedInCompact, consPinDiscovered>>

StaleMutatorGcWakeup ==
    /\ phase = "SWEPT_WITH_GAPS"
    /\ staleMutatorGcWaiting
    /\ staleMutatorGcWaiting' = FALSE
    /\ UNCHANGED <<phase, rState, cset, tamsEqTop, topWord, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorAvail, gapTailAvail, gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   bgRequestPending, unfitMisses, proactiveWastedGaps,
                   holderMovedInCompact, consPinDiscovered>>

ProactiveCheckTriggers ==
    /\ phase = "SWEPT_WITH_GAPS"
    /\ ((~gapInteriorAvail /\ ~gapTailAvail) \/ unfitMisses >= 4)
    /\ bgRequestPending' = TRUE
    /\ UNCHANGED <<phase, rState, cset, tamsEqTop, topWord, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorAvail, gapTailAvail, gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   staleMutatorGcWaiting, unfitMisses, proactiveWastedGaps,
                   holderMovedInCompact, consPinDiscovered>>

BgCoordinatorInitGc ==
    /\ phase = "SWEPT_WITH_GAPS"
    /\ bgRequestPending
    /\ phase' = "NEXT_GC_ACTIVE"
    /\ bgRequestPending' = FALSE
    /\ staleMutatorGcWaiting' = FALSE
    /\ proactiveWastedGaps' = IF (gapInteriorAvail \/ gapTailAvail) /\ unfitMisses < 4 THEN TRUE ELSE proactiveWastedGaps
    /\ gapInteriorAvail' = FALSE
    /\ gapTailAvail' = FALSE
    /\ unfitMisses' = 0
    /\ cset' = [cset EXCEPT ![R_PIN] = "YOUNG"]
    /\ UNCHANGED <<rState, tamsEqTop, topWord, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   holderMovedInCompact, consPinDiscovered>>

ExplicitOrOomGcInit ==
    /\ phase = "SWEPT_WITH_GAPS"
    /\ phase' = "NEXT_GC_ACTIVE"
    /\ bgRequestPending' = FALSE
    /\ staleMutatorGcWaiting' = FALSE
    /\ gapInteriorAvail' = FALSE
    /\ gapTailAvail' = FALSE
    /\ unfitMisses' = 0
    /\ cset' = [cset EXCEPT ![R_PIN] = "YOUNG"]
    /\ UNCHANGED <<rState, tamsEqTop, topWord, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorZeroed, gapTailZeroed,
                   mutatorClaimedInt, mutatorClaimedTail, mutatorOverlappedPin, mutatorGapInCSet,
                   proactiveWastedGaps, holderMovedInCompact, consPinDiscovered>>

NextGcFinishRestart ==
    /\ phase = "NEXT_GC_ACTIVE"
    /\ phase' = "PRE_FULL"
    /\ cset' = [r \in Regions |-> "NONE"]
    /\ rState' = [rState EXCEPT ![R_PIN] = "OLD"]
    /\ topWord' = [topWord EXCEPT ![R_PIN] = 4]
    /\ mutatorClaimedInt' = FALSE
    /\ mutatorClaimedTail' = FALSE
    /\ gapInteriorZeroed' = FALSE
    /\ gapTailZeroed' = FALSE
    /\ bgRequestPending' = TRUE
    /\ staleMutatorGcWaiting' = TRUE
    /\ unfitMisses' = 0
    /\ holderMovedInCompact' = FALSE
    /\ consPinDiscovered' = FALSE
    /\ UNCHANGED <<tamsEqTop, cardDirty,
                   pinnedMoved, unpinnedForwarded, shellScrubbed, evacCopyLive, evacCopySwept,
                   holderRefToPin, holderRefToMov,
                   gapInteriorAvail, gapTailAvail, mutatorOverlappedPin, mutatorGapInCSet,
                   proactiveWastedGaps>>

Next ==
    \/ FullMark
    \/ MarkExactPins
    \/ PartialEvacUnpinned
    \/ SkipEvacZeroFree
    \/ UpdateRefs
    \/ ScrubShells
    \/ SweepAndPublishGaps
    \/ MutatorClaimInteriorGap
    \/ MutatorClaimTailGap
    \/ MutatorUnfitMiss
    \/ StaleMutatorGcWakeup
    \/ ProactiveCheckTriggers
    \/ BgCoordinatorInitGc
    \/ ExplicitOrOomGcInit
    \/ NextGcFinishRestart

Inv_NoPinnedObjectMoved ==
    /\ ~pinnedMoved
    /\ holderRefToPin = O_PINNED
    /\ rState[R_PIN] /= "FREE"
    /\ rState[R_PIN] /= "RECLAIMING"

Inv_NoDanglingRef ==
    /\ ((shellScrubbed /\ unpinnedForwarded) => holderRefToMov = O_EVAC_COPY)
    /\ (holderRefToMov = O_EVAC_COPY => (evacCopyLive /\ rState[R_TARGET] = "OLD"))

Inv_GapDisjointAndZeroed ==
    /\ ~mutatorOverlappedPin
    /\ (gapInteriorAvail => (gapInteriorZeroed /\ rState[R_PIN] = "YOUNG"))
    /\ (gapTailAvail => (gapTailZeroed /\ rState[R_PIN] = "YOUNG"))

Inv_GapLifecycleCSetSafe ==
    /\ ~mutatorGapInCSet
    /\ ((gapInteriorAvail \/ gapTailAvail) =>
        (phase = "SWEPT_WITH_GAPS" /\ cset[R_PIN] = "NONE" /\ rState[R_PIN] = "YOUNG"))

Inv_CompactTargetNeverSwept ==
    /\ ~evacCopySwept
    /\ (evacCopyLive => ~tamsEqTop[R_TARGET])

Inv_CrossGenCardsPreserved ==
    ((phase = "SWEPT_WITH_GAPS" /\ rState[R_PIN] = "YOUNG" /\ rState[R_OLD] = "OLD") => cardDirty[R_OLD])

Inv_TopCoversAllocated ==
    /\ topWord[R_PIN] >= 3
    /\ (mutatorClaimedTail => topWord[R_PIN] = 4)

Inv_NoProactiveGapThrashing ==
    /\ ~proactiveWastedGaps
    /\ ((phase = "SWEPT_WITH_GAPS" /\ (gapInteriorAvail \/ gapTailAvail) /\ unfitMisses < 4) => ~bgRequestPending)

Safety ==
    /\ Inv_NoPinnedObjectMoved
    /\ Inv_NoDanglingRef
    /\ Inv_GapDisjointAndZeroed
    /\ Inv_GapLifecycleCSetSafe
    /\ Inv_CompactTargetNeverSwept
    /\ Inv_CrossGenCardsPreserved
    /\ Inv_TopCoversAllocated
    /\ Inv_NoProactiveGapThrashing

=============================================================================
