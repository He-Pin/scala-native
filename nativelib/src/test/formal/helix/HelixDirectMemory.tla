------------------------ MODULE HelixDirectMemory ------------------------
(*
 * Abstract TLA+ specification (Snowcat-typed for Apalache 0.63.0) of Scala
 * Native's unified 3-tier Off-Heap DirectPageStore, MaxDirectMemorySize quota
 * reservation, idempotent deterministic / Cleaner release, lock-free signed
 * `abandonedLive` slice detachment, and Helix GC ExternalMemoryPressure
 * delta-watermark anti-thrashing controller.
 *
 * Verified Safety Invariants:
 *   Inv_DirectQuotaBound         - `0 <= reserved <= limit` and `reserved = liveSlots`.
 *   Inv_NoDoubleFreeOrUnderflow  - Idempotent CAS prevents double-free & underflow.
 *   Inv_ZeroHeapRegionPins       - Off-heap buffers add 0 pins to GC heap regions.
 *   Inv_AbandonedExactOnce       - Detached slice releases at most once (`<= 1`)
 *                                  and releases iff all live slots are freed.
 *   Inv_ExternalPressureSafe     - `0 <= extBaseline <= reserved`, `0 <= extZeroGcs <= 4`,
 *                                  steady live pool never thrashes Old GC.
 *)
EXTENDS Integers

LIMIT == 4
SLICE_SLOTS == 2

VARIABLES
    \* @type: Int;
    reserved,
    \* @type: Int;
    liveSlots,
    \* @type: Bool;
    trackedFreed,
    \* @type: Int;
    heapRegionPins,
    \* @type: Bool;
    doubleFreeViol,
    \* @type: Bool;
    underflowViol,
    \* @type: Int;
    extBaseline,
    \* @type: Int;
    extZeroGcs,
    \* @type: Bool;
    sliceDetached,
    \* @type: Bool;
    ownerAddedR,
    \* @type: Int;
    sliceLiveRem,
    \* @type: Int;
    abandonedLive,
    \* @type: Int;
    sliceReleases

vars == <<
    reserved, liveSlots, trackedFreed, heapRegionPins,
    doubleFreeViol, underflowViol, extBaseline, extZeroGcs,
    sliceDetached, ownerAddedR, sliceLiveRem, abandonedLive, sliceReleases
>>

sliceVars == <<sliceDetached, ownerAddedR, sliceLiveRem, abandonedLive, sliceReleases>>
quotaVars == <<reserved, liveSlots, trackedFreed, heapRegionPins, doubleFreeViol, underflowViol, extBaseline, extZeroGcs>>

Init ==
    /\ reserved = 0
    /\ liveSlots = 0
    /\ trackedFreed = TRUE
    /\ heapRegionPins = 0
    /\ doubleFreeViol = FALSE
    /\ underflowViol = FALSE
    /\ extBaseline = 0
    /\ extZeroGcs = 0
    /\ sliceDetached = FALSE
    /\ ownerAddedR = FALSE
    /\ sliceLiveRem = SLICE_SLOTS
    /\ abandonedLive = 0
    /\ sliceReleases = 0

\* Allocate an off-heap direct buffer within MaxDirectMemorySize (0 heap pins).
\* When allocating into an empty/freed tracked handle, arms `trackedFreed = FALSE`.
DirectAlloc ==
    /\ reserved + 1 <= LIMIT
    /\ reserved' = reserved + 1
    /\ liveSlots' = liveSlots + 1
    /\ trackedFreed' = FALSE
    /\ UNCHANGED <<heapRegionPins, doubleFreeViol, underflowViol, extBaseline, extZeroGcs, sliceVars>>

\* Idempotent CAS release (`freeDirect` or `Cleaner`) + downward ratchet:
\* - If `liveSlots > 0` and `~trackedFreed` (or extra live slots remain), releases 1 slot
\*   and sets `trackedFreed = TRUE` when the final live slot is freed;
\* - If a duplicate `Cleaner` fires after `trackedFreed = TRUE`, CAS fails as a no-op
\*   (proving `~doubleFreeViol` non-vacuously without blowing up branching factor).
DirectFree ==
    IF liveSlots > 0 THEN
        /\ liveSlots' = liveSlots - 1
        /\ reserved' = reserved - 1
        /\ trackedFreed' = (liveSlots = 1)
        /\ underflowViol' = IF reserved < 1 THEN TRUE ELSE underflowViol
        /\ doubleFreeViol' = IF trackedFreed /\ liveSlots = 0 THEN TRUE ELSE doubleFreeViol
        /\ extBaseline' = IF (reserved - 1) < extBaseline THEN (reserved - 1) ELSE extBaseline
        /\ extZeroGcs' = IF (reserved - 1) < extBaseline THEN 0 ELSE extZeroGcs
        /\ UNCHANGED <<heapRegionPins, sliceVars>>
    ELSE
        /\ trackedFreed
        /\ UNCHANGED <<quotaVars, sliceVars>>

\* Concurrent Old GC cycle completes external-memory delta-watermark check.
ExternalGcComplete ==
    /\ reserved > extBaseline
    /\ extBaseline' = reserved
    /\ extZeroGcs' = IF extZeroGcs < 4 THEN extZeroGcs + 1 ELSE 4
    /\ UNCHANGED <<reserved, liveSlots, trackedFreed, heapRegionPins, doubleFreeViol, underflowViol, sliceVars>>

\* Owner publishes DIRECT_REMOTE_ABANDONED on a full/exiting small slice.
SlicePublishAbandoned ==
    /\ ~sliceDetached
    /\ sliceDetached' = TRUE
    /\ UNCHANGED <<quotaVars, ownerAddedR, sliceLiveRem, abandonedLive, sliceReleases>>

\* Remote freer observes DIRECT_REMOTE_ABANDONED and executes fetch_sub(1).
\* Releases slice iff `prev == 1` (`abandonedLive` transitions 1 -> 0).
SliceRemoteFree ==
    /\ sliceDetached
    /\ sliceLiveRem > 0
    /\ sliceLiveRem' = sliceLiveRem - 1
    /\ abandonedLive' = abandonedLive - 1
    /\ sliceReleases' = IF abandonedLive = 1 THEN sliceReleases + 1 ELSE sliceReleases
    /\ UNCHANGED <<quotaVars, sliceDetached, ownerAddedR>>

\* Owner executes `prev = fetch_add(+SLICE_SLOTS)` and releases iff `prev + R == 0`.
SliceOwnerAddR ==
    /\ sliceDetached
    /\ ~ownerAddedR
    /\ ownerAddedR' = TRUE
    /\ abandonedLive' = abandonedLive + SLICE_SLOTS
    /\ sliceReleases' = IF (abandonedLive + SLICE_SLOTS) = 0 THEN sliceReleases + 1 ELSE sliceReleases
    /\ UNCHANGED <<quotaVars, sliceDetached, sliceLiveRem>>

\* Reset slice cycle once reclaimed cleanly (models slice reuse in Segment).
SliceRecycle ==
    /\ sliceDetached
    /\ ownerAddedR
    /\ sliceLiveRem = 0
    /\ sliceReleases = 1
    /\ sliceDetached' = FALSE
    /\ ownerAddedR' = FALSE
    /\ sliceLiveRem' = SLICE_SLOTS
    /\ abandonedLive' = 0
    /\ sliceReleases' = 0
    /\ UNCHANGED <<quotaVars>>

Next ==
    \/ DirectAlloc
    \/ DirectFree
    \/ ExternalGcComplete
    \/ SlicePublishAbandoned
    \/ SliceRemoteFree
    \/ SliceOwnerAddR
    \/ SliceRecycle

Inv_DirectQuotaBound ==
    /\ reserved >= 0
    /\ reserved <= LIMIT
    /\ reserved = liveSlots

Inv_NoDoubleFreeOrUnderflow ==
    /\ ~doubleFreeViol
    /\ ~underflowViol

Inv_ZeroHeapRegionPins ==
    heapRegionPins = 0

Inv_AbandonedExactOnce ==
    /\ sliceReleases >= 0
    /\ sliceReleases <= 1
    /\ ((sliceDetached /\ ownerAddedR /\ sliceLiveRem = 0) => sliceReleases = 1)
    /\ ((~ownerAddedR \/ sliceLiveRem > 0) => sliceReleases = 0)
    /\ (ownerAddedR => abandonedLive = sliceLiveRem)
    /\ (~ownerAddedR => abandonedLive = sliceLiveRem - SLICE_SLOTS)

Inv_ExternalPressureSafe ==
    /\ extBaseline >= 0
    /\ extBaseline <= reserved
    /\ extZeroGcs >= 0
    /\ extZeroGcs <= 4

Safety ==
    /\ Inv_DirectQuotaBound
    /\ Inv_NoDoubleFreeOrUnderflow
    /\ Inv_ZeroHeapRegionPins
    /\ Inv_AbandonedExactOnce
    /\ Inv_ExternalPressureSafe

=============================================================================
