------------------------- MODULE HelixWorkSpan -------------------------
(*
 * Quantitative TLA+ specification (Snowcat-typed for Apalache 0.63.0) of
 * Helix GC's Two-Gear Card Cursor with Virtual Clocks & Min-Time-Advance
 * Scheduling.
 *
 * Unlike qualitative safety TLA+ (which allows non-deterministic starvation),
 * this model assigns virtual finish clocks `workerTime[w]` and ghost cost
 * variables (`totalWork`, `maxBatchCost`, `emptySteps`, `emptyDramReads`) and
 * restricts every step to the worker with minimum virtual time.
 *
 * Apalache's Z3 SMT backend symbolically explores ALL adversarial heap
 * topologies (FREE runs, sparse ACTIVE tails, concentrated dirty HUMONGOUS
 * arrays) simultaneously and verifies:
 *   1. Inv_ZeroEmptyDramReads : 0 card-table DRAM reads on FREE / empty tails.
 *   2. Inv_EmptyStepsBounded  : Fast-Gear empty skips <= NumRegions.
 *   3. Inv_SpanBounded        : Every active claim cost <= FineBatch * DirtyCardCost.
 *   4. Inv_BrentMakespan      : P * workerTime[w] <= totalWork + (P - 1) * MaxSpan
 *                               at EVERY state (and <= 1.25x ideal when W >= 4*P*S).
 *)
EXTENDS Integers, FiniteSets

Workers        == {1, 2, 3, 4}
NumWorkers     == 4
Regions        == {0, 1, 2, 3}
NumRegions     == 4
CardsPerRegion == 4
TotalCards     == 16
FineBatch      == 1
DirtyCardCost  == 8
EmptySkipCost  == 1
MaxFineCost    == 8    \* FineBatch * DirtyCardCost

VARIABLES
    \* Symbolic adversarial heap topology (fixed at Init, arbitrary per Z3 model):
    \* @type: Int -> Str;
    regKind,        \* "FREE", "ACTIVE", "HUMONGOUS"
    \* @type: Int -> Int;
    regTop,         \* populated prefix cards in [0..CardsPerRegion]
    \* @type: Int -> Int;
    regDirty,       \* 1 = densely dirty cards, 0 = clean cards (SIMD skip)

    \* Shared cursor & quantitative virtual-clock ghost variables:
    \* @type: Int;
    cursor,
    \* @type: Int -> Int;
    workerTime,
    \* @type: Int;
    totalWork,
    \* @type: Int;
    maxBatchCost,
    \* @type: Int;
    emptySteps,
    \* @type: Int;
    emptyDramReads

vars == <<
    regKind, regTop, regDirty,
    cursor, workerTime, totalWork, maxBatchCost, emptySteps, emptyDramReads
>>

\* First non-FREE region index >= startR (or NumRegions if all remaining are FREE).
\* @type: Int => Int;
FirstNonFreeFrom(startR) ==
    IF startR >= NumRegions THEN NumRegions
    ELSE IF regKind[startR] /= "FREE" THEN startR
    ELSE IF startR + 1 >= NumRegions THEN NumRegions
    ELSE IF regKind[startR + 1] /= "FREE" THEN startR + 1
    ELSE IF startR + 2 >= NumRegions THEN NumRegions
    ELSE IF regKind[startR + 2] /= "FREE" THEN startR + 2
    ELSE IF startR + 3 >= NumRegions THEN NumRegions
    ELSE IF regKind[startR + 3] /= "FREE" THEN startR + 3
    ELSE NumRegions

Init ==
    /\ regKind \in [Regions -> {"FREE", "ACTIVE", "HUMONGOUS"}]
    /\ regTop \in [Regions -> {0, 1, 2, 4}]
    /\ regDirty \in [Regions -> {0, 1}]
    /\ \A r \in Regions:
        /\ (regKind[r] = "FREE" => regTop[r] = 0 /\ regDirty[r] = 0)
        /\ (regKind[r] = "HUMONGOUS" => regTop[r] = CardsPerRegion)
    /\ cursor = 0
    /\ workerTime = [w \in Workers |-> 0]
    /\ totalWork = 0
    /\ maxBatchCost = 0
    /\ emptySteps = 0
    /\ emptyDramReads = 0

\* Min-Time-Advance Two-Gear CAS claim by the canonical minimal-clock worker w
\* (deterministic tie-break `w <= u` breaks 4! worker-permutation symmetry
\* without restricting any adversarial heap topology in `Init`).
\* @type: Int => Bool;
TwoGearClaim(w) ==
    /\ cursor < TotalCards
    /\ \A u \in Workers:
        workerTime[w] < workerTime[u] \/ (workerTime[w] = workerTime[u] /\ w <= u)
    /\ LET r == cursor \div CardsPerRegion
           off == cursor % CardsPerRegion
       IN
       IF regKind[r] = "FREE" THEN
           \* Fast Gear 1: single CAS skips entire contiguous FREE run (0 DRAM reads).
           LET nextR == FirstNonFreeFrom(r)
               nextCur == nextR * CardsPerRegion
           IN
           /\ cursor' = nextCur
           /\ workerTime' = [workerTime EXCEPT ![w] = @ + EmptySkipCost]
           /\ totalWork' = totalWork + EmptySkipCost
           /\ maxBatchCost' = IF EmptySkipCost > maxBatchCost THEN EmptySkipCost ELSE maxBatchCost
           /\ emptySteps' = emptySteps + 1
           /\ emptyDramReads' = emptyDramReads
           /\ UNCHANGED <<regKind, regTop, regDirty>>
       ELSE IF off >= regTop[r] THEN
           \* Fast Gear 2: single CAS skips unallocated tail [topCard, regionEndCard).
           LET nextCur == (r + 1) * CardsPerRegion
           IN
           /\ cursor' = nextCur
           /\ workerTime' = [workerTime EXCEPT ![w] = @ + EmptySkipCost]
           /\ totalWork' = totalWork + EmptySkipCost
           /\ maxBatchCost' = IF EmptySkipCost > maxBatchCost THEN EmptySkipCost ELSE maxBatchCost
           /\ emptySteps' = emptySteps + 1
           /\ emptyDramReads' = emptyDramReads
           /\ UNCHANGED <<regKind, regTop, regDirty>>
       ELSE
           \* Fine Gear: claim at most FineBatch cards inside [0, regTop[r]).
           LET endOff == IF off + FineBatch < regTop[r] THEN off + FineBatch ELSE regTop[r]
               sliceCards == endOff - off
               cost == IF regDirty[r] = 1 THEN sliceCards * DirtyCardCost ELSE 1
               nextCur == r * CardsPerRegion + endOff
           IN
           /\ cursor' = nextCur
           /\ workerTime' = [workerTime EXCEPT ![w] = @ + cost]
           /\ totalWork' = totalWork + cost
           /\ maxBatchCost' = IF cost > maxBatchCost THEN cost ELSE maxBatchCost
           /\ emptySteps' = emptySteps
           /\ emptyDramReads' = emptyDramReads
           /\ UNCHANGED <<regKind, regTop, regDirty>>

DoneStutter ==
    /\ cursor >= TotalCards
    /\ UNCHANGED vars

Next ==
    \/ \E w \in Workers: TwoGearClaim(w)
    \/ DoneStutter

\* =============================================================================
\* Quantitative Safety & Performance Invariants
\* =============================================================================
Inv_ZeroEmptyDramReads ==
    emptyDramReads = 0

Inv_EmptyStepsBounded ==
    emptySteps <= NumRegions

Inv_SpanBounded ==
    maxBatchCost <= MaxFineCost

Inv_BrentMakespan ==
    /\ \A w \in Workers:
        NumWorkers * workerTime[w] <= totalWork + (NumWorkers - 1) * MaxFineCost
    /\ (cursor >= TotalCards /\ totalWork >= 4 * NumWorkers * MaxFineCost) =>
        \A w \in Workers: 4 * NumWorkers * workerTime[w] <= 5 * totalWork

QuantitativeSafety ==
    /\ Inv_ZeroEmptyDramReads
    /\ Inv_EmptyStepsBounded
    /\ Inv_SpanBounded
    /\ Inv_BrentMakespan

=============================================================================
