----------------------- MODULE HelixSuperRegionQuads -----------------------
(*
 * Formal TLA+ specification (Snowcat-typed for Apalache 0.63.0) of Helix GC's
 * Tight-Heap 4x Medium Super-Region (`span = 4`) Quad Contiguity Preservation,
 * Generational O(1) SWAR Single-Region Segregation, `hotFreeMag` Batch Refill
 * & Pre-Old-Pop Flush, Quad-Aligned Deferred Reclamation (`reclaimOldHead`
 * Steal Guard & Batch), and Non-Multiple-of-4 `TryShrinkTail` Padded-Tail LAFF.
 *
 * Models a complete 2-group Super-Region relay evacuation cycle
 * (`PH_PRE_G0 -> PH_EVAC_G0 -> PH_BETWEEN -> PH_EVAC_G1 -> PH_DONE`)
 * with concurrent Young allocations (cached `hotFreeMag` pop and 2-slot batch
 * refill-and-pop matching `helixHotFreeMagPop`), pre-Old `hotFreeMag` flush
 * (`helixHotFreeMagFlushLocked`), Young GC sweep, `256 KiB` mutator 1-region
 * reclaim steals, and quad-aligned batch drains across 3 representative
 * 4-aligned quads `q0, q1, q2` (12 regions total):
 *   - Mode A (`committedLimit = 12`, tight-heap 2-group relay):
 *       `q0 = SUPER_G0 (4)`, `q1 = 1 OLD_SINGLE + 3 FREE`, `q2 = 4 FREE`.
 *       Up to 4 steady single regions (`8/12` live + `4/12` To-Space = 100%
 *       arena utilization during `EVAC_G0` and `EVAC_G1`!) plus transient
 *       Young bursts up to 5 single regions before Young GC sweep.
 *   - Mode B (`committedLimit = 10`, non-multiple-of-4 committed tail
 *     `q2 = 2 FREE + 2 UNCOMMITTED`):
 *       `q0 = SUPER_G0 (4)`, `q1 = 1 OLD_SINGLE + 3 FREE`,
 *       `q2 = 2 FREE + 2 UNCOMMITTED`. Up to `8/10` simultaneously occupied
 *       committed regions (`q0 + q1` 100% full, leaving ONLY `q2` free);
 *       verifies `combPadded = freeComb | ~validMask` never misclassifies
 *       the non-aligned 2-region tail `q2` as a partial hole, keeping `q2`'s
 *       2 committed regions 100% `FREE` for `TryShrinkTail` + HAF decay.
 *)
EXTENDS Integers

SUP_NONE == 0
SUP_G0   == 1
SUP_G1   == 2
SUP_TO   == 3

KIND_EPHEMERAL  == 1
KIND_LONG_LIVED == 2

PH_PRE_G0  == 0
PH_EVAC_G0 == 1
PH_BETWEEN == 2
PH_EVAC_G1 == 3
PH_DONE    == 4

VARIABLES
    \* @type: Int;
    fr0,
    \* @type: Int;
    fr1,
    \* @type: Int;
    fr2,
    \* @type: Int;
    mag0,
    \* @type: Int;
    mag1,
    \* @type: Int;
    mag2,
    \* @type: Int;
    yng0,
    \* @type: Int;
    yng1,
    \* @type: Int;
    yng2,
    \* @type: Int;
    old0,
    \* @type: Int;
    old1,
    \* @type: Int;
    old2,
    \* @type: Int;
    rec0,
    \* @type: Int;
    rec1,
    \* @type: Int;
    rec2,
    \* @type: Int;
    sup0,
    \* @type: Int;
    sup1,
    \* @type: Int;
    sup2,
    \* @type: Int;
    unc2,
    \* @type: Int;
    gcPhase,
    \* @type: Int;
    ygcCycles,
    \* @type: Int;
    committedLimit,
    \* @type: Bool;
    fullQuadShatteredDespitePartial,
    \* @type: Bool;
    starvedGroupEvac

vars == <<
    fr0, fr1, fr2, mag0, mag1, mag2, yng0, yng1, yng2,
    old0, old1, old2, rec0, rec1, rec2, sup0, sup1, sup2,
    unc2, gcPhase, ygcCycles, committedLimit,
    fullQuadShatteredDespitePartial, starvedGroupEvac
>>

HotMagTotal == mag0 + mag1 + mag2
YoungTotal  == yng0 + yng1 + yng2
OldTotal    == old0 + old1 + old2

\* @type: (Int, Int, Int, Int, Int, Int) => Int;
QuadRank(f, u, o, r, s, kind) ==
    IF f = 0 THEN 99
    ELSE IF (f + u) = 4 THEN 3
    ELSE IF (o > 0) \/ (r > 0) \/ (s /= SUP_NONE) THEN
        (IF kind = KIND_LONG_LIVED THEN 1 ELSE 2)
    ELSE
        (IF kind = KIND_EPHEMERAL THEN 1 ELSE 2)

\* @type: (Int, Int, Int, Int) => Int;
PickQuad(f0, f1, f2, kind) ==
    LET r0 == QuadRank(f0, 0,    old0, rec0, sup0, kind)
        r1 == QuadRank(f1, 0,    old1, rec1, sup1, kind)
        r2 == QuadRank(f2, unc2, old2, rec2, sup2, kind)
    IN IF (r0 < 99) /\ (r0 <= r1) /\ (r0 <= r2) THEN 0
       ELSE IF (r1 < 99) /\ (r1 <= r2) THEN 1
       ELSE IF (r2 < 99) THEN 2
       ELSE -1

\* @type: (Int, Int, Int) => Bool;
HasPartial(f0, f1, f2) ==
    ((f0 > 0) /\ (f0 < 4)) \/
    ((f1 > 0) /\ (f1 < 4)) \/
    ((f2 > 0) /\ ((f2 + unc2) < 4))

\* @type: (Int, Int, Int) => Bool;
HasOldPartial(f0, f1, f2) ==
    ((f0 > 0) /\ (f0 < 4) /\ ((old0 > 0) \/ (rec0 > 0) \/ (sup0 /= SUP_NONE))) \/
    ((f1 > 0) /\ (f1 < 4) /\ ((old1 > 0) \/ (rec1 > 0) \/ (sup1 /= SUP_NONE))) \/
    ((f2 > 0) /\ ((f2 + unc2) < 4) /\ ((old2 > 0) \/ (rec2 > 0) \/ (sup2 /= SUP_NONE)))

\* @type: (Int, Int, Int, Int) => Bool;
BrokeFullDespitePartial(q, f0, f1, f2) ==
    HasPartial(f0, f1, f2) /\
    (((q = 0) /\ (f0 = 4)) \/ ((q = 1) /\ (f1 = 4)) \/ ((q = 2) /\ (f2 = 4)))

HasReclaimQueued == (rec0 > 0) \/ (rec1 > 0) \/ (rec2 > 0)
SuperOpened == (sup0 /= SUP_NONE) \/ (sup1 /= SUP_NONE) \/ (sup2 /= SUP_NONE)

MaxEphemeralCap ==
    IF (committedLimit = 12) /\ (ygcCycles < 1) THEN 5 ELSE 4

MaxOldPlusYoungCap == 4

Init ==
    /\ (   /\ committedLimit = 12
           /\ sup0 = SUP_G0 /\ sup1 = SUP_NONE /\ sup2 = SUP_NONE
           /\ old0 = 0      /\ old1 = 1        /\ old2 = 0
           /\ fr0  = 0      /\ fr1  = 3        /\ fr2  = 4
           /\ unc2 = 0
           /\ gcPhase = PH_PRE_G0
        \/ /\ committedLimit = 10
           /\ sup0 = SUP_G0 /\ sup1 = SUP_NONE /\ sup2 = SUP_NONE
           /\ old0 = 0      /\ old1 = 1        /\ old2 = 0
           /\ fr0  = 0      /\ fr1  = 3        /\ fr2  = 2
           /\ unc2 = 2
           /\ gcPhase = PH_BETWEEN
       )
    /\ mag0 = 0 /\ mag1 = 0 /\ mag2 = 0
    /\ yng0 = 0 /\ yng1 = 0 /\ yng2 = 0
    /\ rec0 = 0 /\ rec1 = 0 /\ rec2 = 0
    /\ ygcCycles = 0
    /\ fullQuadShatteredDespitePartial = FALSE
    /\ starvedGroupEvac = FALSE

\* ============================================================================
\* 1. Ephemeral Allocation: `helixHotFreeMagPop` (Pop Cached OR Batch-Refill-2)
\* ============================================================================

MutatorPopCachedHotMag ==
    /\ gcPhase /= PH_DONE
    /\ ygcCycles < 1
    /\ HotMagTotal > 0
    /\ (OldTotal + YoungTotal) < MaxEphemeralCap
    /\ LET q == IF mag0 > 0 THEN 0 ELSE IF mag1 > 0 THEN 1 ELSE 2
       IN /\ mag0' = (IF q = 0 THEN mag0 - 1 ELSE mag0)
          /\ mag1' = (IF q = 1 THEN mag1 - 1 ELSE mag1)
          /\ mag2' = (IF q = 2 THEN mag2 - 1 ELSE mag2)
          /\ yng0' = (IF q = 0 THEN yng0 + 1 ELSE yng0)
          /\ yng1' = (IF q = 1 THEN yng1 + 1 ELSE yng1)
          /\ yng2' = (IF q = 2 THEN yng2 + 1 ELSE yng2)
    /\ UNCHANGED <<fr0, fr1, fr2, old0, old1, old2, rec0, rec1, rec2,
                   sup0, sup1, sup2, unc2, gcPhase, ygcCycles, committedLimit,
                   fullQuadShatteredDespitePartial, starvedGroupEvac>>

MutatorAllocYoungWithMagRefill ==
    /\ gcPhase /= PH_DONE
    /\ ygcCycles < 1
    /\ HotMagTotal = 0
    /\ (OldTotal + YoungTotal) < MaxEphemeralCap
    /\ (fr0 + fr1 + fr2) > 0
    /\ LET q1   == PickQuad(fr0, fr1, fr2, KIND_EPHEMERAL)
           bad1 == BrokeFullDespitePartial(q1, fr0, fr1, fr2)
           mf0  == IF q1 = 0 THEN fr0 - 1 ELSE fr0
           mf1  == IF q1 = 1 THEN fr1 - 1 ELSE fr1
           mf2  == IF q1 = 2 THEN fr2 - 1 ELSE fr2
           canCache == ((OldTotal + YoungTotal + 1) < MaxEphemeralCap) /\
                       ((mf0 + mf1 + mf2) > 0)
           q2   == IF canCache THEN PickQuad(mf0, mf1, mf2, KIND_EPHEMERAL) ELSE -1
           bad2 == canCache /\ BrokeFullDespitePartial(q2, mf0, mf1, mf2)
       IN /\ fr0'  = (IF q2 = 0 THEN mf0 - 1 ELSE mf0)
          /\ fr1'  = (IF q2 = 1 THEN mf1 - 1 ELSE mf1)
          /\ fr2'  = (IF q2 = 2 THEN mf2 - 1 ELSE mf2)
          /\ yng0' = (IF q1 = 0 THEN yng0 + 1 ELSE yng0)
          /\ yng1' = (IF q1 = 1 THEN yng1 + 1 ELSE yng1)
          /\ yng2' = (IF q1 = 2 THEN yng2 + 1 ELSE yng2)
          /\ mag0' = (IF q2 = 0 THEN mag0 + 1 ELSE mag0)
          /\ mag1' = (IF q2 = 1 THEN mag1 + 1 ELSE mag1)
          /\ mag2' = (IF q2 = 2 THEN mag2 + 1 ELSE mag2)
          /\ fullQuadShatteredDespitePartial' =
               (fullQuadShatteredDespitePartial \/ bad1 \/ bad2)
    /\ UNCHANGED <<old0, old1, old2, rec0, rec1, rec2, sup0, sup1, sup2,
                   unc2, gcPhase, ygcCycles, committedLimit, starvedGroupEvac>>

\* ============================================================================
\* 2. Long-Lived 1-Region Old Promotion (with Atomic Pre-Old `hotFreeMag` Flush)
\*    and Young GC Sweep
\* ============================================================================

GcAllocOldSingle ==
    /\ gcPhase /= PH_DONE
    /\ (OldTotal + YoungTotal) < MaxOldPlusYoungCap
    /\ ((fr0 + fr1 + fr2 + HotMagTotal) > 0)
    /\ LET flush == (~HasOldPartial(fr0, fr1, fr2)) /\ (HotMagTotal > 0)
           ef0   == IF flush THEN fr0 + mag0 ELSE fr0
           ef1   == IF flush THEN fr1 + mag1 ELSE fr1
           ef2   == IF flush THEN fr2 + mag2 ELSE fr2
           q     == PickQuad(ef0, ef1, ef2, KIND_LONG_LIVED)
           bad   == BrokeFullDespitePartial(q, ef0, ef1, ef2)
       IN /\ fr0'  = (IF q = 0 THEN ef0 - 1 ELSE ef0)
          /\ fr1'  = (IF q = 1 THEN ef1 - 1 ELSE ef1)
          /\ fr2'  = (IF q = 2 THEN ef2 - 1 ELSE ef2)
          /\ mag0' = (IF flush THEN 0 ELSE mag0)
          /\ mag1' = (IF flush THEN 0 ELSE mag1)
          /\ mag2' = (IF flush THEN 0 ELSE mag2)
          /\ old0' = (IF q = 0 THEN old0 + 1 ELSE old0)
          /\ old1' = (IF q = 1 THEN old1 + 1 ELSE old1)
          /\ old2' = (IF q = 2 THEN old2 + 1 ELSE old2)
          /\ fullQuadShatteredDespitePartial' =
               (fullQuadShatteredDespitePartial \/ bad)
    /\ UNCHANGED <<yng0, yng1, yng2, rec0, rec1, rec2, sup0, sup1, sup2,
                   unc2, gcPhase, ygcCycles, committedLimit, starvedGroupEvac>>

YoungGcSweep ==
    /\ ygcCycles < 1
    /\ (YoungTotal + HotMagTotal) > 0
    /\ fr0' = fr0 + yng0 + mag0
    /\ fr1' = fr1 + yng1 + mag1
    /\ fr2' = fr2 + yng2 + mag2
    /\ yng0' = 0 /\ yng1' = 0 /\ yng2' = 0
    /\ mag0' = 0 /\ mag1' = 0 /\ mag2' = 0
    /\ ygcCycles' = ygcCycles + 1
    /\ UNCHANGED <<old0, old1, old2, rec0, rec1, rec2, sup0, sup1, sup2,
                   unc2, gcPhase, committedLimit,
                   fullQuadShatteredDespitePartial, starvedGroupEvac>>

\* ============================================================================
\* 3. Deferred Reclamation (`reclaimOldHead` Steal Guard & Quad-Aligned Batch)
\* ============================================================================

MutatorStealReclaimSingleton ==
    /\ gcPhase /= PH_DONE
    /\ ygcCycles < 1
    /\ (OldTotal + YoungTotal + HotMagTotal) < MaxEphemeralCap
    /\ rec0 > 0 /\ ~(SuperOpened /\ (rec0 = 4))
    /\ rec0' = rec0 - 1 /\ yng0' = yng0 + 1
    /\ UNCHANGED <<fr0, fr1, fr2, mag0, mag1, mag2, yng1, yng2, old0, old1, old2,
                   rec1, rec2, sup0, sup1, sup2, unc2, gcPhase, ygcCycles,
                   committedLimit, fullQuadShatteredDespitePartial, starvedGroupEvac>>

DrainReclaimQuadAligned ==
    /\ HasReclaimQueued
    /\ fr0' = fr0 + rec0 /\ fr1' = fr1 + rec1 /\ fr2' = fr2 + rec2
    /\ rec0' = 0 /\ rec1' = 0 /\ rec2' = 0
    /\ UNCHANGED <<mag0, mag1, mag2, yng0, yng1, yng2, old0, old1, old2,
                   sup0, sup1, sup2, unc2, gcPhase, ygcCycles,
                   committedLimit, fullQuadShatteredDespitePartial, starvedGroupEvac>>

\* ============================================================================
\* 4. Multi-Group Medium Super-Region Relay Evacuation (`g0 -> g1`)
\* ============================================================================

OldGcInitGroup0 ==
    /\ gcPhase = PH_PRE_G0
    /\ ~HasReclaimQueued /\ (YoungTotal = 0) /\ (HotMagTotal = 0)
    /\ LET qTo == IF fr2 = 4 THEN 2 ELSE IF fr1 = 4 THEN 1 ELSE -1
       IN /\ starvedGroupEvac' = (starvedGroupEvac \/ (qTo < 0))
          /\ fr1'  = (IF qTo = 1 THEN 0 ELSE fr1)
          /\ fr2'  = (IF qTo = 2 THEN 0 ELSE fr2)
          /\ sup1' = (IF qTo = 1 THEN SUP_TO ELSE sup1)
          /\ sup2' = (IF qTo = 2 THEN SUP_TO ELSE sup2)
          /\ gcPhase' = (IF qTo < 0 THEN PH_DONE ELSE PH_EVAC_G0)
    /\ UNCHANGED <<fr0, mag0, mag1, mag2, yng0, yng1, yng2, old0, old1, old2,
                   rec0, rec1, rec2, sup0, unc2, ygcCycles, committedLimit,
                   fullQuadShatteredDespitePartial>>

OldGcFinishGroup0 ==
    /\ gcPhase = PH_EVAC_G0
    /\ rec0' = 4 /\ sup0' = SUP_NONE
    /\ sup1' = (IF sup1 = SUP_TO THEN SUP_G1 ELSE sup1)
    /\ sup2' = (IF sup2 = SUP_TO THEN SUP_G1 ELSE sup2)
    /\ gcPhase' = PH_BETWEEN
    /\ UNCHANGED <<fr0, fr1, fr2, mag0, mag1, mag2, yng0, yng1, yng2,
                   old0, old1, old2, rec1, rec2, unc2, ygcCycles,
                   committedLimit, fullQuadShatteredDespitePartial, starvedGroupEvac>>

OldGcInitGroup1 ==
    /\ gcPhase = PH_BETWEEN
    /\ ~HasReclaimQueued /\ (YoungTotal = 0) /\ (HotMagTotal = 0)
    /\ LET hasG1 == ((sup1 = SUP_G1) \/ (sup2 = SUP_G1))
           ok0   == (fr0 = 4)
       IN /\ starvedGroupEvac' = (starvedGroupEvac \/ (hasG1 /\ ~ok0))
          /\ fr0'  = (IF hasG1 /\ ok0 THEN 0 ELSE fr0)
          /\ sup0' = (IF hasG1 /\ ok0 THEN SUP_TO ELSE sup0)
          /\ gcPhase' = (IF hasG1 /\ ok0 THEN PH_EVAC_G1 ELSE PH_DONE)
    /\ UNCHANGED <<fr1, fr2, mag0, mag1, mag2, yng0, yng1, yng2,
                   old0, old1, old2, rec0, rec1, rec2, sup1, sup2,
                   unc2, ygcCycles, committedLimit,
                   fullQuadShatteredDespitePartial>>

OldGcFinishGroup1 ==
    /\ gcPhase = PH_EVAC_G1
    /\ rec1' = (IF sup1 = SUP_G1 THEN 4 ELSE rec1)
    /\ rec2' = (IF sup2 = SUP_G1 THEN 4 ELSE rec2)
    /\ sup0' = (IF sup0 = SUP_TO THEN SUP_G0 ELSE sup0)
    /\ sup1' = (IF sup1 = SUP_G1 THEN SUP_NONE ELSE sup1)
    /\ sup2' = (IF sup2 = SUP_G1 THEN SUP_NONE ELSE sup2)
    /\ gcPhase' = PH_DONE
    /\ UNCHANGED <<fr0, fr1, fr2, mag0, mag1, mag2, yng0, yng1, yng2,
                   old0, old1, old2, rec0, unc2, ygcCycles, committedLimit,
                   fullQuadShatteredDespitePartial, starvedGroupEvac>>

DoneStutter ==
    /\ gcPhase = PH_DONE /\ ~HasReclaimQueued
    /\ UNCHANGED vars

Next ==
    \/ MutatorPopCachedHotMag
    \/ MutatorAllocYoungWithMagRefill
    \/ GcAllocOldSingle
    \/ YoungGcSweep
    \/ MutatorStealReclaimSingleton
    \/ DrainReclaimQuadAligned
    \/ OldGcInitGroup0
    \/ OldGcFinishGroup0
    \/ OldGcInitGroup1
    \/ OldGcFinishGroup1
    \/ DoneStutter

\* ============================================================================
\* 5. Safety & Quantitative Anti-Fragmentation Invariants
\* ============================================================================

\* @type: Int => Int;
SupW(s) == IF s = SUP_NONE THEN 0 ELSE 4

Inv1_QuadSlotConservation ==
    /\ fr0 >= 0 /\ mag0 >= 0 /\ yng0 >= 0 /\ old0 >= 0 /\ rec0 >= 0
    /\ fr1 >= 0 /\ mag1 >= 0 /\ yng1 >= 0 /\ old1 >= 0 /\ rec1 >= 0
    /\ fr2 >= 0 /\ mag2 >= 0 /\ yng2 >= 0 /\ old2 >= 0 /\ rec2 >= 0
    /\ (fr0 + mag0 + yng0 + old0 + rec0 + SupW(sup0)) = 4
    /\ (fr1 + mag1 + yng1 + old1 + rec1 + SupW(sup1)) = 4
    /\ (fr2 + mag2 + yng2 + old2 + rec2 + unc2 + SupW(sup2)) = 4

Inv2_PartialFirstPreservesQuads ==
    ~fullQuadShatteredDespitePartial

Inv3_GenerationalOldCoLocation ==
    ((IF old0 > 0 THEN 1 ELSE 0) +
     (IF old1 > 0 THEN 1 ELSE 0) +
     (IF old2 > 0 THEN 1 ELSE 0)) <= 1

Inv4_MultiGroupEvacNeverStarves ==
    ~starvedGroupEvac

Inv5_ZeroFalseOomWorkConserving ==
    ((fr0 + fr1 + fr2) > 0) =>
        ((PickQuad(fr0, fr1, fr2, KIND_EPHEMERAL) >= 0) /\
         (PickQuad(fr0, fr1, fr2, KIND_LONG_LIVED) >= 0))

Inv6_PaddedTailCleanForShrink ==
    (committedLimit = 10) =>
        ((fr2 = 2) /\ (mag2 = 0) /\ (yng2 = 0) /\ (old2 = 0))

SafetyBool ==
    IF (Inv1_QuadSlotConservation /\
        Inv2_PartialFirstPreservesQuads /\
        Inv3_GenerationalOldCoLocation /\
        Inv4_MultiGroupEvacNeverStarves /\
        Inv5_ZeroFalseOomWorkConserving /\
        Inv6_PaddedTailCleanForShrink)
    THEN 1 ELSE 0

Safety == (SafetyBool = 1)

=============================================================================
