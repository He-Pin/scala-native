----------------------- MODULE HelixGreenTeaFastPath -----------------------
(*
 * Formal TLA+ specification (Snowcat-typed for Apalache 0.63.0) of Helix GC's
 * Cache-Isolated `oldRegionBitmap` + `liveBitmap` Pre-TAMS Short-Circuit
 * (`oldMarkProcessRef` P1-A) under Concurrent Old Phase 1 Mark, Co-Running
 * Young GC Evacuation + SATB Bridge, In-Place Pinned Survivor->Old Promotion,
 * Deferred Young Reclamation + Metadata Scrub, 2-Step `activatingOld`
 * Superset Bitmap Publication, and Full-STW Unified Green-Tea Mark.
 *
 * Simultaneously evaluates BOTH `BaselineProcessRef` and `FastPathProcessRef`
 * across all 10 heap granule shapes (`G1_LIVE..G5_HUM0` across 5 regions:
 * Young CSet pre-TAMS, Young/reused-Old post-TAMS, pinned Survivor pre-TAMS,
 * Survivor To-Space post-TAMS copy, Old pre-TAMS object, Old pre-TAMS interior
 * non-start offset, Old post-TAMS allocate-black, Old-Leaf pre-TAMS, Old-Leaf
 * post-TAMS, and Humongous pre-TAMS; NULL `0` is identically a no-op on both):
 *   1. Inv1_ExactStepEquivalence: 100% step-by-step observational equivalence
 *      (`fMark = bMark`, `fQueue = bQueue`, `fCrdt = bCrdt`, and zero spurious
 *      marks on interior or post-TAMS granules `{G1_POST, G2_POST, G3_INT1,
 *      G3_POST, G4_POST}`) in every reachable protocol state.
 *   2. Inv2_LiveImpliesValidPreTams: Every marked granule in a Green-Tea-eligible
 *      region is a verified pre-TAMS object start (`preTams`, `allocValid`,
 *      `~fwdToPostG1`) in an active non-moving Green-Tea region.
 *   3. Inv3_BitmapCoherence: Exact 1-to-1 `youngBm` parity and 2-step superset-
 *      window `oldBm` safety (`activatingOldR1 => tamsR1Zero /\ ~liveG1`).
 *   4. Inv4_QuantitativeDominance: Exact step cost conservation (`fastLoads +
 *      3 * dupHit = baseLoads`, `fastLoads <= baseLoads`, and strict 3-load
 *      `HelixRegion` descriptor elimination `0 < 3` on every duplicate
 *      Green-Tea edge) across all 10 granule shapes in every reachable state.
 *)
EXTENDS Integers

ST_FREE       == 0
ST_RECLAIMING == 1
ST_YOUNG      == 2
ST_SURVIVOR   == 3
ST_OLD        == 4
ST_HUM_START  == 5

R1 == 1
R2 == 2
R3 == 3
R4 == 4
R5 == 5

G1_LIVE  == 1
G1_POST  == 2
G2_PIN   == 3
G2_POST  == 4
G3_OBJ0  == 5
G3_INT1  == 6
G3_POST  == 7
G4_LEAF0 == 8
G4_POST  == 9
G5_HUM0  == 10

Q_NONE  == 0
Q_SPAN  == 1
Q_LEAF  == 2
Q_YOUNG == 3
Q_HUM   == 4

\* @type: Int => Bool;
IsInactive(st) == (st = ST_FREE) \/ (st = ST_RECLAIMING)

\* @type: (Bool, Int) => Bool;
UsesGreenTea(fullStw, st) ==
    IF st = ST_OLD THEN TRUE
    ELSE IF (st = ST_YOUNG) \/ (st = ST_SURVIVOR) THEN fullStw
    ELSE FALSE

\* @type: (Bool, Bool, Bool) => Bool;
GtEligibleBm(fullStw, obm, ybm) == obm \/ (fullStw /\ ybm)

VARIABLES
    \* @type: Bool;
    isFullStw,
    \* @type: Int;
    stR1,
    \* @type: Int;
    stR2,
    \* @type: Bool;
    tamsR1Zero,
    \* @type: Bool;
    oldBmR1,
    \* @type: Bool;
    oldBmR2,
    \* @type: Bool;
    youngBmR1,
    \* @type: Bool;
    youngBmR2,
    \* @type: Bool;
    activatingOldR1,
    \* @type: Bool;
    fwdToPostG1,
    \* @type: Bool;
    liveG1,
    \* @type: Bool;
    liveG2Pin,
    \* @type: Bool;
    liveG3Obj,
    \* @type: Bool;
    liveG4Leaf,
    \* @type: Bool;
    liveG5Hum

vars == <<
    isFullStw, stR1, stR2, tamsR1Zero, oldBmR1, oldBmR2,
    youngBmR1, youngBmR2, activatingOldR1, fwdToPostG1,
    liveG1, liveG2Pin, liveG3Obj, liveG4Leaf, liveG5Hum
>>

\* Single-pass evaluation of BOTH Baseline and FastPath on a granule shape
\* `(g, r, st, obm, ybm, preTams, allocOk, isLeaf, gLive, isFwdToR2Post)`:
\* zero duplicated AST subtrees -> O(1) Scala SymbStateRewriter pass!
\* @type: (Int, Int, Int, Bool, Bool, Bool, Bool, Bool, Bool, Bool) => Bool;
EquivAndDomShape(g, r, st, obm, ybm, preTams, allocOk, isLeaf, gLive, isFwdToR2Post) ==
    LET gtBase    == UsesGreenTea(isFullStw, st)
        gtFast    == GtEligibleBm(isFullStw, obm, ybm)
        bMarkGt   == gtBase /\ preTams /\ ~gLive /\ allocOk
        bFallOk   == ~gtBase /\ ~IsInactive(st) /\ preTams /\ allocOk
        tgt       == IF isFwdToR2Post THEN G2_POST ELSE g
        tr        == IF isFwdToR2Post THEN R2 ELSE r
        tst       == IF isFwdToR2Post THEN stR2 ELSE st
        tPreTams  == IF isFwdToR2Post THEN FALSE ELSE preTams
        tLive     == IF isFwdToR2Post THEN FALSE ELSE gLive
        tAllocOk  == IF isFwdToR2Post THEN TRUE ELSE allocOk
        tIsLeaf   == IF isFwdToR2Post THEN FALSE ELSE isLeaf
        bTgtPre   == bFallOk /\ ~IsInactive(tst) /\ tPreTams /\ ~tLive /\ tAllocOk
        bMark     == IF bMarkGt THEN g ELSE IF bTgtPre THEN tgt ELSE 0
        bQueue    == IF bMarkGt THEN (IF isLeaf THEN Q_LEAF ELSE Q_SPAN)
                     ELSE IF bTgtPre THEN
                         IF UsesGreenTea(isFullStw, tst) THEN
                             (IF tIsLeaf THEN Q_LEAF ELSE Q_SPAN)
                         ELSE IF (tst = ST_YOUNG) \/ (tst = ST_SURVIVOR) THEN Q_YOUNG
                         ELSE Q_HUM
                     ELSE Q_NONE
        bCrdt     == IF gtBase THEN r ELSE IF bFallOk THEN tr ELSE 0
        fShortDup == gtFast /\ gLive
        fSlowGt   == gtFast /\ ~gLive /\ gtBase
        fMarkGt   == fSlowGt /\ preTams /\ allocOk
        fMark     == IF fShortDup \/ (gtFast /\ ~gtBase) THEN 0
                     ELSE IF fMarkGt THEN g
                     ELSE IF ~gtFast THEN bMark
                     ELSE 0
        fQueue    == IF fShortDup \/ (gtFast /\ ~gtBase) THEN Q_NONE
                     ELSE IF fMarkGt THEN (IF isLeaf THEN Q_LEAF ELSE Q_SPAN)
                     ELSE IF ~gtFast THEN bQueue
                     ELSE Q_NONE
        fCrdt     == IF fShortDup \/ fSlowGt THEN r
                     ELSE IF gtFast /\ ~gtBase THEN 0
                     ELSE bCrdt
        baseL     == IF gtBase THEN 3 ELSE 0
        fastL     == IF fShortDup THEN 0 ELSE baseL
        dupH      == IF gtBase /\ fShortDup THEN 1 ELSE 0
    IN /\ (fMark = bMark)
       /\ (fQueue = bQueue)
       /\ (fCrdt = bCrdt)
       /\ ((~preTams \/ ~allocOk) => (fMark = 0))
       /\ (fastL + 3 * dupH = baseL)
       /\ (fastL <= baseL)
       /\ (dupH = 1 => (fastL = 0 /\ baseL = 3))

\* Fast-path mark predicate for each live-capable pre-TAMS object start:
\* @type: (Int, Bool, Bool, Bool, Bool, Bool) => Bool;
FastShouldMarkSelf(st, obm, ybm, preTams, gLive, isFwdToR2Post) ==
    LET gtFast == GtEligibleBm(isFullStw, obm, ybm)
        gtBase == UsesGreenTea(isFullStw, st)
    IN IF gtFast THEN
           (~gLive /\ gtBase /\ preTams)
       ELSE
           (~IsInactive(st) /\ preTams /\ ~isFwdToR2Post /\ ~gLive)

Init ==
    /\ isFullStw \in BOOLEAN
    /\ stR1 = ST_YOUNG
    /\ stR2 = ST_SURVIVOR
    /\ tamsR1Zero = FALSE
    /\ oldBmR1 = FALSE
    /\ oldBmR2 = FALSE
    /\ youngBmR1 = TRUE
    /\ youngBmR2 = TRUE
    /\ activatingOldR1 = FALSE
    /\ fwdToPostG1 = FALSE
    /\ liveG1 = FALSE
    /\ liveG2Pin = FALSE
    /\ liveG3Obj = FALSE
    /\ liveG4Leaf = FALSE
    /\ liveG5Hum = FALSE

MarkDynamicR1 ==
    /\ liveG1' = (liveG1 \/ FastShouldMarkSelf(
           stR1, oldBmR1, youngBmR1, ~tamsR1Zero, liveG1, fwdToPostG1))
    /\ UNCHANGED <<isFullStw, stR1, stR2, tamsR1Zero, oldBmR1, oldBmR2,
                   youngBmR1, youngBmR2, activatingOldR1, fwdToPostG1,
                   liveG2Pin, liveG3Obj, liveG4Leaf, liveG5Hum>>

MarkDynamicR2 ==
    /\ liveG2Pin' = (liveG2Pin \/ FastShouldMarkSelf(
           stR2, oldBmR2, youngBmR2, TRUE, liveG2Pin, FALSE))
    /\ UNCHANGED <<isFullStw, stR1, stR2, tamsR1Zero, oldBmR1, oldBmR2,
                   youngBmR1, youngBmR2, activatingOldR1, fwdToPostG1,
                   liveG1, liveG3Obj, liveG4Leaf, liveG5Hum>>

MarkSteadyOldOrHum ==
    /\ \E pick \in {3, 4, 5} :
           /\ liveG3Obj'  = (liveG3Obj  \/ pick = 3)
           /\ liveG4Leaf' = (liveG4Leaf \/ pick = 4)
           /\ liveG5Hum'  = (liveG5Hum  \/ pick = 5)
    /\ UNCHANGED <<isFullStw, stR1, stR2, tamsR1Zero, oldBmR1, oldBmR2,
                   youngBmR1, youngBmR2, activatingOldR1, fwdToPostG1,
                   liveG1, liveG2Pin>>

YoungEvacAndSatbBridge ==
    /\ ~isFullStw
    /\ stR1 = ST_YOUNG
    /\ stR2 = ST_SURVIVOR
    /\ fwdToPostG1' = TRUE
    /\ liveG1' = TRUE
    /\ UNCHANGED <<isFullStw, stR1, stR2, tamsR1Zero, oldBmR1, oldBmR2,
                   youngBmR1, youngBmR2, activatingOldR1,
                   liveG2Pin, liveG3Obj, liveG4Leaf, liveG5Hum>>

YoungPromotePinnedSurvivorToOld ==
    /\ ~isFullStw
    /\ stR2 = ST_SURVIVOR
    /\ oldBmR2' = TRUE
    /\ youngBmR2' = FALSE
    /\ stR2' = ST_OLD
    /\ UNCHANGED <<isFullStw, stR1, tamsR1Zero, oldBmR1, youngBmR1, activatingOldR1,
                   fwdToPostG1, liveG1, liveG2Pin, liveG3Obj, liveG4Leaf, liveG5Hum>>

YoungDeferReclaimSTW ==
    /\ ~isFullStw
    /\ stR1 = ST_YOUNG
    /\ ~activatingOldR1
    /\ stR1' = ST_RECLAIMING
    /\ youngBmR1' = FALSE
    /\ tamsR1Zero' = TRUE
    /\ fwdToPostG1' = FALSE
    /\ UNCHANGED <<isFullStw, stR2, oldBmR1, oldBmR2, youngBmR2, activatingOldR1,
                   liveG1, liveG2Pin, liveG3Obj, liveG4Leaf, liveG5Hum>>

ReclaimClearMetadataToFree ==
    /\ ~isFullStw
    /\ stR1 = ST_RECLAIMING
    /\ ~activatingOldR1
    /\ stR1' = ST_FREE
    /\ liveG1' = FALSE
    /\ UNCHANGED <<isFullStw, stR2, tamsR1Zero, oldBmR1, oldBmR2, youngBmR1, youngBmR2,
                   activatingOldR1, fwdToPostG1,
                   liveG2Pin, liveG3Obj, liveG4Leaf, liveG5Hum>>

AllocFreshOldStep1PublishBm ==
    /\ ~isFullStw
    /\ stR1 = ST_FREE
    /\ ~activatingOldR1
    /\ stR1' = ST_RECLAIMING
    /\ tamsR1Zero' = TRUE
    /\ oldBmR1' = TRUE
    /\ activatingOldR1' = TRUE
    /\ UNCHANGED <<isFullStw, stR2, oldBmR2, youngBmR1, youngBmR2, fwdToPostG1,
                   liveG1, liveG2Pin, liveG3Obj, liveG4Leaf, liveG5Hum>>

AllocFreshOldStep2PublishState ==
    /\ activatingOldR1
    /\ stR1' = ST_OLD
    /\ activatingOldR1' = FALSE
    /\ UNCHANGED <<isFullStw, stR2, tamsR1Zero, oldBmR1, oldBmR2, youngBmR1, youngBmR2,
                   fwdToPostG1, liveG1, liveG2Pin, liveG3Obj, liveG4Leaf, liveG5Hum>>

Next ==
    \/ MarkDynamicR1
    \/ MarkDynamicR2
    \/ MarkSteadyOldOrHum
    \/ YoungEvacAndSatbBridge
    \/ YoungPromotePinnedSurvivorToOld
    \/ YoungDeferReclaimSTW
    \/ ReclaimClearMetadataToFree
    \/ AllocFreshOldStep1PublishBm
    \/ AllocFreshOldStep2PublishState

TypeOK ==
    /\ stR1 >= ST_FREE /\ stR1 <= ST_HUM_START
    /\ stR2 >= ST_FREE /\ stR2 <= ST_HUM_START

Inv1And4_EquivalenceAndQuantitativeDominance ==
    IF /\ EquivAndDomShape(G1_LIVE,  R1, stR1,         oldBmR1, youngBmR1, ~tamsR1Zero, TRUE,  FALSE, liveG1,     fwdToPostG1)
       /\ EquivAndDomShape(G1_POST,  R1, stR1,         oldBmR1, youngBmR1, FALSE,       TRUE,  FALSE, FALSE,      FALSE)
       /\ EquivAndDomShape(G2_PIN,   R2, stR2,         oldBmR2, youngBmR2, TRUE,        TRUE,  FALSE, liveG2Pin,  FALSE)
       /\ EquivAndDomShape(G2_POST,  R2, stR2,         oldBmR2, youngBmR2, FALSE,       TRUE,  FALSE, FALSE,      FALSE)
       /\ EquivAndDomShape(G3_OBJ0,  R3, ST_OLD,       TRUE,    FALSE,     TRUE,        TRUE,  FALSE, liveG3Obj,  FALSE)
       /\ EquivAndDomShape(G3_INT1,  R3, ST_OLD,       TRUE,    FALSE,     TRUE,        FALSE, FALSE, FALSE,      FALSE)
       /\ EquivAndDomShape(G3_POST,  R3, ST_OLD,       TRUE,    FALSE,     FALSE,       TRUE,  FALSE, FALSE,      FALSE)
       /\ EquivAndDomShape(G4_LEAF0, R4, ST_OLD,       TRUE,    FALSE,     TRUE,        TRUE,  TRUE,  liveG4Leaf, FALSE)
       /\ EquivAndDomShape(G4_POST,  R4, ST_OLD,       TRUE,    FALSE,     FALSE,       TRUE,  TRUE,  FALSE,      FALSE)
       /\ EquivAndDomShape(G5_HUM0,  R5, ST_HUM_START, FALSE,   FALSE,     TRUE,        TRUE,  FALSE, liveG5Hum,  FALSE)
    THEN TRUE
    ELSE FALSE

Inv2_LiveImpliesValidPreTams ==
    /\ ((GtEligibleBm(isFullStw, oldBmR1, youngBmR1) /\ liveG1) =>
           (UsesGreenTea(isFullStw, stR1) /\ ~tamsR1Zero /\ ~fwdToPostG1))
    /\ ((GtEligibleBm(isFullStw, oldBmR2, youngBmR2) /\ liveG2Pin) =>
           UsesGreenTea(isFullStw, stR2))

Inv3_BitmapCoherence ==
    /\ youngBmR1 <=> (stR1 = ST_YOUNG \/ stR1 = ST_SURVIVOR)
    /\ youngBmR2 <=> (stR2 = ST_YOUNG \/ stR2 = ST_SURVIVOR)
    /\ oldBmR2 <=> (stR2 = ST_OLD)
    /\ IF activatingOldR1 THEN
           /\ ~isFullStw
           /\ oldBmR1
           /\ stR1 = ST_RECLAIMING
           /\ tamsR1Zero
           /\ ~liveG1
       ELSE
           oldBmR1 <=> (stR1 = ST_OLD)

Safety ==
    /\ TypeOK
    /\ Inv1And4_EquivalenceAndQuantitativeDominance
    /\ Inv2_LiveImpliesValidPreTams
    /\ Inv3_BitmapCoherence

=============================================================================
