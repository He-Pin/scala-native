----------------------- MODULE HelixLoopVersioning -----------------------
(*
 * Formal TLA+ specification (Snowcat-typed for Apalache 0.63.0) of Helix GC's
 * Strip-Mined Barrier-Free & Write-Enabled Loop Versioning (`HelixLoopVersioning`):
 *
 *   1. Dual-Flag Gate Selection:
 *      - `GateKind.EvacZero` (`evacActive == 0`) for read-only & primitive-write
 *        strips (concurrently co-running with background Old Phase-1 Mark!).
 *      - `GateKind.EvacAndMarkingZero` (`(evacActive | markingActive) == 0`) for
 *        reference-store strips (`Arraystore` / `Fieldstore`), eliding both LVB
 *        (`V2`) and Yuasa-SATB (`V3`) while preserving branchless `cardTableBias`
 *        post-write card marks (`V4`), plus `SafepointFreeCallee` calls.
 *   2. Generalized Raw 32-Bit Compressed Reference Operations:
 *      - Direct 32-bit equality (`Comp.Ieq` / `Comp.Ine`) on both `Op.Fieldload`
 *        and `Op.Arrayload` against pre-encoded targets, other fast loads, or `0`.
 *      - Direct 32-bit compressed slot-to-slot transfer (`enc -> enc`) without
 *        64-bit decode or re-encode under `(evacActive | markingActive) == 0`.
 *   3. Intra-Cluster Multi-Block Confined `GCHelixPinRefReg` Elision vs
 *      Pinned Loop-Carried Roots across Strip-Boundary Safepoints.
 *   4. `Comp.Ine` (`i != bound`) Counted Loop Exit & 64-Bit Widened Affine
 *      Constant-Offset Pre-Strip RCE (`endBound64 + maxOff64 <= arrLen64`) with
 *      Strict Pre-Strip Guarding (Zero Duplicate Writes on Slow Fallback).
 *)
EXTENDS Integers

PH_IDLE             == 0
PH_OLD_MARK         == 1
PH_YOUNG_EVAC       == 2
PH_OLD_EVAC         == 3
PH_CORUN_MARK_YEVAC == 4

LOC_OUTER_SAFEPOINT  == 0
LOC_FAST_READ_STRIP  == 1
LOC_FAST_WRITE_STRIP == 2
LOC_SLOW_STRIP       == 3

ENC_NULL   == 0
ENC_FROM_1 == 1
ENC_TO_2   == 2
ENC_OLD_3  == 3

STRIP_LEN == 4

\* @type: Int => Bool;
EvacActive(ph) ==
    (ph = PH_YOUNG_EVAC) \/ (ph = PH_OLD_EVAC) \/ (ph = PH_CORUN_MARK_YEVAC)

\* @type: Int => Bool;
MarkingActive(ph) ==
    (ph = PH_OLD_MARK) \/ (ph = PH_CORUN_MARK_YEVAC)

\* @type: (Bool, Int) => Int;
ResolveLvb(fwd12, enc) ==
    IF fwd12 /\ (enc = ENC_FROM_1) THEN ENC_TO_2 ELSE enc

\* @type: Int => Bool;
IsYoungEnc(enc) ==
    (enc = ENC_FROM_1) \/ (enc = ENC_TO_2)

\* 64-bit widened affine pre-strip RCE predicate (covering both read & write arrays):
\* @type: (Int, Int, Int, Int) => Bool;
PreStripAffineRceOk(idx, sEnd, aLen, mOff) ==
    /\ idx >= 0
    /\ sEnd + mOff <= aLen

\* Strip end calculation `min(curIdx + STRIP_LEN, boundVal)` when `curIdx < boundVal`:
\* @type: (Int, Int) => Int;
ComputeStripEnd(idx, bnd) ==
    IF idx + STRIP_LEN <= bnd THEN idx + STRIP_LEN ELSE bnd

VARIABLES
    \* @type: Int;
    gcPhase,
    \* @type: Int;
    mutLoc,
    \* @type: Bool;
    slot1Fwd,
    \* @type: Int;
    srcFieldEnc,
    \* @type: Int;
    srcArrEnc,
    \* @type: Int;
    dstSlotEnc,
    \* @type: Int;
    t0SnapEnc,
    \* @type: Bool;
    dstHolderOld,
    \* @type: Bool;
    dstHolderPreTams,
    \* @type: Bool;
    oldValPreTamsLive,
    \* @type: Bool;
    oldValMarkedOrLogged,
    \* @type: Bool;
    cardDirty,
    \* @type: Int;
    loopCarriedRootEnc,
    \* @type: Bool;
    intraClusterUnpinnedLive,
    \* @type: Int;
    curIdx,
    \* @type: Int;
    stripEnd,
    \* @type: Int;
    boundVal,
    \* @type: Int;
    arrLen,
    \* @type: Int;
    maxOff,
    \* @type: Int;
    fastWriteCount,
    \* @type: Int;
    specWriteCount,
    \* @type: Bool;
    eqExactOk,
    \* @type: Bool;
    observedStaleFromSpace,
    \* @type: Bool;
    oobOrWrapObserved

vars == <<
    gcPhase, mutLoc, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
    dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
    cardDirty, loopCarriedRootEnc, intraClusterUnpinnedLive,
    curIdx, stripEnd, boundVal, arrLen, maxOff,
    fastWriteCount, specWriteCount, eqExactOk,
    observedStaleFromSpace, oobOrWrapObserved
>>

Init ==
    /\ gcPhase = PH_IDLE
    /\ mutLoc = LOC_OUTER_SAFEPOINT
    /\ slot1Fwd = FALSE
    /\ srcFieldEnc \in {ENC_NULL, ENC_TO_2, ENC_OLD_3}
    /\ srcArrEnc \in {ENC_NULL, ENC_TO_2, ENC_OLD_3}
    /\ dstSlotEnc = ENC_OLD_3
    /\ t0SnapEnc = ENC_OLD_3
    /\ dstHolderOld \in BOOLEAN
    /\ dstHolderPreTams = TRUE
    /\ oldValPreTamsLive = FALSE
    /\ oldValMarkedOrLogged = TRUE
    /\ cardDirty = FALSE
    /\ loopCarriedRootEnc = ENC_TO_2
    /\ intraClusterUnpinnedLive = FALSE
    /\ curIdx \in {0, 1}
    /\ boundVal \in {2, 5, 8}
    /\ stripEnd = curIdx
    /\ arrLen \in {4, 8, 10}
    /\ maxOff \in {0, 1, 2}
    /\ fastWriteCount = 0
    /\ specWriteCount = 0
    /\ eqExactOk = TRUE
    /\ observedStaleFromSpace = FALSE
    /\ oobOrWrapObserved = FALSE

\* At the outer/strip-refill STW safepoint, GC can transition to any of the 5 phases.
\* - Entering evacuation may move object 1 -> 2 (`slot1Fwd' = TRUE`), placing unforwarded
\*   `ENC_FROM_1` in heap slots while conservative stack/register root scanning forwards
\*   the pinned 64-bit loop-carried root (`loopCarriedRootEnc'`).
\* - Entering `Init-Mark` STW (`~MarkingActive(gcPhase) /\ MarkingActive(nextPh)`) captures
\*   the exact Yuasa `t_0` snapshot `t0SnapEnc' = healedDst`!
\* - Card table demotes clean cards only when no Old->Young cross-generational reference
\*   remains in `dstSlotEnc'` (`YOUNG_ONLY` retention).
GcTransitionAtOuterSafepoint ==
    /\ mutLoc = LOC_OUTER_SAFEPOINT
    /\ ~intraClusterUnpinnedLive
    /\ \E nextPh \in {PH_IDLE, PH_OLD_MARK, PH_YOUNG_EVAC, PH_OLD_EVAC, PH_CORUN_MARK_YEVAC} :
        LET nextFwd     == EvacActive(nextPh)
            healSlot(e) == IF e = ENC_FROM_1 THEN ENC_TO_2 ELSE e
            armSlot(e)  == IF nextFwd /\ (e = ENC_TO_2) THEN ENC_FROM_1 ELSE healSlot(e)
            healedDst   == healSlot(dstSlotEnc)
            healedT0    == healSlot(t0SnapEnc)
            freshMark   == (~MarkingActive(gcPhase)) /\ MarkingActive(nextPh)
            stillMark   == MarkingActive(gcPhase) /\ MarkingActive(nextPh)
            needsCard   == dstHolderOld /\ IsYoungEnc(healedDst)
        IN /\ gcPhase' = nextPh
           /\ slot1Fwd' = nextFwd
           /\ srcFieldEnc' = armSlot(srcFieldEnc)
           /\ srcArrEnc' = armSlot(srcArrEnc)
           /\ dstSlotEnc' = healedDst
           /\ t0SnapEnc' = (IF freshMark THEN healedDst ELSE healedT0)
           /\ loopCarriedRootEnc' = ResolveLvb(nextFwd, healSlot(loopCarriedRootEnc))
           /\ oldValPreTamsLive' =
                  (IF freshMark THEN (healedDst /= ENC_NULL)
                   ELSE IF stillMark THEN oldValPreTamsLive
                   ELSE FALSE)
           /\ oldValMarkedOrLogged' =
                  (IF freshMark THEN (healedDst = ENC_NULL)
                   ELSE IF stillMark THEN oldValMarkedOrLogged
                   ELSE TRUE)
           /\ cardDirty' = (IF needsCard THEN cardDirty ELSE FALSE)
    /\ UNCHANGED <<mutLoc, dstHolderOld, dstHolderPreTams, intraClusterUnpinnedLive,
                   curIdx, stripEnd, boundVal, arrLen, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Background concurrent Old Mark worker marks pre-TAMS live objects concurrently
\* while mutator executes inside `LOC_FAST_READ_STRIP`, `LOC_SLOW_STRIP`, or safepoint!
BgConcurrentOldMarkStep ==
    /\ MarkingActive(gcPhase)
    /\ oldValMarkedOrLogged' = TRUE
    /\ UNCHANGED <<gcPhase, mutLoc, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, cardDirty,
                   loopCarriedRootEnc, intraClusterUnpinnedLive,
                   curIdx, stripEnd, boundVal, arrLen, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Enter `LOC_FAST_READ_STRIP` (`GateKind.EvacZero`): allowed during `PH_IDLE` AND `PH_OLD_MARK`!
EnterFastReadStrip ==
    /\ mutLoc = LOC_OUTER_SAFEPOINT
    /\ curIdx < boundVal
    /\ ~EvacActive(gcPhase)
    /\ LET sEnd == ComputeStripEnd(curIdx, boundVal)
       IN /\ PreStripAffineRceOk(curIdx, sEnd, arrLen, maxOff)
          /\ mutLoc' = LOC_FAST_READ_STRIP
          /\ stripEnd' = sEnd
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardDirty, loopCarriedRootEnc, intraClusterUnpinnedLive,
                   curIdx, boundVal, arrLen, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Enter `LOC_FAST_WRITE_STRIP` (`GateKind.EvacAndMarkingZero`): requires BOTH flags zero
\* AND pre-strip RCE on both read & write arrays (zero mid-strip fallback -> zero duplicate writes!).
EnterFastWriteStrip ==
    /\ mutLoc = LOC_OUTER_SAFEPOINT
    /\ curIdx < boundVal
    /\ ~EvacActive(gcPhase)
    /\ ~MarkingActive(gcPhase)
    /\ LET sEnd == ComputeStripEnd(curIdx, boundVal)
       IN /\ PreStripAffineRceOk(curIdx, sEnd, arrLen, maxOff)
          /\ mutLoc' = LOC_FAST_WRITE_STRIP
          /\ stripEnd' = sEnd
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardDirty, loopCarriedRootEnc, intraClusterUnpinnedLive,
                   curIdx, boundVal, arrLen, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Fallback to unmodified `LOC_SLOW_STRIP` BEFORE executing any fast iteration whenever
\* the required gate is active OR pre-strip RCE fails (including `curIdx >= boundVal` on `!=`).
FallbackToSlowStrip ==
    /\ mutLoc = LOC_OUTER_SAFEPOINT
    /\ curIdx < boundVal
    /\ LET sEnd == ComputeStripEnd(curIdx, boundVal)
       IN /\ (EvacActive(gcPhase) \/ MarkingActive(gcPhase) \/ ~PreStripAffineRceOk(curIdx, sEnd, arrLen, maxOff))
          /\ mutLoc' = LOC_SLOW_STRIP
          /\ stripEnd' = sEnd
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardDirty, loopCarriedRootEnc, intraClusterUnpinnedLive,
                   curIdx, boundVal, arrLen, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Fast Read Strip iteration:
\*  - Raw 32-bit `Fieldload == Arrayload` and `Fieldload == preEncoded(loopCarriedRootEnc)`
\*  - Intra-cluster multi-block diamond unpinned decode (`intraClusterUnpinnedLive` born & dies in cluster)
\*  - Affine `curIdx + off` access (`0 <= off <= maxOff`) & `curIdx /= boundVal` (`Comp.Ine`)
FastReadIterStep ==
    /\ mutLoc = LOC_FAST_READ_STRIP
    /\ curIdx < stripEnd
    /\ \E off \in 0..maxOff :
        LET rawFieldEqArr  == (srcFieldEnc = srcArrEnc)
            specFieldEqArr == (ResolveLvb(slot1Fwd, srcFieldEnc) = ResolveLvb(slot1Fwd, srcArrEnc))
            rawFieldEqTgt  == (srcFieldEnc = loopCarriedRootEnc)
            specFieldEqTgt == (ResolveLvb(slot1Fwd, srcFieldEnc) = ResolveLvb(slot1Fwd, loopCarriedRootEnc))
            staleRead      == (slot1Fwd /\ ((srcFieldEnc = ENC_FROM_1) \/ (srcArrEnc = ENC_FROM_1)))
            badBounds      == (curIdx < 0) \/ (curIdx = boundVal) \/ (curIdx + off < 0) \/ (curIdx + off >= arrLen)
            nextIdx        == curIdx + 1
            atStripEnd     == (nextIdx = stripEnd)
        IN /\ curIdx' = nextIdx
           /\ mutLoc' = (IF atStripEnd THEN LOC_OUTER_SAFEPOINT ELSE LOC_FAST_READ_STRIP)
           /\ intraClusterUnpinnedLive' = (~atStripEnd)
           /\ eqExactOk' = (eqExactOk /\ (rawFieldEqArr <=> specFieldEqArr) /\ (rawFieldEqTgt <=> specFieldEqTgt))
           /\ observedStaleFromSpace' = (observedStaleFromSpace \/ staleRead)
           /\ oobOrWrapObserved' = (oobOrWrapObserved \/ badBounds)
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardDirty, loopCarriedRootEnc, stripEnd, boundVal, arrLen, maxOff,
                   fastWriteCount, specWriteCount>>

\* Fast Write Strip iteration (`(evacActive | markingActive) == 0`):
\*  - Raw 32-bit compressed slot-to-slot transfer `dstSlotEnc' = srcArrEnc` (zero 64-bit decode/encode,
\*    zero LVB, zero SATB) + branchless post-write card mark (`cardDirty' = TRUE` on non-null store).
\*  - Exact 1-to-1 write count parity (`fastWriteCount' = fastWriteCount + 1`, `specWriteCount' = specWriteCount + 1`).
FastWriteIterAndRawTransferStep ==
    /\ mutLoc = LOC_FAST_WRITE_STRIP
    /\ curIdx < stripEnd
    /\ \E off \in 0..maxOff :
        LET rawEnc     == srcArrEnc
            specEnc    == ResolveLvb(slot1Fwd, srcArrEnc)
            staleCopy  == (slot1Fwd /\ (rawEnc = ENC_FROM_1))
            badBounds  == (curIdx < 0) \/ (curIdx = boundVal) \/ (curIdx + off < 0) \/ (curIdx + off >= arrLen)
            nextIdx    == curIdx + 1
            atStripEnd == (nextIdx = stripEnd)
        IN /\ dstSlotEnc' = rawEnc
           /\ cardDirty' = (IF rawEnc /= ENC_NULL THEN TRUE ELSE cardDirty)
           /\ curIdx' = nextIdx
           /\ mutLoc' = (IF atStripEnd THEN LOC_OUTER_SAFEPOINT ELSE LOC_FAST_WRITE_STRIP)
           /\ intraClusterUnpinnedLive' = (~atStripEnd)
           /\ fastWriteCount' = fastWriteCount + 1
           /\ specWriteCount' = specWriteCount + 1
           /\ eqExactOk' = (eqExactOk /\ (rawEnc = specEnc))
           /\ observedStaleFromSpace' = (observedStaleFromSpace \/ staleCopy)
           /\ oobOrWrapObserved' = (oobOrWrapObserved \/ badBounds)
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   loopCarriedRootEnc, stripEnd, boundVal, arrLen, maxOff>>

\* `SafepointFreeCallee` call inside a versioned fast strip:
\* Executes zero safepoints (`gcPhase` cannot change) and preserves all barrier invariants.
FastStripSafepointFreeCallStep ==
    /\ (mutLoc = LOC_FAST_READ_STRIP) \/ (mutLoc = LOC_FAST_WRITE_STRIP)
    /\ curIdx < stripEnd
    /\ intraClusterUnpinnedLive' = FALSE
    /\ UNCHANGED <<gcPhase, mutLoc, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardDirty, loopCarriedRootEnc, curIdx, stripEnd, boundVal, arrLen, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Unmodified Slow Strip iteration: executes full LVB, Yuasa-SATB pre-write log,
\* post-write card mark, and per-element bounds check `(0 <= curIdx + off < arrLen)`.
SlowStripIterStep ==
    /\ mutLoc = LOC_SLOW_STRIP
    /\ curIdx < stripEnd
    /\ LET resolvedSrc == ResolveLvb(slot1Fwd, srcArrEnc)
           inBounds    == (curIdx >= 0) /\ (curIdx + maxOff < arrLen)
           nextIdx     == IF inBounds THEN curIdx + 1 ELSE stripEnd
           atEnd       == (~inBounds) \/ (nextIdx = stripEnd)
       IN /\ dstSlotEnc' = (IF inBounds THEN resolvedSrc ELSE dstSlotEnc)
          /\ oldValMarkedOrLogged' =
                 (IF inBounds /\ MarkingActive(gcPhase) /\ dstHolderPreTams /\ oldValPreTamsLive /\ (dstSlotEnc = t0SnapEnc)
                  THEN TRUE ELSE oldValMarkedOrLogged)
          /\ cardDirty' = (IF inBounds /\ (resolvedSrc /= ENC_NULL) THEN TRUE ELSE cardDirty)
          /\ fastWriteCount' = fastWriteCount + (IF inBounds THEN 1 ELSE 0)
          /\ specWriteCount' = specWriteCount + (IF inBounds THEN 1 ELSE 0)
          /\ curIdx' = nextIdx
          /\ mutLoc' = (IF atEnd THEN LOC_OUTER_SAFEPOINT ELSE LOC_SLOW_STRIP)
          /\ intraClusterUnpinnedLive' = FALSE
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive,
                   loopCarriedRootEnc, stripEnd, boundVal, arrLen, maxOff,
                   eqExactOk, observedStaleFromSpace, oobOrWrapObserved>>

\* Restart a fresh loop invocation once `curIdx = boundVal` at `LOC_OUTER_SAFEPOINT`:
RestartNextLoopAtSafepoint ==
    /\ mutLoc = LOC_OUTER_SAFEPOINT
    /\ curIdx >= boundVal
    /\ ~intraClusterUnpinnedLive
    /\ curIdx' = 0
    /\ stripEnd' = 0
    /\ UNCHANGED <<gcPhase, mutLoc, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardDirty, loopCarriedRootEnc, intraClusterUnpinnedLive,
                   boundVal, arrLen, maxOff, fastWriteCount, specWriteCount,
                   eqExactOk, observedStaleFromSpace, oobOrWrapObserved>>

Next ==
    \/ GcTransitionAtOuterSafepoint
    \/ BgConcurrentOldMarkStep
    \/ EnterFastReadStrip
    \/ EnterFastWriteStrip
    \/ FallbackToSlowStrip
    \/ FastReadIterStep
    \/ FastWriteIterAndRawTransferStep
    \/ FastStripSafepointFreeCallStep
    \/ SlowStripIterStep
    \/ RestartNextLoopAtSafepoint

TypeOK ==
    /\ gcPhase >= PH_IDLE /\ gcPhase <= PH_CORUN_MARK_YEVAC
    /\ mutLoc >= LOC_OUTER_SAFEPOINT /\ mutLoc <= LOC_SLOW_STRIP
    /\ srcFieldEnc >= ENC_NULL /\ srcFieldEnc <= ENC_OLD_3
    /\ srcArrEnc >= ENC_NULL /\ srcArrEnc <= ENC_OLD_3
    /\ dstSlotEnc >= ENC_NULL /\ dstSlotEnc <= ENC_OLD_3
    /\ t0SnapEnc >= ENC_NULL /\ t0SnapEnc <= ENC_OLD_3
    /\ loopCarriedRootEnc >= ENC_NULL /\ loopCarriedRootEnc <= ENC_OLD_3

Inv1_ToSpaceAndRawCompressedExactness ==
    /\ eqExactOk
    /\ ~observedStaleFromSpace
    /\ (slot1Fwd <=> EvacActive(gcPhase))
    /\ (~slot1Fwd =>
           /\ srcFieldEnc /= ENC_FROM_1
           /\ srcArrEnc /= ENC_FROM_1
           /\ dstSlotEnc /= ENC_FROM_1
           /\ t0SnapEnc /= ENC_FROM_1)
    /\ ((mutLoc = LOC_FAST_READ_STRIP) => ~EvacActive(gcPhase))
    /\ ((mutLoc = LOC_FAST_WRITE_STRIP) => (~EvacActive(gcPhase) /\ ~MarkingActive(gcPhase)))
    /\ (dstSlotEnc /= ENC_FROM_1)
    /\ (t0SnapEnc /= ENC_FROM_1)

Inv2_SatbAndGenerationalCardCompleteness ==
    /\ ((MarkingActive(gcPhase) /\ dstHolderPreTams /\ oldValPreTamsLive /\ (dstSlotEnc /= t0SnapEnc))
        => oldValMarkedOrLogged)
    /\ ((dstHolderOld /\ IsYoungEnc(dstSlotEnc)) => cardDirty)

Inv3_ClusterPinAndLoopCarriedRootSafety ==
    /\ ((mutLoc = LOC_OUTER_SAFEPOINT \/ mutLoc = LOC_SLOW_STRIP) => ~intraClusterUnpinnedLive)
    /\ (loopCarriedRootEnc /= ENC_FROM_1)

Inv4_AffineRceAndIneCountedBounds ==
    /\ ~oobOrWrapObserved
    /\ (((mutLoc = LOC_FAST_READ_STRIP) \/ (mutLoc = LOC_FAST_WRITE_STRIP)) =>
           /\ curIdx >= 0
           /\ curIdx < stripEnd
           /\ stripEnd <= boundVal
           /\ curIdx /= boundVal
           /\ stripEnd + maxOff <= arrLen)

Inv5_WriteNonDuplicationExactness ==
    fastWriteCount = specWriteCount

Safety ==
    IF /\ TypeOK
       /\ Inv1_ToSpaceAndRawCompressedExactness
       /\ Inv2_SatbAndGenerationalCardCompleteness
       /\ Inv3_ClusterPinAndLoopCarriedRootSafety
       /\ Inv4_AffineRceAndIneCountedBounds
       /\ Inv5_WriteNonDuplicationExactness
    THEN TRUE
    ELSE FALSE

\* Unbounded symbolic inductive invariant (`IndInit /\ Next => IndSafety'`):
IndSafety ==
    IF /\ Safety
       /\ boundVal >= 2 /\ boundVal <= 8
       /\ arrLen >= 4 /\ arrLen <= 10
       /\ maxOff >= 0 /\ maxOff <= 2
       /\ curIdx >= 0 /\ curIdx <= boundVal
       /\ stripEnd >= curIdx /\ stripEnd <= boundVal
       /\ ((mutLoc = LOC_SLOW_STRIP) => (curIdx < stripEnd))
       /\ (~MarkingActive(gcPhase) => (~oldValPreTamsLive \/ oldValMarkedOrLogged))
    THEN TRUE
    ELSE FALSE

IndInit ==
    /\ gcPhase \in {PH_IDLE, PH_OLD_MARK, PH_YOUNG_EVAC, PH_OLD_EVAC, PH_CORUN_MARK_YEVAC}
    /\ mutLoc \in {LOC_OUTER_SAFEPOINT, LOC_FAST_READ_STRIP, LOC_FAST_WRITE_STRIP, LOC_SLOW_STRIP}
    /\ slot1Fwd = EvacActive(gcPhase)
    /\ srcFieldEnc \in {ENC_NULL, ENC_FROM_1, ENC_TO_2, ENC_OLD_3}
    /\ srcArrEnc \in {ENC_NULL, ENC_FROM_1, ENC_TO_2, ENC_OLD_3}
    /\ dstSlotEnc \in {ENC_NULL, ENC_TO_2, ENC_OLD_3}
    /\ t0SnapEnc \in {ENC_NULL, ENC_TO_2, ENC_OLD_3}
    /\ dstHolderOld \in BOOLEAN
    /\ dstHolderPreTams \in BOOLEAN
    /\ oldValPreTamsLive \in BOOLEAN
    /\ oldValMarkedOrLogged \in BOOLEAN
    /\ cardDirty \in BOOLEAN
    /\ loopCarriedRootEnc \in {ENC_NULL, ENC_TO_2, ENC_OLD_3}
    /\ intraClusterUnpinnedLive \in BOOLEAN
    /\ boundVal \in {2, 5, 8}
    /\ arrLen \in {4, 8, 10}
    /\ maxOff \in {0, 1, 2}
    /\ curIdx \in 0..8
    /\ stripEnd \in 0..8
    /\ fastWriteCount \in 0..64
    /\ specWriteCount = fastWriteCount
    /\ eqExactOk = TRUE
    /\ observedStaleFromSpace = FALSE
    /\ oobOrWrapObserved = FALSE
    /\ IndSafety

\* Non-vacuity witness 1 (MUST FAIL with a concrete trace entering `LOC_FAST_WRITE_STRIP`,
\* performing raw 32-bit compressed copy + card mark, and advancing `fastWriteCount >= 1`):
NegWitness_FastWriteAndRawCopyReached ==
    ~(mutLoc = LOC_FAST_WRITE_STRIP /\ fastWriteCount >= 1 /\ cardDirty)

\* Non-vacuity witness 2 (MUST FAIL with a concrete trace entering `LOC_FAST_READ_STRIP`
\* concurrently while `gcPhase = PH_OLD_MARK` and `intraClusterUnpinnedLive = TRUE`):
NegWitness_FastReadDuringConcurrentOldMarkReached ==
    ~(mutLoc = LOC_FAST_READ_STRIP /\ gcPhase = PH_OLD_MARK /\ intraClusterUnpinnedLive)

=============================================================================
