----------------------- MODULE HelixLoopVersioning -----------------------
(*
 * Formal TLA+ specification (Snowcat-typed for Apalache 0.63.0) of Helix GC's
 * Strip-Mined Barrier-Free & Write-Enabled Loop Versioning (`HelixLoopVersioning`),
 * covering Waves 1 & 2:
 *
 *   1. Dual-Flag Gate Selection:
 *      - `GateKind.EvacZero` (`evacActive == 0`) for read-only & primitive-write
 *        strips (concurrently co-running with background Old Phase-1 Mark!).
 *      - `GateKind.EvacAndMarkingZero` (`(evacActive | markingActive) == 0`) for
 *        reference-store strips (`Arraystore` / `Fieldstore`), eliding both LVB
 *        (`V2`) and Yuasa-SATB (`V3`) while preserving branchless `cardTableBias`
 *        post-write card marks (`V4`), plus `SafepointFreeCallee` calls.
 *   2. Generalized Raw 32-Bit Compressed Reference Operations & Dominated
 *      Hit-Branch Sunk Decode (`LOC_FAST_SUNK_HIT_DECODE`):
 *      - Direct 32-bit equality (`Comp.Ieq` / `Comp.Ine`) on `Op.Fieldload` and
 *        `Op.Arrayload` against pre-encoded targets, other fast loads, or `0`.
 *      - Lazy sunk 64-bit decode on the dominated hit/exit trampoline edge
 *        (`LOC_FAST_READ_STRIP -> LOC_FAST_SUNK_HIT_DECODE -> LOC_OUTER_SAFEPOINT`),
 *        performing zero 64-bit decode and zero `GCHelixPinRefReg` on miss
 *        iterations while pinning escaping hit results before any safepoint.
 *      - Direct 32-bit compressed slot-to-slot transfer (`enc -> enc`) without
 *        64-bit decode or re-encode under `(evacActive | markingActive) == 0`.
 *   3. Safepoint-Free Strip-Hoisted `cardTableBias` Across STW Double-Card-Table
 *      Swaps (`cardEpoch \in {0, 1}`, `hoistedCardEpoch`):
 *      - Pre-loads `hoistedCardEpoch := cardEpoch` once in `fastSetupL` and proves
 *        `hoistedCardEpoch = cardEpoch` throughout `LOC_FAST_WRITE_STRIP` so all
 *        post-write card marks hit the active card table (`Inv6`).
 *   4. Generalized Counted Strip-Mining (`loopStep \in {-1, 1, 2}`: ascending `+1`,
 *      strided `+2`, and descending `-1`, plus `curIdx > boundVal` entry cases) &
 *      64-Bit Widened Signed-Offset Interval RCE (`minOff \in {-1, 0}`, `maxOff`).
 *)
EXTENDS Integers

PH_IDLE             == 0
PH_OLD_MARK         == 1
PH_YOUNG_EVAC       == 2
PH_OLD_EVAC         == 3
PH_CORUN_MARK_YEVAC == 4

LOC_OUTER_SAFEPOINT      == 0
LOC_FAST_READ_STRIP      == 1
LOC_FAST_WRITE_STRIP     == 2
LOC_SLOW_STRIP           == 3
LOC_FAST_SUNK_HIT_DECODE == 4

ENC_NULL   == 0
ENC_FROM_1 == 1
ENC_TO_2   == 2
ENC_OLD_3  == 3

STRIP_ITERS == 4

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

\* @type: (Int, Bool, Bool) => Bool;
ActiveCardDirty(ep, d0, d1) ==
    IF ep = 0 THEN d0 ELSE d1

\* Ascending strip end `min(curIdx + STRIP_ITERS * step, boundVal)` (`step >= 1`, `curIdx < boundVal`):
\* @type: (Int, Int, Int) => Int;
ComputeAscStripEnd(idx, bnd, stp) ==
    IF idx + (STRIP_ITERS * stp) <= bnd THEN idx + (STRIP_ITERS * stp) ELSE bnd

\* Descending strip floor `max(curIdx - STRIP_ITERS, boundVal)` (`step = -1`, `curIdx > boundVal`):
\* @type: (Int, Int) => Int;
ComputeDescStripFloor(idx, bnd) ==
    IF idx - STRIP_ITERS >= bnd THEN idx - STRIP_ITERS ELSE bnd

\* Universal 64-bit widened signed-offset interval pre-strip RCE predicate:
\*   - Ascending (`stp >= 1`): active `i \in [idx, sBound - 1]` -> `idx + minO >= 0 /\ sBound - 1 + maxO < aLen`
\*   - Descending (`stp = -1`): active `i \in [sBound + 1, idx]` -> `sBound + 1 + minO >= 0 /\ idx + maxO < aLen`
\* @type: (Int, Int, Int, Int, Int, Int) => Bool;
PreStripIntervalRceOk(stp, idx, sBound, aLen, minO, maxO) ==
    IF stp > 0 THEN
        /\ idx < sBound
        /\ idx + minO >= 0
        /\ sBound + maxO <= aLen
    ELSE
        /\ idx > sBound
        /\ (sBound + 1) + minO >= 0
        /\ idx + maxO < aLen

\* Whether the counted loop still has remaining iterations in its active direction:
\* @type: (Int, Int, Int) => Bool;
HasCountedRemaining(stp, idx, bnd) ==
    IF stp > 0 THEN (idx < bnd) ELSE (idx > bnd)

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
    \* @type: Int;
    cardEpoch,
    \* @type: Int;
    hoistedCardEpoch,
    \* @type: Bool;
    cardDirty0,
    \* @type: Bool;
    cardDirty1,
    \* @type: Int;
    loopCarriedRootEnc,
    \* @type: Bool;
    intraClusterUnpinnedLive,
    \* @type: Int;
    pendingSunkRawEnc,
    \* @type: Int;
    sunkDecodedEnc,
    \* @type: Int;
    loopStep,
    \* @type: Int;
    curIdx,
    \* @type: Int;
    stripBound,
    \* @type: Int;
    boundVal,
    \* @type: Int;
    arrLen,
    \* @type: Int;
    minOff,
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
    cardEpoch, hoistedCardEpoch, cardDirty0, cardDirty1,
    loopCarriedRootEnc, intraClusterUnpinnedLive, pendingSunkRawEnc, sunkDecodedEnc,
    loopStep, curIdx, stripBound, boundVal, arrLen, minOff, maxOff,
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
    /\ cardEpoch = 0
    /\ hoistedCardEpoch = 0
    /\ cardDirty0 = FALSE
    /\ cardDirty1 = FALSE
    /\ loopCarriedRootEnc = ENC_TO_2
    /\ intraClusterUnpinnedLive = FALSE
    /\ pendingSunkRawEnc = ENC_NULL
    /\ sunkDecodedEnc = ENC_NULL
    /\ loopStep \in {-1, 1, 2}
    /\ boundVal \in {1, 5, 8}
    /\ curIdx \in {0, 1, 6, 9}
    /\ stripBound = curIdx
    /\ arrLen \in {4, 8, 10}
    /\ minOff \in {-1, 0}
    /\ maxOff \in {0, 1, 2}
    /\ fastWriteCount = 0
    /\ specWriteCount = 0
    /\ eqExactOk = TRUE
    /\ observedStaleFromSpace = FALSE
    /\ oobOrWrapObserved = FALSE

\* At the outer/strip-refill STW safepoint, GC can transition to any of the 5 phases
\* AND optionally swap the double card table (`nextEpoch \in {0, 1}`, mirroring
\* `helixPublishActiveCardTableSTW`). Conservative root scanning heals pinned
\* 64-bit registers (`loopCarriedRootEnc` and `sunkDecodedEnc`), while `YOUNG_ONLY`
\* retention preserves dirty status on the newly active card table whenever an
\* Old->Young reference remains in `dstSlotEnc'`.
GcTransitionAtOuterSafepoint ==
    /\ mutLoc = LOC_OUTER_SAFEPOINT
    /\ ~intraClusterUnpinnedLive
    /\ \E nextPh \in {PH_IDLE, PH_OLD_MARK, PH_YOUNG_EVAC, PH_OLD_EVAC, PH_CORUN_MARK_YEVAC} :
       \E nextEpoch \in {0, 1} :
        LET nextFwd     == EvacActive(nextPh)
            healSlot(e) == IF e = ENC_FROM_1 THEN ENC_TO_2 ELSE e
            armSlot(e)  == IF nextFwd /\ (e = ENC_TO_2) THEN ENC_FROM_1 ELSE healSlot(e)
            healedDst   == healSlot(dstSlotEnc)
            healedT0    == healSlot(t0SnapEnc)
            freshMark   == (~MarkingActive(gcPhase)) /\ MarkingActive(nextPh)
            stillMark   == MarkingActive(gcPhase) /\ MarkingActive(nextPh)
            needsCard   == dstHolderOld /\ IsYoungEnc(healedDst)
            prevActiveD == ActiveCardDirty(cardEpoch, cardDirty0, cardDirty1)
            nextActiveD == IF needsCard THEN prevActiveD ELSE FALSE
        IN /\ gcPhase' = nextPh
           /\ slot1Fwd' = nextFwd
           /\ srcFieldEnc' = armSlot(srcFieldEnc)
           /\ srcArrEnc' = armSlot(srcArrEnc)
           /\ dstSlotEnc' = healedDst
           /\ t0SnapEnc' = (IF freshMark THEN healedDst ELSE healedT0)
           /\ loopCarriedRootEnc' = ResolveLvb(nextFwd, healSlot(loopCarriedRootEnc))
           /\ sunkDecodedEnc' = ResolveLvb(nextFwd, healSlot(sunkDecodedEnc))
           /\ oldValPreTamsLive' =
                  (IF freshMark THEN (healedDst /= ENC_NULL)
                   ELSE IF stillMark THEN oldValPreTamsLive
                   ELSE FALSE)
           /\ oldValMarkedOrLogged' =
                  (IF freshMark THEN (healedDst = ENC_NULL)
                   ELSE IF stillMark THEN oldValMarkedOrLogged
                   ELSE TRUE)
           /\ cardEpoch' = nextEpoch
           /\ cardDirty0' = (IF nextEpoch = 0 THEN nextActiveD ELSE FALSE)
           /\ cardDirty1' = (IF nextEpoch = 1 THEN nextActiveD ELSE FALSE)
    /\ UNCHANGED <<mutLoc, dstHolderOld, dstHolderPreTams, hoistedCardEpoch,
                   intraClusterUnpinnedLive, pendingSunkRawEnc,
                   loopStep, curIdx, stripBound, boundVal, arrLen, minOff, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Background concurrent Old Mark worker marks pre-TAMS live objects concurrently
\* while mutator executes inside `LOC_FAST_READ_STRIP`, `LOC_FAST_SUNK_HIT_DECODE`,
\* `LOC_SLOW_STRIP`, or `LOC_OUTER_SAFEPOINT`!
BgConcurrentOldMarkStep ==
    /\ MarkingActive(gcPhase)
    /\ oldValMarkedOrLogged' = TRUE
    /\ UNCHANGED <<gcPhase, mutLoc, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive,
                   cardEpoch, hoistedCardEpoch, cardDirty0, cardDirty1,
                   loopCarriedRootEnc, intraClusterUnpinnedLive, pendingSunkRawEnc, sunkDecodedEnc,
                   loopStep, curIdx, stripBound, boundVal, arrLen, minOff, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Enter `LOC_FAST_READ_STRIP` (`GateKind.EvacZero`): allowed during `PH_IDLE` AND `PH_OLD_MARK`,
\* across ascending `+1`, strided `+2`, and descending `-1` loops when 64-bit interval RCE holds!
EnterFastReadStrip ==
    /\ mutLoc = LOC_OUTER_SAFEPOINT
    /\ HasCountedRemaining(loopStep, curIdx, boundVal)
    /\ ~EvacActive(gcPhase)
    /\ LET sBnd == IF loopStep > 0
                   THEN ComputeAscStripEnd(curIdx, boundVal, loopStep)
                   ELSE ComputeDescStripFloor(curIdx, boundVal)
       IN /\ PreStripIntervalRceOk(loopStep, curIdx, sBnd, arrLen, minOff, maxOff)
          /\ mutLoc' = LOC_FAST_READ_STRIP
          /\ stripBound' = sBnd
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardEpoch, hoistedCardEpoch, cardDirty0, cardDirty1,
                   loopCarriedRootEnc, intraClusterUnpinnedLive, pendingSunkRawEnc, sunkDecodedEnc,
                   loopStep, curIdx, boundVal, arrLen, minOff, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Enter `LOC_FAST_WRITE_STRIP` (`GateKind.EvacAndMarkingZero`): requires BOTH flags zero,
\* pre-strip interval RCE, AND pre-loads `hoistedCardEpoch' = cardEpoch` once in `fastSetupL`!
EnterFastWriteStrip ==
    /\ mutLoc = LOC_OUTER_SAFEPOINT
    /\ HasCountedRemaining(loopStep, curIdx, boundVal)
    /\ ~EvacActive(gcPhase)
    /\ ~MarkingActive(gcPhase)
    /\ LET sBnd == IF loopStep > 0
                   THEN ComputeAscStripEnd(curIdx, boundVal, loopStep)
                   ELSE ComputeDescStripFloor(curIdx, boundVal)
       IN /\ PreStripIntervalRceOk(loopStep, curIdx, sBnd, arrLen, minOff, maxOff)
          /\ mutLoc' = LOC_FAST_WRITE_STRIP
          /\ stripBound' = sBnd
          /\ hoistedCardEpoch' = cardEpoch
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardEpoch, cardDirty0, cardDirty1,
                   loopCarriedRootEnc, intraClusterUnpinnedLive, pendingSunkRawEnc, sunkDecodedEnc,
                   loopStep, curIdx, boundVal, arrLen, minOff, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Fallback to unmodified `LOC_SLOW_STRIP` BEFORE executing any fast iteration whenever
\* the required gate is active, pre-strip RCE fails, OR an `!=` ascending loop is entered
\* with `curIdx > boundVal` (non-terminating/wrapping slow-loop direction mismatch).
FallbackToSlowStrip ==
    /\ mutLoc = LOC_OUTER_SAFEPOINT
    /\ (IF HasCountedRemaining(loopStep, curIdx, boundVal) THEN
            LET sBnd == IF loopStep > 0
                        THEN ComputeAscStripEnd(curIdx, boundVal, loopStep)
                        ELSE ComputeDescStripFloor(curIdx, boundVal)
            IN /\ (EvacActive(gcPhase) \/ MarkingActive(gcPhase)
                   \/ ~PreStripIntervalRceOk(loopStep, curIdx, sBnd, arrLen, minOff, maxOff))
               /\ mutLoc' = LOC_SLOW_STRIP
               /\ stripBound' = sBnd
        ELSE
            \* Models `!=` loop entered on the opposite side of `boundVal` (e.g. `curIdx > boundVal`
            \* with `loopStep = 1`): routes directly to `LOC_SLOW_STRIP` without entering fast strip!
            /\ curIdx /= boundVal
            /\ loopStep = 1
            /\ mutLoc' = LOC_SLOW_STRIP
            /\ stripBound' = curIdx)
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardEpoch, hoistedCardEpoch, cardDirty0, cardDirty1,
                   loopCarriedRootEnc, intraClusterUnpinnedLive, pendingSunkRawEnc, sunkDecodedEnc,
                   loopStep, curIdx, boundVal, arrLen, minOff, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Fast Read Strip MISS iteration (zero 64-bit decode, zero `GCHelixPinRefReg` on miss!):
FastReadIterStep ==
    /\ mutLoc = LOC_FAST_READ_STRIP
    /\ HasCountedRemaining(loopStep, curIdx, stripBound)
    /\ \E off \in minOff..maxOff :
        LET rawFieldEqArr  == (srcFieldEnc = srcArrEnc)
            specFieldEqArr == (ResolveLvb(slot1Fwd, srcFieldEnc) = ResolveLvb(slot1Fwd, srcArrEnc))
            rawFieldEqTgt  == (srcFieldEnc = loopCarriedRootEnc)
            specFieldEqTgt == (ResolveLvb(slot1Fwd, srcFieldEnc) = ResolveLvb(slot1Fwd, loopCarriedRootEnc))
            staleRead      == (slot1Fwd /\ ((srcFieldEnc = ENC_FROM_1) \/ (srcArrEnc = ENC_FROM_1)))
            badBounds      == (curIdx = boundVal) \/ (curIdx + off < 0) \/ (curIdx + off >= arrLen)
            nextIdx        == curIdx + loopStep
            atStripEnd     == ~HasCountedRemaining(loopStep, nextIdx, stripBound)
        IN /\ curIdx' = nextIdx
           /\ mutLoc' = (IF atStripEnd THEN LOC_OUTER_SAFEPOINT ELSE LOC_FAST_READ_STRIP)
           /\ intraClusterUnpinnedLive' = (~atStripEnd)
           /\ eqExactOk' = (eqExactOk /\ (rawFieldEqArr <=> specFieldEqArr) /\ (rawFieldEqTgt <=> specFieldEqTgt))
           /\ observedStaleFromSpace' = (observedStaleFromSpace \/ staleRead)
           /\ oobOrWrapObserved' = (oobOrWrapObserved \/ badBounds)
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardEpoch, hoistedCardEpoch, cardDirty0, cardDirty1,
                   loopCarriedRootEnc, pendingSunkRawEnc, sunkDecodedEnc,
                   loopStep, stripBound, boundVal, arrLen, minOff, maxOff,
                   fastWriteCount, specWriteCount>>

\* Wave-2 Pillar 1: Dominated Hit-Branch Sunk Compressed Decode Trampoline Entry.
\* When raw 32-bit comparison hits (`srcArrEnc = loopCarriedRootEnc` or `srcArrEnc /= ENC_NULL`),
\* control branches along a safepoint-free edge to `LOC_FAST_SUNK_HIT_DECODE` carrying raw `srcArrEnc`.
FastReadBranchToSunkHitStep ==
    /\ mutLoc = LOC_FAST_READ_STRIP
    /\ HasCountedRemaining(loopStep, curIdx, stripBound)
    /\ (srcArrEnc = loopCarriedRootEnc \/ srcArrEnc /= ENC_NULL)
    /\ \E off \in minOff..maxOff :
        LET badBounds == (curIdx = boundVal) \/ (curIdx + off < 0) \/ (curIdx + off >= arrLen)
        IN /\ mutLoc' = LOC_FAST_SUNK_HIT_DECODE
           /\ pendingSunkRawEnc' = srcArrEnc
           /\ intraClusterUnpinnedLive' = TRUE
           /\ oobOrWrapObserved' = (oobOrWrapObserved \/ badBounds)
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardEpoch, hoistedCardEpoch, cardDirty0, cardDirty1,
                   loopCarriedRootEnc, sunkDecodedEnc,
                   loopStep, curIdx, stripBound, boundVal, arrLen, minOff, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk, observedStaleFromSpace>>

\* Wave-2 Pillar 1: Sunk Hit Trampoline materializes 64-bit decoded reference from
\* `pendingSunkRawEnc` (`needsPin = true` when escaping to loop exit) and exits cleanly
\* to `LOC_OUTER_SAFEPOINT` with `intraClusterUnpinnedLive' = FALSE`.
SunkHitDecodeAndExitStep ==
    /\ mutLoc = LOC_FAST_SUNK_HIT_DECODE
    /\ LET decoded    == pendingSunkRawEnc
           specDecode == ResolveLvb(slot1Fwd, pendingSunkRawEnc)
           staleHit   == (slot1Fwd /\ (decoded = ENC_FROM_1))
       IN /\ sunkDecodedEnc' = decoded
          /\ pendingSunkRawEnc' = ENC_NULL
          /\ intraClusterUnpinnedLive' = FALSE
          /\ mutLoc' = LOC_OUTER_SAFEPOINT
          /\ curIdx' = boundVal
          /\ stripBound' = boundVal
          /\ eqExactOk' = (eqExactOk /\ (decoded = specDecode))
          /\ observedStaleFromSpace' = (observedStaleFromSpace \/ staleHit)
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardEpoch, hoistedCardEpoch, cardDirty0, cardDirty1,
                   loopCarriedRootEnc, loopStep, boundVal, arrLen, minOff, maxOff,
                   fastWriteCount, specWriteCount, oobOrWrapObserved>>

\* Fast Write Strip iteration (`(evacActive | markingActive) == 0`):
\*  - Raw 32-bit compressed slot-to-slot transfer `dstSlotEnc' = srcArrEnc`
\*  - Marks the card table selected by strip-hoisted `hoistedCardEpoch` (Wave-2 Pillar 2!)
\*  - Exact 1-to-1 write count parity (`fastWriteCount' = fastWriteCount + 1`, `specWriteCount' = specWriteCount + 1`).
FastWriteIterAndRawTransferStep ==
    /\ mutLoc = LOC_FAST_WRITE_STRIP
    /\ HasCountedRemaining(loopStep, curIdx, stripBound)
    /\ \E off \in minOff..maxOff :
        LET rawEnc     == srcArrEnc
            specEnc    == ResolveLvb(slot1Fwd, srcArrEnc)
            staleCopy  == (slot1Fwd /\ (rawEnc = ENC_FROM_1))
            badBounds  == (curIdx = boundVal) \/ (curIdx + off < 0) \/ (curIdx + off >= arrLen)
            nextIdx    == curIdx + loopStep
            atStripEnd == ~HasCountedRemaining(loopStep, nextIdx, stripBound)
            markDirty  == (rawEnc /= ENC_NULL)
        IN /\ dstSlotEnc' = rawEnc
           /\ cardDirty0' = (IF markDirty /\ (hoistedCardEpoch = 0) THEN TRUE ELSE cardDirty0)
           /\ cardDirty1' = (IF markDirty /\ (hoistedCardEpoch = 1) THEN TRUE ELSE cardDirty1)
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
                   cardEpoch, hoistedCardEpoch, loopCarriedRootEnc,
                   pendingSunkRawEnc, sunkDecodedEnc,
                   loopStep, stripBound, boundVal, arrLen, minOff, maxOff>>

\* `SafepointFreeCallee` call inside a versioned fast strip:
\* Executes zero safepoints (`gcPhase` and `cardEpoch` cannot change) and preserves all barrier invariants.
FastStripSafepointFreeCallStep ==
    /\ (mutLoc = LOC_FAST_READ_STRIP) \/ (mutLoc = LOC_FAST_WRITE_STRIP)
    /\ HasCountedRemaining(loopStep, curIdx, stripBound)
    /\ intraClusterUnpinnedLive' = FALSE
    /\ UNCHANGED <<gcPhase, mutLoc, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardEpoch, hoistedCardEpoch, cardDirty0, cardDirty1,
                   loopCarriedRootEnc, pendingSunkRawEnc, sunkDecodedEnc,
                   loopStep, curIdx, stripBound, boundVal, arrLen, minOff, maxOff,
                   fastWriteCount, specWriteCount, eqExactOk,
                   observedStaleFromSpace, oobOrWrapObserved>>

\* Unmodified Slow Strip iteration: executes full LVB, Yuasa-SATB pre-write log,
\* active `cardEpoch` post-write card mark, and per-element bounds check.
SlowStripIterStep ==
    /\ mutLoc = LOC_SLOW_STRIP
    /\ LET hasRem      == HasCountedRemaining(loopStep, curIdx, stripBound)
           resolvedSrc == ResolveLvb(slot1Fwd, srcArrEnc)
           inBounds    == hasRem /\ (curIdx + minOff >= 0) /\ (curIdx + maxOff < arrLen)
           nextIdx     == IF inBounds THEN curIdx + loopStep ELSE boundVal
           atEnd       == (~inBounds) \/ (~HasCountedRemaining(loopStep, nextIdx, stripBound))
           markDirty   == inBounds /\ (resolvedSrc /= ENC_NULL)
       IN /\ dstSlotEnc' = (IF inBounds THEN resolvedSrc ELSE dstSlotEnc)
          /\ oldValMarkedOrLogged' =
                 (IF inBounds /\ MarkingActive(gcPhase) /\ dstHolderPreTams /\ oldValPreTamsLive /\ (dstSlotEnc = t0SnapEnc)
                  THEN TRUE ELSE oldValMarkedOrLogged)
          /\ cardDirty0' = (IF markDirty /\ (cardEpoch = 0) THEN TRUE ELSE cardDirty0)
          /\ cardDirty1' = (IF markDirty /\ (cardEpoch = 1) THEN TRUE ELSE cardDirty1)
          /\ fastWriteCount' = fastWriteCount + (IF inBounds THEN 1 ELSE 0)
          /\ specWriteCount' = specWriteCount + (IF inBounds THEN 1 ELSE 0)
          /\ curIdx' = nextIdx
          /\ stripBound' = (IF atEnd THEN nextIdx ELSE stripBound)
          /\ mutLoc' = (IF atEnd THEN LOC_OUTER_SAFEPOINT ELSE LOC_SLOW_STRIP)
          /\ intraClusterUnpinnedLive' = FALSE
    /\ UNCHANGED <<gcPhase, slot1Fwd, srcFieldEnc, srcArrEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive,
                   cardEpoch, hoistedCardEpoch, loopCarriedRootEnc,
                   pendingSunkRawEnc, sunkDecodedEnc,
                   loopStep, boundVal, arrLen, minOff, maxOff,
                   eqExactOk, observedStaleFromSpace, oobOrWrapObserved>>

\* Restart a fresh loop invocation once no remaining iterations exist at `LOC_OUTER_SAFEPOINT`:
RestartNextLoopAtSafepoint ==
    /\ mutLoc = LOC_OUTER_SAFEPOINT
    /\ ~HasCountedRemaining(loopStep, curIdx, boundVal)
    /\ ~intraClusterUnpinnedLive
    /\ \E nextIdx \in {0, 9} :
        /\ curIdx' = nextIdx
        /\ stripBound' = nextIdx
    /\ UNCHANGED <<gcPhase, mutLoc, slot1Fwd, srcFieldEnc, srcArrEnc, dstSlotEnc, t0SnapEnc,
                   dstHolderOld, dstHolderPreTams, oldValPreTamsLive, oldValMarkedOrLogged,
                   cardEpoch, hoistedCardEpoch, cardDirty0, cardDirty1,
                   loopCarriedRootEnc, intraClusterUnpinnedLive, pendingSunkRawEnc, sunkDecodedEnc,
                   loopStep, boundVal, arrLen, minOff, maxOff, fastWriteCount, specWriteCount,
                   eqExactOk, observedStaleFromSpace, oobOrWrapObserved>>

Next ==
    \/ GcTransitionAtOuterSafepoint
    \/ BgConcurrentOldMarkStep
    \/ EnterFastReadStrip
    \/ EnterFastWriteStrip
    \/ FallbackToSlowStrip
    \/ FastReadIterStep
    \/ FastReadBranchToSunkHitStep
    \/ SunkHitDecodeAndExitStep
    \/ FastWriteIterAndRawTransferStep
    \/ FastStripSafepointFreeCallStep
    \/ SlowStripIterStep
    \/ RestartNextLoopAtSafepoint

TypeOK ==
    /\ gcPhase >= PH_IDLE /\ gcPhase <= PH_CORUN_MARK_YEVAC
    /\ mutLoc >= LOC_OUTER_SAFEPOINT /\ mutLoc <= LOC_FAST_SUNK_HIT_DECODE
    /\ srcFieldEnc >= ENC_NULL /\ srcFieldEnc <= ENC_OLD_3
    /\ srcArrEnc >= ENC_NULL /\ srcArrEnc <= ENC_OLD_3
    /\ dstSlotEnc >= ENC_NULL /\ dstSlotEnc <= ENC_OLD_3
    /\ t0SnapEnc >= ENC_NULL /\ t0SnapEnc <= ENC_OLD_3
    /\ loopCarriedRootEnc >= ENC_NULL /\ loopCarriedRootEnc <= ENC_OLD_3
    /\ pendingSunkRawEnc >= ENC_NULL /\ pendingSunkRawEnc <= ENC_OLD_3
    /\ sunkDecodedEnc >= ENC_NULL /\ sunkDecodedEnc <= ENC_OLD_3
    /\ cardEpoch \in {0, 1}
    /\ hoistedCardEpoch \in {0, 1}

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
    /\ ((dstHolderOld /\ IsYoungEnc(dstSlotEnc))
        => ActiveCardDirty(cardEpoch, cardDirty0, cardDirty1))

Inv3_ClusterPinAndLoopCarriedRootSafety ==
    /\ ((mutLoc = LOC_OUTER_SAFEPOINT \/ mutLoc = LOC_SLOW_STRIP) => ~intraClusterUnpinnedLive)
    /\ (loopCarriedRootEnc /= ENC_FROM_1)

Inv4_GeneralizedCountedAndSignedIntervalRceBounds ==
    /\ ~oobOrWrapObserved
    /\ (((mutLoc = LOC_FAST_READ_STRIP) \/ (mutLoc = LOC_FAST_WRITE_STRIP)) =>
           /\ HasCountedRemaining(loopStep, curIdx, stripBound)
           /\ curIdx /= boundVal
           /\ PreStripIntervalRceOk(loopStep, curIdx, stripBound, arrLen, minOff, maxOff)
           /\ (IF loopStep > 0 THEN stripBound <= boundVal ELSE stripBound >= boundVal))

Inv5_WriteNonDuplicationExactness ==
    fastWriteCount = specWriteCount

Inv6_HoistedCardTableEpochExact ==
    (mutLoc = LOC_FAST_WRITE_STRIP) => (hoistedCardEpoch = cardEpoch)

Inv7_SunkDecodeDominanceAndToSpace ==
    /\ (sunkDecodedEnc /= ENC_FROM_1)
    /\ ((mutLoc = LOC_FAST_SUNK_HIT_DECODE) =>
           /\ ~EvacActive(gcPhase)
           /\ pendingSunkRawEnc /= ENC_FROM_1
           /\ pendingSunkRawEnc = ResolveLvb(slot1Fwd, pendingSunkRawEnc))

Safety ==
    IF /\ TypeOK
       /\ Inv1_ToSpaceAndRawCompressedExactness
       /\ Inv2_SatbAndGenerationalCardCompleteness
       /\ Inv3_ClusterPinAndLoopCarriedRootSafety
       /\ Inv4_GeneralizedCountedAndSignedIntervalRceBounds
       /\ Inv5_WriteNonDuplicationExactness
       /\ Inv6_HoistedCardTableEpochExact
       /\ Inv7_SunkDecodeDominanceAndToSpace
    THEN TRUE
    ELSE FALSE

\* Unbounded symbolic inductive invariant (`IndInit /\ Next => IndSafety'`):
IndSafety ==
    IF /\ Safety
       /\ loopStep \in {-1, 1, 2}
       /\ boundVal >= 1 /\ boundVal <= 8
       /\ arrLen >= 4 /\ arrLen <= 10
       /\ minOff >= -1 /\ minOff <= 0
       /\ maxOff >= 0 /\ maxOff <= 2
       /\ curIdx >= 0 /\ curIdx <= 16
       /\ stripBound >= 0 /\ stripBound <= 16
       /\ ((mutLoc = LOC_FAST_SUNK_HIT_DECODE) => intraClusterUnpinnedLive)
       /\ (~MarkingActive(gcPhase) => (~oldValPreTamsLive \/ oldValMarkedOrLogged))
    THEN TRUE
    ELSE FALSE

IndInit ==
    /\ gcPhase \in {PH_IDLE, PH_OLD_MARK, PH_YOUNG_EVAC, PH_OLD_EVAC, PH_CORUN_MARK_YEVAC}
    /\ mutLoc \in {LOC_OUTER_SAFEPOINT, LOC_FAST_READ_STRIP, LOC_FAST_WRITE_STRIP, LOC_SLOW_STRIP, LOC_FAST_SUNK_HIT_DECODE}
    /\ slot1Fwd = EvacActive(gcPhase)
    /\ srcFieldEnc \in {ENC_NULL, ENC_FROM_1, ENC_TO_2, ENC_OLD_3}
    /\ srcArrEnc \in {ENC_NULL, ENC_FROM_1, ENC_TO_2, ENC_OLD_3}
    /\ dstSlotEnc \in {ENC_NULL, ENC_TO_2, ENC_OLD_3}
    /\ t0SnapEnc \in {ENC_NULL, ENC_TO_2, ENC_OLD_3}
    /\ dstHolderOld \in BOOLEAN
    /\ dstHolderPreTams \in BOOLEAN
    /\ oldValPreTamsLive \in BOOLEAN
    /\ oldValMarkedOrLogged \in BOOLEAN
    /\ cardEpoch \in {0, 1}
    /\ hoistedCardEpoch \in {0, 1}
    /\ cardDirty0 \in BOOLEAN
    /\ cardDirty1 \in BOOLEAN
    /\ loopCarriedRootEnc \in {ENC_NULL, ENC_TO_2, ENC_OLD_3}
    /\ intraClusterUnpinnedLive \in BOOLEAN
    /\ pendingSunkRawEnc \in {ENC_NULL, ENC_FROM_1, ENC_TO_2, ENC_OLD_3}
    /\ sunkDecodedEnc \in {ENC_NULL, ENC_TO_2, ENC_OLD_3}
    /\ loopStep \in {-1, 1, 2}
    /\ boundVal \in {1, 5, 8}
    /\ arrLen \in {4, 8, 10}
    /\ minOff \in {-1, 0}
    /\ maxOff \in {0, 1, 2}
    /\ curIdx \in 0..16
    /\ stripBound \in 0..16
    /\ fastWriteCount \in 0..64
    /\ specWriteCount = fastWriteCount
    /\ eqExactOk = TRUE
    /\ observedStaleFromSpace = FALSE
    /\ oobOrWrapObserved = FALSE
    /\ IndSafety

\* Non-vacuity witness 1 (MUST FAIL with a concrete trace swapping `cardEpoch = 1` at STW,
\* entering `LOC_FAST_WRITE_STRIP` with `hoistedCardEpoch = 1`, marking `cardDirty1`, and writing):
NegWitness_FastWriteAndRawCopyReached ==
    ~(mutLoc = LOC_FAST_WRITE_STRIP /\ hoistedCardEpoch = 1 /\ cardDirty1 /\ fastWriteCount >= 1)

\* Non-vacuity witness 2 (MUST FAIL with a concrete trace entering `LOC_FAST_READ_STRIP`
\* concurrently while `gcPhase = PH_OLD_MARK` and `intraClusterUnpinnedLive = TRUE`):
NegWitness_FastReadDuringConcurrentOldMarkReached ==
    ~(mutLoc = LOC_FAST_READ_STRIP /\ gcPhase = PH_OLD_MARK /\ intraClusterUnpinnedLive)

\* Non-vacuity witness 3 (MUST FAIL with a concrete trace executing a descending `loopStep = -1`
\* signed-offset `minOff = -1` fast read strip and taking the dominated `LOC_FAST_SUNK_HIT_DECODE`
\* trampoline before materializing `sunkDecodedEnc /= ENC_NULL`):
NegWitness_SunkHitDecodeAndDescendingStripReached ==
    ~(loopStep = -1 /\ minOff = -1 /\ sunkDecodedEnc /= ENC_NULL)

=============================================================================
