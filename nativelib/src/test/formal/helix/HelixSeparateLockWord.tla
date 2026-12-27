----------------------- MODULE HelixSeparateLockWord -----------------------
(*
 * Formal TLA+ specification (Snowcat-typed for Apalache 0.63.0) of Helix GC's
 * Non-Compact Separate-LockWord (`USES_SEPARATE_LOCKWORD`, 16B/8B 2-word header)
 * Concurrent Evacuation Handoff Protocol under ARMv8/RC11 Weak Memory.
 *
 * Models the exact non-fused 4-phase evacuation handoff in `HelixCollector.c`,
 * `HelixAlloc.c`, `HelixBarrier.c`, `HelixRuntime.scala`, and `BasicMonitor.scala`:
 *   1. `UNFORWARDED`:
 *      From-Space `obj` is live in CSet (`objHdr = "CLASS_HDR"`).
 *      Two racing GC workers may allocate To-Space copies:
 *        - Winner pre-arms `copyLw := "SYNC_0x7"` (`HELIX_LOCKWORD_EVAC_SYNC`,
 *          relaxed store in store buffer before `acq_rel` forwarding CAS).
 *        - Loser pre-arms `loserCopyLw := 7`, loses `TryInstallForwarding`,
 *          and executes `HelixHeap_UndoCopy` scrubbing `loserCopyHdr := 0`
 *          and `loserCopyLw := 0` across both `plab != NULL` and `plab == NULL`.
 *   2. `FWD_UNSEALED` (Dual-Address Concurrent Window):
 *      `TryInstallForwarding` (`acq_rel` CAS) succeeds: `objHdr = "FWD_COPY"`,
 *      while From-Space `fromLw` is STILL live and unsealed!
 *      - Mutator M1 (holding stale From-Space ref) can still CAS `fromLw`
 *        (install 29-bit hash, lock `0->1`, mark contended `1->5`, unlock `1->0`,
 *        or `storeLockStatePreservingHash` inflate `->2` / deflate `->0`).
 *      - Mutator M2 (resolved to To-Space `copy`) observes `copyLw = 7`
 *        (or under relaxed `Object.hashCode` fast path may observe stale store-buffer
 *        `0` before acquire, which `h != 0 && (lw & 0x3) != 0x3` rejects!)
 *        and spins without mutating `copyLw`.
 *   3. `SEALED_UNPUBLISHED` (Post-Exchange, Pre-Release Window):
 *      Winning GC worker executes `__atomic_exchange_n(&obj->lockWord, 0x3U, SEQ_CST)`,
 *      capturing `capturedLw := fromLw` and sealing `fromState := 3`, while
 *      `copyState` is STILL `7`.
 *      - Any From-Space CAS or `storeLockStatePreservingHash` (`inflateOwned` /
 *        `deflate`) observes `(cur & 0x3) == 0x3`, redirects via `objHdr` to `copy`,
 *        and spins on `7` without clobbering `3`.
 *   4. `HANDOFF_COMPLETE`:
 *      Winning GC worker executes `__atomic_store_n(&copy->lockWord, capturedLw, RELEASE)`,
 *      publishing the exact linearized `(hash, lockState)` into To-Space `copyLw`.
 *
 * Verified Invariants:
 *   Inv1_MutualExclusion         - Strict monitor mutual exclusion (<= 1 owner) across
 *                                  all 4 valid states (Unlocked 0, Lightweight 1,
 *                                  Contended 5, Inflated 2 + ObjectMonitor) & handoff.
 *   Inv2_HashSingularity         - Zero split-brain identity hash (<= 1 hash ever
 *                                  installed/observed, permanently preserved across
 *                                  evacuation, lock/contend, inflate, and deflate).
 *   Inv3_SentinelAndUndoHygiene  - Sealed From-Space `fromLw` is never clobbered;
 *                                  settled `copyLw` only holds valid states {0,1,2,5};
 *                                  rolled-back loser PLAB copy is scrubbed to ZERO.
 *   Inv4_WeakMemFastHashSound    - Relaxed fast-path hash reads never return 0 or
 *                                  sentinel bits even under delayed store-buffer visibility.
 *)
EXTENDS Integers

Mutators == {1, 2}

\* Lock-state encoding:
\*   0 = Unlocked (0b000)
\*   1 = Lightweight locked (0b001)
\*   5 = Lightweight + Contended (0b101)
\*   2 = Inflated ObjectMonitor (0b010)
\*   3 = From-Space forwarding seal (`HELIX_FORWARDING_TAG`, 0b011)
\*   7 = To-Space evac-sync sentinel (`HELIX_LOCKWORD_EVAC_SYNC`, 0b111)
ValidLockStates == {0, 1, 2, 5}

VARIABLES
    \* @type: Str;
    evacPhase,          \* "UNFORWARDED", "FWD_UNSEALED", "SEALED_UNPUBLISHED", "HANDOFF_COMPLETE"
    \* @type: Str;
    objHdr,             \* "CLASS_HDR", "FWD_COPY"
    \* @type: Int;
    fromState,          \* 0, 1, 2, 5, or 3 (SEAL)
    \* @type: Int;
    fromHash,           \* 0 (unhashed) or 101 / 202 (0 when sealed)
    \* @type: Int;
    copyState,          \* 0 (unallocated/zero), 7 (EVAC_SYNC), or 0,1,2,5
    \* @type: Int;
    copyHash,           \* 0 or 101 / 202
    \* @type: Bool;
    copyPreArmVisible,  \* ARMv8/RC11 visibility of pre-CAS relaxed store `copyLw = 0x7`
    \* @type: Int;
    capturedState,      \* Captured by `seq_cst` exchange in `SEALED_UNPUBLISHED`
    \* @type: Int;
    capturedHash,
    \* @type: Str;
    loserPlabState,     \* "IDLE", "SPECULATED_0x7", "UNDONE_SCRUBBED"
    \* @type: Int;
    loserCopyLw,        \* 0 or 7
    \* @type: Int;
    lwOwner,            \* 0 (none) or m \in Mutators
    \* @type: Bool;
    monitorInflated,    \* TRUE once ObjectMonitor exists in MonitorTable
    \* @type: Int;
    monitorOwner,       \* 0 (unlocked) or m \in Mutators
    \* @type: Bool;
    seenHash101,        \* TRUE iff identity hash 101 was ever returned to any mutator
    \* @type: Bool;
    seenHash202,        \* TRUE iff identity hash 202 was ever returned to any mutator
    \* @type: Bool;
    fastHashBugObserved \* Tracks whether relaxed fast-path hash could ever return bad value

vars == <<
    evacPhase, objHdr, fromState, fromHash, copyState, copyHash,
    copyPreArmVisible, capturedState, capturedHash, loserPlabState,
    loserCopyLw, lwOwner, monitorInflated, monitorOwner,
    seenHash101, seenHash202, fastHashBugObserved
>>

\* @type: Int => Bool;
IsSentinel(st) == (st = 3) \/ (st = 7)

\* @type: () => Int;
CanonicalState ==
    IF evacPhase \in {"UNFORWARDED", "FWD_UNSEALED"} THEN fromState
    ELSE IF evacPhase = "SEALED_UNPUBLISHED" THEN capturedState
    ELSE copyState

\* @type: () => Int;
CanonicalHash ==
    IF evacPhase \in {"UNFORWARDED", "FWD_UNSEALED"} THEN fromHash
    ELSE IF evacPhase = "SEALED_UNPUBLISHED" THEN capturedHash
    ELSE copyHash

\* @type: Int => Int;
PreferredHash(m) == IF m = 1 THEN 101 ELSE 202

Init ==
    /\ evacPhase = "UNFORWARDED"
    /\ objHdr = "CLASS_HDR"
    /\ fromState = 0
    /\ fromHash = 0
    /\ copyState = 0
    /\ copyHash = 0
    /\ copyPreArmVisible = FALSE
    /\ capturedState = 0
    /\ capturedHash = 0
    /\ loserPlabState = "IDLE"
    /\ loserCopyLw = 0
    /\ lwOwner = 0
    /\ monitorInflated = FALSE
    /\ monitorOwner = 0
    /\ seenHash101 = FALSE
    /\ seenHash202 = FALSE
    /\ fastHashBugObserved = FALSE

\* ============================================================================
\* 1. GC Worker Evacuation & Loser PLAB UndoCopy Transitions
\* ============================================================================

GcLoserSpeculate ==
    /\ loserPlabState = "IDLE"
    /\ evacPhase \in {"UNFORWARDED", "FWD_UNSEALED"}
    /\ loserPlabState' = "SPECULATED_0x7"
    /\ loserCopyLw' = 7
    /\ UNCHANGED <<evacPhase, objHdr, fromState, fromHash, copyState, copyHash,
                   copyPreArmVisible, capturedState, capturedHash, lwOwner,
                   monitorInflated, monitorOwner, seenHash101, seenHash202,
                   fastHashBugObserved>>

GcLoserUndoCopy ==
    /\ loserPlabState = "SPECULATED_0x7"
    /\ evacPhase /= "UNFORWARDED"
    /\ loserPlabState' = "UNDONE_SCRUBBED"
    /\ loserCopyLw' = 0
    /\ UNCHANGED <<evacPhase, objHdr, fromState, fromHash, copyState, copyHash,
                   copyPreArmVisible, capturedState, capturedHash, lwOwner,
                   monitorInflated, monitorOwner, seenHash101, seenHash202,
                   fastHashBugObserved>>

GcWinInstallForwarding ==
    /\ evacPhase = "UNFORWARDED"
    /\ evacPhase' = "FWD_UNSEALED"
    /\ objHdr' = "FWD_COPY"
    /\ copyState' = 7
    /\ copyHash' = 0
    /\ copyPreArmVisible' = FALSE
    /\ UNCHANGED <<fromState, fromHash, capturedState, capturedHash,
                   loserPlabState, loserCopyLw, lwOwner, monitorInflated,
                   monitorOwner, seenHash101, seenHash202, fastHashBugObserved>>

WeakMemFlushPreArm ==
    /\ evacPhase = "FWD_UNSEALED"
    /\ ~copyPreArmVisible
    /\ copyPreArmVisible' = TRUE
    /\ UNCHANGED <<evacPhase, objHdr, fromState, fromHash, copyState, copyHash,
                   capturedState, capturedHash, loserPlabState, loserCopyLw,
                   lwOwner, monitorInflated, monitorOwner, seenHash101,
                   seenHash202, fastHashBugObserved>>

GcSealFromSpace ==
    /\ evacPhase = "FWD_UNSEALED"
    /\ evacPhase' = "SEALED_UNPUBLISHED"
    /\ capturedState' = fromState
    /\ capturedHash' = fromHash
    /\ fromState' = 3
    /\ fromHash' = 0
    /\ copyPreArmVisible' = TRUE
    /\ UNCHANGED <<objHdr, copyState, copyHash, loserPlabState, loserCopyLw,
                   lwOwner, monitorInflated, monitorOwner, seenHash101,
                   seenHash202, fastHashBugObserved>>

GcPublishToSpace ==
    /\ evacPhase = "SEALED_UNPUBLISHED"
    /\ evacPhase' = "HANDOFF_COMPLETE"
    /\ copyState' = capturedState
    /\ copyHash' = capturedHash
    /\ UNCHANGED <<objHdr, fromState, fromHash, copyPreArmVisible,
                   capturedState, capturedHash, loserPlabState, loserCopyLw,
                   lwOwner, monitorInflated, monitorOwner, seenHash101,
                   seenHash202, fastHashBugObserved>>

\* ============================================================================
\* 2. Mutator Identity Hash Paths (Relaxed Fast Path + Acquire/CAS Slow Path)
\* ============================================================================

MutatorFastHashProbeCopy ==
    /\ evacPhase \in {"FWD_UNSEALED", "SEALED_UNPUBLISHED", "HANDOFF_COMPLETE"}
    /\ LET rawSt == IF ~copyPreArmVisible /\ evacPhase = "FWD_UNSEALED" THEN 0 ELSE copyState
           rawH  == IF ~copyPreArmVisible /\ evacPhase = "FWD_UNSEALED" THEN 0 ELSE copyHash
           fastHit == (rawH /= 0) /\ ~IsSentinel(rawSt)
       IN /\ fastHashBugObserved' = (fastHashBugObserved \/ (fastHit /\ rawH /= CanonicalHash))
          /\ seenHash101' = (seenHash101 \/ (fastHit /\ rawH = 101))
          /\ seenHash202' = (seenHash202 \/ (fastHit /\ rawH = 202))
    /\ UNCHANGED <<evacPhase, objHdr, fromState, fromHash, copyState, copyHash,
                   copyPreArmVisible, capturedState, capturedHash, loserPlabState,
                   loserCopyLw, lwOwner, monitorInflated, monitorOwner>>

\* Unified From-Space / To-Space slow-path hash installation & lookup:
\* - While `!IsSentinel(fromState)` (UNFORWARDED or FWD_UNSEALED via stale From-Space ref),
\*   CAS installs/reads on `fromHash` (meanwhile To-Space `copyState = 7` blocks To-Space CAS!).
\* - Once `HANDOFF_COMPLETE` (`!IsSentinel(copyState)`), CAS installs/reads on `copyHash`.
MutatorSlowHash ==
    /\ \E m \in Mutators :
        \/ /\ ~IsSentinel(fromState)
           /\ LET hOut == IF fromHash /= 0 THEN fromHash ELSE PreferredHash(m)
              IN /\ fromHash' = hOut
                 /\ copyHash' = copyHash
                 /\ seenHash101' = (seenHash101 \/ (hOut = 101))
                 /\ seenHash202' = (seenHash202 \/ (hOut = 202))
        \/ /\ evacPhase = "HANDOFF_COMPLETE"
           /\ ~IsSentinel(copyState)
           /\ LET hOut == IF copyHash /= 0 THEN copyHash ELSE PreferredHash(m)
              IN /\ copyHash' = hOut
                 /\ fromHash' = fromHash
                 /\ seenHash101' = (seenHash101 \/ (hOut = 101))
                 /\ seenHash202' = (seenHash202 \/ (hOut = 202))
    /\ UNCHANGED <<evacPhase, objHdr, fromState, copyState, copyPreArmVisible,
                   capturedState, capturedHash, loserPlabState, loserCopyLw,
                   lwOwner, monitorInflated, monitorOwner, fastHashBugObserved>>

\* ============================================================================
\* 3. Mutator Monitor Transitions (All 4 Valid Lock States: 0, 1, 5, 2)
\* ============================================================================

MutatorLightweightEnter ==
    /\ lwOwner = 0
    /\ monitorOwner = 0
    /\ \E m \in Mutators :
        /\ lwOwner' = m
        /\ \/ /\ fromState = 0
              /\ fromState' = 1
              /\ copyState' = copyState
           \/ /\ evacPhase = "HANDOFF_COMPLETE"
              /\ copyState = 0
              /\ copyState' = 1
              /\ fromState' = fromState
    /\ UNCHANGED <<evacPhase, objHdr, fromHash, copyHash, copyPreArmVisible,
                   capturedState, capturedHash, loserPlabState, loserCopyLw,
                   monitorInflated, monitorOwner, seenHash101, seenHash202,
                   fastHashBugObserved>>

MutatorMarkContended ==
    /\ \E m \in Mutators :
        /\ lwOwner /= m
        /\ \/ /\ fromState = 1
              /\ fromState' = 5
              /\ copyState' = copyState
           \/ /\ evacPhase = "HANDOFF_COMPLETE"
              /\ copyState = 1
              /\ copyState' = 5
              /\ fromState' = fromState
    /\ UNCHANGED <<evacPhase, objHdr, fromHash, copyHash, copyPreArmVisible,
                   capturedState, capturedHash, loserPlabState, loserCopyLw,
                   lwOwner, monitorInflated, monitorOwner, seenHash101,
                   seenHash202, fastHashBugObserved>>

MutatorLightweightExit ==
    /\ lwOwner \in Mutators
    /\ lwOwner' = 0
    /\ \/ /\ fromState = 1
          /\ fromState' = 0
          /\ copyState' = copyState
       \/ /\ evacPhase = "HANDOFF_COMPLETE"
          /\ copyState = 1
          /\ copyState' = 0
          /\ fromState' = fromState
    /\ UNCHANGED <<evacPhase, objHdr, fromHash, copyHash, copyPreArmVisible,
                   capturedState, capturedHash, loserPlabState, loserCopyLw,
                   monitorInflated, monitorOwner, seenHash101, seenHash202,
                   fastHashBugObserved>>

\* `BasicMonitor.inflateOwned` (`storeLockStatePreservingHash(..., 2)`):
\* Redirects cleanly on `0x3` -> `copy` (waiting out `0x7`), never clobbering `0x3`.
MutatorInflateOwned ==
    /\ lwOwner \in Mutators
    /\ monitorOwner' = lwOwner
    /\ lwOwner' = 0
    /\ monitorInflated' = TRUE
    /\ \/ /\ fromState \in {1, 5}
          /\ fromState' = 2
          /\ copyState' = copyState
       \/ /\ evacPhase = "HANDOFF_COMPLETE"
          /\ copyState \in {1, 5}
          /\ copyState' = 2
          /\ fromState' = fromState
    /\ UNCHANGED <<evacPhase, objHdr, fromHash, copyHash, copyPreArmVisible,
                   capturedState, capturedHash, loserPlabState, loserCopyLw,
                   seenHash101, seenHash202, fastHashBugObserved>>

MutatorInflatedEnterOrExit ==
    /\ CanonicalState = 2
    /\ monitorInflated
    /\ \/ /\ monitorOwner = 0
          /\ \E m \in Mutators : monitorOwner' = m
       \/ /\ monitorOwner \in Mutators
          /\ monitorOwner' = 0
    /\ UNCHANGED <<evacPhase, objHdr, fromState, fromHash, copyState, copyHash,
                   copyPreArmVisible, capturedState, capturedHash, loserPlabState,
                   loserCopyLw, lwOwner, monitorInflated, seenHash101,
                   seenHash202, fastHashBugObserved>>

\* `BasicMonitor.deflate` (`storeLockStatePreservingHash(..., 0)`):
\* Redirects cleanly on `0x3` -> `copy` (waiting out `0x7`), never clobbering `0x3`.
MutatorDeflate ==
    /\ monitorInflated
    /\ monitorOwner \in Mutators
    /\ monitorInflated' = FALSE
    /\ monitorOwner' = 0
    /\ \/ /\ fromState = 2
          /\ fromState' = 0
          /\ copyState' = copyState
       \/ /\ evacPhase = "HANDOFF_COMPLETE"
          /\ copyState = 2
          /\ copyState' = 0
          /\ fromState' = fromState
    /\ UNCHANGED <<evacPhase, objHdr, fromHash, copyHash, copyPreArmVisible,
                   capturedState, capturedHash, loserPlabState, loserCopyLw,
                   lwOwner, seenHash101, seenHash202, fastHashBugObserved>>

Next ==
    \/ GcLoserSpeculate
    \/ GcLoserUndoCopy
    \/ GcWinInstallForwarding
    \/ WeakMemFlushPreArm
    \/ GcSealFromSpace
    \/ GcPublishToSpace
    \/ MutatorFastHashProbeCopy
    \/ MutatorSlowHash
    \/ MutatorLightweightEnter
    \/ MutatorMarkContended
    \/ MutatorLightweightExit
    \/ MutatorInflateOwned
    \/ MutatorInflatedEnterOrExit
    \/ MutatorDeflate

\* ============================================================================
\* Safety Invariants
\* ============================================================================

Inv1_MutualExclusion ==
    /\ ~(lwOwner /= 0 /\ monitorOwner /= 0)
    /\ (CanonicalState = 0 => (lwOwner = 0 /\ monitorOwner = 0 /\ ~monitorInflated))
    /\ (CanonicalState \in {1, 5} => (lwOwner \in Mutators /\ monitorOwner = 0 /\ ~monitorInflated))
    /\ (CanonicalState = 2 => (lwOwner = 0 /\ monitorInflated))

Inv2_HashSingularity ==
    /\ ~(seenHash101 /\ seenHash202)
    /\ (seenHash101 => CanonicalHash = 101)
    /\ (seenHash202 => CanonicalHash = 202)

Inv3_SentinelAndUndoHygiene ==
    /\ CanonicalState \in ValidLockStates
    /\ (evacPhase \in {"SEALED_UNPUBLISHED", "HANDOFF_COMPLETE"} => fromState = 3)
    /\ (evacPhase \in {"FWD_UNSEALED", "SEALED_UNPUBLISHED"} => copyState = 7)
    /\ (evacPhase = "HANDOFF_COMPLETE" => copyState \in ValidLockStates)
    /\ (loserPlabState = "UNDONE_SCRUBBED" => loserCopyLw = 0)

Inv4_WeakMemFastHashSound ==
    ~fastHashBugObserved

Safety ==
    /\ Inv1_MutualExclusion
    /\ Inv2_HashSingularity
    /\ Inv3_SentinelAndUndoHygiene
    /\ Inv4_WeakMemFastHashSound

=============================================================================
