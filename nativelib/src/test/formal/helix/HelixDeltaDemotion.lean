/-!
# Helix GC Formal Proof: Phase 4 Double-Buffered Delta-to-RSet Demotion
(Lean 4.19.0 — Core/Std Only, Zero `sorry`)

Machine-checked **unbounded** inductive safety AND amortized `O(|DeltaCards|)`
scan-elimination proof for Helix GC's multi-group Phase 4 card demotion:

## Correspondence to C Implementation (`nativelib/.../gc/helix/` & `Lower.scala`)
- `CardVal` (`clean = 0 | dirty = 1 | youngOnly = 2`)
    ↔ `HELIX_CARD_CLEAN / HELIX_CARD_DIRTY / HELIX_CARD_YOUNG_ONLY`
- `mutatorWriteDirty`
    ↔ `Lower.scala` inline `store atomic i8 1, ptr &cardTableBias[slot >> 9] monotonic`
- `casDemoteYoungOnly`
    ↔ `CAS(CLEAN -> YOUNG_ONLY)` in `helix_workerOldMergeCards` & `helix_workerYoungEvac`
- `cardTable / cardSnapshot / oldGroupCardSnapshot / oldGroupDrainCards /
   oldDeltaCards / oldGroupDeltaSnap`
    ↔ 6 card tables (double-buffered `oldDeltaCards <-> oldGroupDeltaSnap` at
      `Init-Group-g STW`, cleared in `helix_workerOldMergeCards`)
- `cG0To` / `group0EvacCopy`
    ↔ Phase 4.2 (`workerOldEvacGroup`) evacuating Group 0 to To-Space and marking
      `oldGroupCardSnapshot[cG0To] = dirty` (`HelixCollector.c`), then routing
      into `groupRSets[dstG]` in Group 0 Phase 4.3 (`HelixOldEvac.c`)
- `cG0` / `g0Pinned` / `g0Exists`
    ↔ `HELIX_CSET_OLD` region emergency/permanently pinned mid-Group 0, rescued
      and marked in `oldDeltaCards` at `Finish-Group-0 STW`
- `cPromo` / `youngPromoteToG1InPreG0`
    ↔ Non-Group Old card starting as `YOUNG_ONLY (2)` whose `HELIX_CSET_YOUNG`
      target is promoted into a fresh Old region (later grouped into Group 1)
      during a co-running pre-G0 Young GC via `youngVisitSlot` (`HelixYoungGC.c`)
      or mutator LVB `helixLoadBarrierEvacSlow` (`HelixBarrier.c`), explicitly
      marking `oldDeltaCards[cPromo] = dirty`. Restricted to `preG0` because
      `HelixOldEvac.c` resets `activeOldCopyPool` strictly before Phase 2
      `HelixGrouping_ConstructGroups` freezes Group 1 membership, so any
      post-`Init-Group-0` promotion lands in an ungrouped Old region (`groupId = -1`).
  - `cG0ToY` / `group0EvacCopyWithYoung` / `cLateY` / `group0Phase43LateCopyWithYoung`
    ↔ Pure 3-state `1C+` anti-snowball protocol (`oldGroupSnapYoungConsumed` &
      `oldGroupPhase43Started`):
      1. First preemptive Young GC (`csetCount > 0`) during Group `g` union-scans
         `cardSnapshot | oldGroupCardSnapshot`, re-dirties surviving Old->Young
         cards into `cardTable` via `CAS(0 -> 2)`, and sets
         `snapYoungConsumed = true` inside Finish-Young STW. Subsequent
         preemptive Young GCs #2..K during Group `g` skip `oldGroupCardSnapshot`
         (`snapYoungScansInGroup <= 1`, eliminating O(K) rescan snowball).
         `csetCount == 0` Young skips leave `snapYoungConsumed` unchanged.
      2. Phase 4.2 copies (`cG0To`, `cG0ToY`) created AFTER `snapYoungConsumed`
         dual-mark `cardTable` via `CAS(0 -> 2)` alongside `oldGroupCardSnapshot`;
         Phase 4.3 late copies (`cLateY`) mark ONLY `cardTable` via `CAS(0 -> 2)`
         so Phase 4.3 holds single-writer ownership over `oldGroupCardSnapshot`.
      3. When `!snapYoungConsumed`, Phase 4.3 (`group0UpdateAndDemote` /
         `group1UpdateRefs`) prunes scanned pure-Old cards (`!sawYoungTarget`)
         from `oldGroupCardSnapshot` to `clean (0)`, stopping dead Old->Old
         cards and pure-Old Phase 4.2 copies from snowballing into `cardTable`
         as `youngOnly (2)`.
      4. When `snapYoungConsumed = true`, `workerOldMergeCards` zeroes
         `oldGroupCardSnapshot` WITHOUT merging it into `cardTable`.
- `mutatorWriteG1NewDuringG1`
    ↔ Mutator stores during Group 1 active phase obeying the LVB To-Space
      invariant (`Init-Group-1 STW` pins conservative roots & arms
      `HELIX_EVAC_ACTIVE_OLD`, so mutators can only load & write `toG1New`)

## Proven Theorems (Unbounded Trace Length, Zero `sorry`, Core/Std Axioms Only)
1. `casDemote_preserves_dirty_order1` / `casDemote_preserves_dirty_order2` —
   `CAS(0 -> 2)` racing with mutator relaxed `store 1` ALWAYS yields `1` (`dirty`).
2. `Inv1_NoDanglingFutureGroup` — every live edge targeting Group 1 (`toG1Old`)
   in `cMut`, `cPromo`, rescued `cG0`, or evacuated Group-0 To-Space `cG0To` is
   always covered by `groupRSet1` or an unconsumed dirty/delta card until
   Group 1 updates it, so reclaiming Group 1 leaves ZERO dangling pointers.
3. `Inv2_CrossGenYoungPreserved` — persistent Old→Young card `cYoung` is NEVER
   lost (`!= clean` in `cardTable ∨ cardSnapshot ∨ oldGroupCardSnapshot ∨
   oldGroupDrainCards` in every reachable state).
4. `Inv3_IdleCardTablesZero` — `oldGroupCardSnapshot`, `oldGroupDrainCards`,
   and `oldGroupDeltaSnap` are strictly clean/false whenever idle.
5. `Inv4_NoSpuriousG1YoungRescan` — quiet persistent Old→Young card `cYoung`
   (with no mutator writes after `Init-Group-0`) is NEVER rescanned in Group 1
   (`g1ScannedCYoung = false`), even across preemptive & between-group Young GCs!
6. `delta_demotion_reachable_safe` — `Reachable s → Safe s` for ALL traces.
7. `delta_demotion_full_witness` — constructive witness exercising pre-G0
   mutator write, Group 0 pin-rescue (`cG0`), between-group YGC, and Group 1
   completion with `g1ScannedCYoung = false`.
8. `delta_demotion_nonpinned_preempt_ygc_witness` — constructive witness
   exercising mainline non-pinned Group 0 evacuation (`cG0 -> cG0To` demoted
   to `groupRSet1`), mid-`g0Active` mutator write, preemptive mid-`g0Active`
   YGC, mid-`g1Active` To-Space mutator write + preemptive mid-`g1Active` YGC,
   and Group 1 completion with zero dangling pointers and `g1ScannedCYoung = false`.
9. `delta_demotion_young_promo_witness` &
   `broken_young_promo_without_oldDelta_violates_inv1` — positive witness
   proving `cPromo` promotes into Group 1 from `YOUNG_ONLY (2)`, demotes into
   `groupRSet1`, updates to `toG1New`, and leaves `cardTable .cPromo = .clean`
   while `g1ScannedCYoung = false`; paired with a constructive counterexample
   proving omitting `oldDeltaCards .cPromo := true` violates `Inv1_NoDanglingFutureGroup`.
-/

namespace HelixDeltaDemotion

/-! ## 1. Three-State Card Byte Semantics & Atomic `CAS(0 -> 2)` Lemmas -/

inductive CardVal where
  | clean     -- 0: clean card
  | dirty     -- 1: mutator 2-instruction atomic monotonic write barrier (`store 1`)
  | youngOnly -- 2: carried-over Old->Young only; scanned by Young GC, skipped by Old Phase 4.3
  deriving DecidableEq, Repr

def CardVal.isNonZero : CardVal → Bool
  | .clean => false
  | .dirty | .youngOnly => true

def casDemoteYoungOnly (cur : CardVal) : CardVal :=
  match cur with
  | .clean => .youngOnly
  | other  => other

def mutatorWriteDirty (_cur : CardVal) : CardVal := .dirty

/-- Order 1: `workerOldMergeCards` `CAS(0 -> 2)` executes BEFORE mutator `store 1`. -/
theorem casDemote_preserves_dirty_order1 (init : CardVal) :
    mutatorWriteDirty (casDemoteYoungOnly init) = .dirty := by
  cases init <;> rfl

/-- Order 2: mutator `store 1` executes BEFORE `workerOldMergeCards` `CAS(0 -> 2)`. -/
theorem casDemote_preserves_dirty_order2 (init : CardVal) :
    casDemoteYoungOnly (mutatorWriteDirty init) = .dirty := by
  cases init <;> rfl

/-- Quiet card: `CAS(0 -> 2)` keeps card non-zero for Young GC while avoiding `dirty`. -/
theorem casDemote_quiet_youngOnly :
    casDemoteYoungOnly .clean = .youngOnly ∧ (casDemoteYoungOnly .clean).isNonZero = true := by
  decide

/-! ## 2. Multi-Group Phase 4 + Preemptive Young GC State Machine -/

inductive CardId where
  | cYoung | cMut | cG0 | cG0To | cG0ToY | cPromo | cLateY
  deriving DecidableEq, Repr

inductive Phase where
  | preG0       -- After Phase 3 RSet build, before Init-Group-0 STW
  | g0Active    -- Inside Group 0 Phase 4.2/4.3 (oldGroupCardSnapshot & oldGroupDeltaSnap live)
  | g0Merge     -- After Finish-Group-0 STW, before workerOldMergeCards completes
  | betweenG0G1 -- Between Group 0 and Group 1 (Young GC & mutator writes can run!)
  | g1Active    -- Inside Group 1 Phase 4.2/4.3 (preemptive YGC & LVB To-Space writes allowed!)
  | g1Merge     -- After Finish-Group-1 STW, before workerOldMergeCards completes
  | done        -- All groups reclaimed
  deriving DecidableEq, Repr

inductive RefState where
  | none    -- Does not point to Group 1
  | toG1Old -- Points to Group 1 From-Space (MUST be updated before G1 reclaim!)
  | toG1New -- Updated to Group 1 To-Space copy
  deriving DecidableEq, Repr

def updC {α : Type} (f : CardId → α) (k : CardId) (v : α) : CardId → α :=
  fun c => if c = k then v else f c

@[simp] theorem updC_same {α : Type} (f : CardId → α) (k : CardId) (v : α) :
    updC f k v k = v := by simp [updC]

@[simp] theorem updC_ne {α : Type} (f : CardId → α) {k c : CardId} (v : α) (h : c ≠ k) :
    updC f k v c = f c := by simp [updC, h]

structure State where
  phase                 : Phase
  ygcActive             : Bool
  g0Pinned              : Bool
  g0Exists              : Bool
  g0ToCreated           : Bool
  g0ToYCreated          : Bool
  g0LateYCreated        : Bool
  g1Reclaimed           : Bool
  g0Scanned             : Bool
  g1Scanned             : Bool
  snapYoungConsumed     : Bool
  snapYoungScansInGroup : Nat
  slotRef               : CardId → RefState
  cardTable             : CardId → CardVal
  cardSnapshot          : CardId → CardVal
  oldGroupCardSnapshot  : CardId → CardVal
  oldGroupDrainCards    : CardId → CardVal
  oldDeltaCards         : CardId → Bool
  oldGroupDeltaSnap     : CardId → Bool
  groupRSet1            : CardId → Bool
  g1ScannedCYoung       : Bool

/-! ## 3. Core Safety & Scan-Elimination Invariants -/

def isCoveredForG1 (s : State) (c : CardId) : Prop :=
  s.groupRSet1 c = true ∨
  s.cardTable c = .dirty ∨
  s.cardSnapshot c = .dirty ∨
  s.oldGroupDrainCards c = .dirty ∨
  s.oldDeltaCards c = true ∨
  (s.phase = .g0Active ∧ s.g0Scanned = false ∧
    (s.oldGroupCardSnapshot c = .dirty ∨ s.oldGroupDeltaSnap c = true)) ∨
  (s.phase = .g1Active ∧ s.g1Scanned = false ∧
    (s.oldGroupCardSnapshot c = .dirty ∨ s.oldGroupDeltaSnap c = true))

def Inv1_NoDanglingFutureGroup (s : State) : Prop :=
  (s.g1Reclaimed = true →
    s.slotRef .cMut ≠ .toG1Old ∧
    s.slotRef .cPromo ≠ .toG1Old ∧
    (s.g0Exists = true → s.slotRef .cG0 ≠ .toG1Old) ∧
    (s.g0ToCreated = true → s.slotRef .cG0To ≠ .toG1Old)) ∧
  (s.slotRef .cMut = .toG1Old →
    (s.phase = .g1Active ∧ s.g1Scanned = true → False) ∧
    (s.phase ≠ .g1Merge ∧ s.phase ≠ .done) ∧
    isCoveredForG1 s .cMut) ∧
  (s.slotRef .cPromo = .toG1Old →
    (s.phase = .g1Active ∧ s.g1Scanned = true → False) ∧
    (s.phase ≠ .g1Merge ∧ s.phase ≠ .done) ∧
    isCoveredForG1 s .cPromo) ∧
  (s.g0Exists = true → s.slotRef .cG0 = .toG1Old →
    (s.phase = .g1Active ∧ s.g1Scanned = true → False) ∧
    (s.phase ≠ .g1Merge ∧ s.phase ≠ .done) ∧
    (s.phase = .g0Active ∨ isCoveredForG1 s .cG0)) ∧
  (s.g0ToCreated = true → s.slotRef .cG0To = .toG1Old →
    (s.phase = .g1Active ∧ s.g1Scanned = true → False) ∧
    (s.phase ≠ .g1Merge ∧ s.phase ≠ .done) ∧
    isCoveredForG1 s .cG0To)

/-- Tightened Old->Young card coverage matching `HelixVerify.c`: once
    `snapYoungConsumed = true`, `oldGroupCardSnapshot` is NO LONGER accepted
    as covering any surviving Old->Young card! -/
def isYoungCovered (s : State) (c : CardId) : Prop :=
  (s.cardTable c).isNonZero = true ∨
  (s.cardSnapshot c).isNonZero = true ∨
  (s.snapYoungConsumed = false ∧ (s.oldGroupCardSnapshot c).isNonZero = true) ∨
  (s.oldGroupDrainCards c).isNonZero = true

def Inv2_CrossGenYoungPreserved (s : State) : Prop :=
  isYoungCovered s .cYoung ∧
  (s.g0ToYCreated = true → isYoungCovered s .cG0ToY) ∧
  (s.g0LateYCreated = true → isYoungCovered s .cLateY)

def Inv3_IdleCardTablesZero (s : State) : Prop :=
  (s.ygcActive = false → ∀ c, s.cardSnapshot c = .clean) ∧
  ((s.phase = .preG0 ∨ s.phase = .betweenG0G1 ∨ s.phase = .done) →
    (∀ c, s.oldGroupCardSnapshot c = .clean) ∧
    (∀ c, s.oldGroupDrainCards c = .clean) ∧
    (∀ c, s.oldGroupDeltaSnap c = false) ∧
    s.snapYoungConsumed = false) ∧
  ((s.phase = .g0Active ∨ s.phase = .g1Active) →
    ∀ c, s.oldGroupDrainCards c = .clean)

def Inv4_NoSpuriousG1YoungRescan (s : State) : Prop :=
  s.g1ScannedCYoung = false

/-- Anti-snowball bound: across arbitrarily many preemptive Young GCs during
    a single Old Group `g`, `oldGroupCardSnapshot` is scanned AT MOST ONCE! -/
def Inv5_AtMostOneSnapYoungScan (s : State) : Prop :=
  s.snapYoungScansInGroup ≤ 1

def Safe (s : State) : Prop :=
  Inv1_NoDanglingFutureGroup s ∧
  Inv2_CrossGenYoungPreserved s ∧
  Inv3_IdleCardTablesZero s ∧
  Inv4_NoSpuriousG1YoungRescan s ∧
  Inv5_AtMostOneSnapYoungScan s

/-! ## 4. Initial State & Strengthened Inductive Invariant -/

def initState : State where
  phase                 := .preG0
  ygcActive             := false
  g0Pinned              := false
  g0Exists              := true
  g0ToCreated           := false
  g0ToYCreated          := false
  g0LateYCreated        := false
  g1Reclaimed           := false
  g0Scanned             := false
  g1Scanned             := false
  snapYoungConsumed     := false
  snapYoungScansInGroup := 0
  slotRef               := fun c => match c with
    | .cG0 => .toG1Old
    | _    => .none
  cardTable             := fun c => match c with
    | .cYoung => .dirty
    | .cPromo => .youngOnly
    | _       => .clean
  cardSnapshot          := fun _ => .clean
  oldGroupCardSnapshot  := fun _ => .clean
  oldGroupDrainCards    := fun _ => .clean
  oldDeltaCards         := fun c => match c with | .cG0 => true | _ => false
  oldGroupDeltaSnap     := fun _ => false
  groupRSet1            := fun _ => false
  g1ScannedCYoung       := false

structure IndInv (s : State) : Prop where
  inv1                  : Inv1_NoDanglingFutureGroup s
  inv2                  : Inv2_CrossGenYoungPreserved s
  inv3                  : Inv3_IdleCardTablesZero s
  inv4                  : Inv4_NoSpuriousG1YoungRescan s
  inv5                  : Inv5_AtMostOneSnapYoungScan s
  snapScansZeroIfUncons : (s.phase = .g0Active ∨ s.phase = .g1Active) →
                          s.snapYoungConsumed = false → s.snapYoungScansInGroup = 0
  cYoungNoG1Ref         : s.slotRef .cYoung = .none
  cYoungNoRSet1         : s.groupRSet1 .cYoung = false
  g1ReclPhase           : s.g1Reclaimed = true → s.phase = .g1Merge ∨ s.phase = .done
  g0AbsentPhase         : s.g0Exists = false →
                          s.phase = .g0Merge ∨ s.phase = .betweenG0G1 ∨
                          s.phase = .g1Active ∨ s.phase = .g1Merge ∨ s.phase = .done
  ygcOnlyAllowed        : s.ygcActive = true →
                          s.phase = .preG0 ∨ s.phase = .g0Active ∨
                          s.phase = .betweenG0G1 ∨ s.phase = .g1Active
  -- During Group 1 active phase, LVB enforces the To-Space invariant (mutators
  -- can only write `toG1New`, never `toG1Old`), so every surviving `toG1Old`
  -- edge in `cMut`, `cG0`, or `cG0To` is ALREADY covered by `groupRSet1`,
  -- `oldGroupCardSnapshot`, or `oldGroupDeltaSnap` (never relying solely on
  -- post-Init-G1 `cardTable`/`cardSnapshot`/`oldDeltaCards`).
  g1ActiveCoveredDirect : s.phase = .g1Active →
                          ∀ c, (c = .cMut ∨ c = .cPromo ∨
                                (c = .cG0 ∧ s.g0Exists = true) ∨
                                (c = .cG0To ∧ s.g0ToCreated = true)) →
                               s.slotRef c = .toG1Old →
                               s.g1Scanned = false ∧
                               (s.groupRSet1 c = true ∨
                                s.oldGroupCardSnapshot c = .dirty ∨
                                s.oldGroupDeltaSnap c = true)
  -- Amortized demotion invariant: once Group 0 starts (`Init-Group-0 STW`),
  -- quiet persistent Old->Young card `cYoung` NEVER becomes `dirty` (1) or
  -- enters `oldDeltaCards` again, guaranteeing Group 1 skips `cYoung` even
  -- across preemptive Young GCs during Group 0, between groups, or Group 1!
  cYoungDemotedG0       : s.phase = .g0Active →
                          s.cardTable .cYoung ≠ .dirty ∧
                          s.cardSnapshot .cYoung ≠ .dirty ∧
                          s.oldDeltaCards .cYoung = false
  cYoungDemotedM0       : s.phase = .g0Merge →
                          s.cardTable .cYoung ≠ .dirty ∧
                          s.cardSnapshot .cYoung ≠ .dirty ∧
                          s.oldGroupDrainCards .cYoung ≠ .dirty ∧
                          s.oldDeltaCards .cYoung = false
  cYoungDemotedBG       : s.phase = .betweenG0G1 →
                          s.cardTable .cYoung ≠ .dirty ∧
                          s.cardSnapshot .cYoung ≠ .dirty ∧
                          s.oldDeltaCards .cYoung = false
  cYoungDemotedG1       : s.phase = .g1Active →
                          s.cardTable .cYoung ≠ .dirty ∧
                          s.cardSnapshot .cYoung ≠ .dirty ∧
                          s.oldGroupCardSnapshot .cYoung ≠ .dirty ∧
                          s.oldGroupDeltaSnap .cYoung = false ∧
                          s.oldDeltaCards .cYoung = false

theorem indInv_implies_safe {s : State} (h : IndInv s) : Safe s :=
  ⟨h.inv1, h.inv2, h.inv3, h.inv4, h.inv5⟩

/-- Honest predicate: does a running Young GC actually visit card `c`? -/
def youngScansCard (s : State) (c : CardId) : Bool :=
  (s.cardSnapshot c).isNonZero ||
  (!s.snapYoungConsumed && (s.oldGroupCardSnapshot c).isNonZero)

/-- Does card `c` currently hold a live Old->Young reference? -/
def cardHasOldToYoung (s : State) (c : CardId) : Bool :=
  (c == .cYoung) ||
  (c == .cG0ToY && s.g0ToYCreated) ||
  (c == .cLateY && s.g0LateYCreated)

/-! ## 5. Atomic Protocol Transitions (`Step`) -/

inductive Step : State → State → Prop where
  | mutatorWriteFutureG1 (s : State)
      (hBeforeG1 : s.phase = .preG0 ∨ s.phase = .g0Active ∨ s.phase = .g0Merge ∨
                   s.phase = .betweenG0G1) :
      Step s { s with
        slotRef   := updC s.slotRef .cMut .toG1Old
        cardTable := updC s.cardTable .cMut .dirty }

  | mutatorWriteG1NewDuringG1 (s : State)
      (hPh : s.phase = .g1Active) :
      Step s { s with
        slotRef   := updC s.slotRef .cMut .toG1New
        cardTable := updC s.cardTable .cMut .dirty }

  | initGroup0STW (s : State)
      (hPh : s.phase = .preG0) (hY : s.ygcActive = false) :
      Step s { s with
        phase                 := .g0Active
        g0Scanned             := false
        snapYoungConsumed     := false
        snapYoungScansInGroup := 0
        cardTable             := s.oldGroupCardSnapshot
        oldGroupCardSnapshot  := s.cardTable
        oldDeltaCards         := s.oldGroupDeltaSnap
        oldGroupDeltaSnap     := s.oldDeltaCards }

  | group0EvacCopy (s : State)
      (hPh : s.phase = .g0Active) (hY : s.ygcActive = false)
      (hNotCreated : s.g0ToCreated = false) (hNotScanned : s.g0Scanned = false) :
      Step s { s with
        g0ToCreated          := true
        slotRef              := updC s.slotRef .cG0To (s.slotRef .cG0)
        oldGroupCardSnapshot := updC s.oldGroupCardSnapshot .cG0To .dirty
        cardTable            := if s.snapYoungConsumed
                                then updC s.cardTable .cG0To (casDemoteYoungOnly (s.cardTable .cG0To))
                                else s.cardTable }

  | group0EvacCopyWithYoung (s : State)
      (hPh : s.phase = .g0Active) (hY : s.ygcActive = false)
      (hNotCreated : s.g0ToYCreated = false) (hNotScanned : s.g0Scanned = false) :
      Step s { s with
        g0ToYCreated         := true
        oldGroupCardSnapshot := updC s.oldGroupCardSnapshot .cG0ToY .dirty
        cardTable            := if s.snapYoungConsumed
                                then updC s.cardTable .cG0ToY (casDemoteYoungOnly (s.cardTable .cG0ToY))
                                else s.cardTable }

  | group0Phase43LateCopyWithYoung (s : State)
      (hPh : s.phase = .g0Active) (hY : s.ygcActive = false)
      (hNotCreated : s.g0LateYCreated = false) (hNotScanned : s.g0Scanned = false) :
      Step s { s with
        g0LateYCreated := true
        cardTable      := updC s.cardTable .cLateY (casDemoteYoungOnly (s.cardTable .cLateY)) }

  | pinGroup0MidEvac (s : State)
      (hPh : s.phase = .g0Active) :
      Step s { s with g0Pinned := true }

  | group0UpdateAndDemote (s : State)
      (hPh : s.phase = .g0Active) (hY : s.ygcActive = false)
      (hNot : s.g0Scanned = false)
      (hEvacDone : s.g0Pinned = true ∨ s.g0ToCreated = true) :
      Step s { s with
        g0Scanned            := true
        groupRSet1           := fun c =>
          if (c = .cMut ∨ c = .cG0To ∨ c = .cPromo) ∧
             (s.oldGroupCardSnapshot c = .dirty ∨ s.oldGroupDeltaSnap c = true) ∧
             s.slotRef c = .toG1Old
          then true
          else s.groupRSet1 c
        oldGroupCardSnapshot := fun c =>
          if !s.snapYoungConsumed &&
             (c == .cMut || c == .cG0To || c == .cPromo) &&
             (s.oldGroupCardSnapshot c == .dirty || s.oldGroupDeltaSnap c)
          then .clean
          else s.oldGroupCardSnapshot c }

  | finishGroup0STW (s : State)
      (hPh : s.phase = .g0Active) (hY : s.ygcActive = false)
      (hScan : s.g0Scanned = true) :
      Step s { s with
        phase              := .g0Merge
        cardTable          := s.oldGroupDrainCards
        oldGroupDrainCards := s.cardTable
        g0Exists           := s.g0Pinned
        oldDeltaCards      := if s.g0Pinned
                              then updC s.oldDeltaCards .cG0 true
                              else s.oldDeltaCards }

  | mergeCardsAfterG0 (s : State)
      (hPh : s.phase = .g0Merge) (hY : s.ygcActive = false) :
      Step s { s with
        phase                := .betweenG0G1
        snapYoungConsumed    := false
        cardTable            := fun c =>
          if (s.oldGroupDrainCards c).isNonZero ||
             (!s.snapYoungConsumed && (s.oldGroupCardSnapshot c).isNonZero)
          then casDemoteYoungOnly (s.cardTable c)
          else s.cardTable c
        oldDeltaCards        := fun c =>
          s.oldDeltaCards c || (s.oldGroupDrainCards c == .dirty)
        oldGroupDrainCards   := fun _ => .clean
        oldGroupCardSnapshot := fun _ => .clean
        oldGroupDeltaSnap    := fun _ => false }

  | youngInitSTW (s : State)
      (hPh : s.phase = .preG0 ∨ s.phase = .g0Active ∨
             s.phase = .betweenG0G1 ∨ s.phase = .g1Active)
      (hY : s.ygcActive = false) :
      Step s { s with
        ygcActive    := true
        cardTable    := s.cardSnapshot
        cardSnapshot := s.cardTable }

  | youngSkipCSetZero (s : State)
      (hPh : s.phase = .preG0 ∨ s.phase = .g0Active ∨
             s.phase = .betweenG0G1 ∨ s.phase = .g1Active)
      (hY : s.ygcActive = false) :
      Step s s

  | youngPromoteToG1InPreG0 (s : State)
      (hPh : s.phase = .preG0) (hY : s.ygcActive = true)
      (hNone : s.slotRef .cPromo = .none) :
      Step s { s with
        slotRef       := updC s.slotRef .cPromo .toG1Old
        oldDeltaCards := updC s.oldDeltaCards .cPromo true }

  | youngEvacAndFinish (s : State)
      (hY : s.ygcActive = true) :
      Step s { s with
        ygcActive             := false
        snapYoungConsumed     := if s.phase == .g0Active || s.phase == .g1Active
                                 then true else s.snapYoungConsumed
        snapYoungScansInGroup := if (s.phase == .g0Active || s.phase == .g1Active) &&
                                    !s.snapYoungConsumed
                                 then s.snapYoungScansInGroup + 1
                                 else s.snapYoungScansInGroup
        oldDeltaCards         := fun c =>
          s.oldDeltaCards c || (s.cardSnapshot c == .dirty)
        cardTable             := fun c =>
          if cardHasOldToYoung s c && youngScansCard s c
          then casDemoteYoungOnly (s.cardTable c)
          else s.cardTable c
        cardSnapshot          := fun _ => .clean }

  | initGroup1STW (s : State)
      (hPh : s.phase = .betweenG0G1) (hY : s.ygcActive = false) :
      Step s { s with
        phase                 := .g1Active
        g1Scanned             := false
        snapYoungConsumed     := false
        snapYoungScansInGroup := 0
        cardTable             := s.oldGroupCardSnapshot
        oldGroupCardSnapshot  := s.cardTable
        oldDeltaCards         := s.oldGroupDeltaSnap
        oldGroupDeltaSnap     := s.oldDeltaCards }

  | group1UpdateRefs (s : State)
      (hPh : s.phase = .g1Active) (hY : s.ygcActive = false)
      (hNot : s.g1Scanned = false) :
      Step s { s with
        g1Scanned            := true
        g1ScannedCYoung      := s.g1ScannedCYoung ||
          (s.groupRSet1 .cYoung || s.oldGroupCardSnapshot .cYoung == .dirty ||
           s.oldGroupDeltaSnap .cYoung)
        slotRef              := fun c =>
          if (s.groupRSet1 c || s.oldGroupCardSnapshot c == .dirty || s.oldGroupDeltaSnap c) &&
             s.slotRef c == .toG1Old
          then .toG1New
          else s.slotRef c
        oldGroupCardSnapshot := fun c =>
          if !s.snapYoungConsumed &&
             (c == .cMut || c == .cG0To || c == .cPromo) &&
             (s.oldGroupCardSnapshot c == .dirty || s.oldGroupDeltaSnap c)
          then .clean
          else s.oldGroupCardSnapshot c }

  | finishGroup1STW (s : State)
      (hPh : s.phase = .g1Active) (hY : s.ygcActive = false)
      (hScan : s.g1Scanned = true) :
      Step s { s with
        phase              := .g1Merge
        g1Reclaimed        := true
        cardTable          := s.oldGroupDrainCards
        oldGroupDrainCards := s.cardTable }

  | mergeCardsAfterG1 (s : State)
      (hPh : s.phase = .g1Merge) (hY : s.ygcActive = false) :
      Step s { s with
        phase                := .done
        snapYoungConsumed    := false
        cardTable            := fun c =>
          if (s.oldGroupDrainCards c).isNonZero ||
             (!s.snapYoungConsumed && (s.oldGroupCardSnapshot c).isNonZero)
          then casDemoteYoungOnly (s.cardTable c)
          else s.cardTable c
        oldGroupDrainCards   := fun _ => .clean
        oldGroupCardSnapshot := fun _ => .clean
        oldGroupDeltaSnap    := fun _ => false }

inductive Reachable : State → Prop where
  | init : Reachable initState
  | step {s s' : State} : Reachable s → Step s s' → Reachable s'

/-! ## 6. Machine-Checked Unbounded Inductive Proof (Zero `sorry`) -/

private theorem casDemote_isNonZero (v : CardVal) :
    (casDemoteYoungOnly v).isNonZero = true := by
  cases v <;> decide

private theorem casDemote_ne_dirty {v : CardVal} (hv : v ≠ .dirty) :
    casDemoteYoungOnly v ≠ .dirty := by
  cases v with
  | clean => decide
  | dirty => exact absurd rfl hv
  | youngOnly => decide

private theorem casDemote_eq_dirty_of_dirty {v : CardVal} (hv : v = .dirty) :
    casDemoteYoungOnly v = .dirty := by
  rw [hv]; rfl

private theorem init_indInv : IndInv initState where
  inv1 := by
    refine ⟨(by intro h; cases h), ?_, ?_, ?_, ?_⟩
    · intro h; simp [initState] at h
    · intro h; simp [initState] at h
    · intro _ _
      refine ⟨(by intro ⟨h, _⟩; cases h), ⟨by decide, by decide⟩, ?_⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · intro h; cases h
  inv2 := ⟨Or.inl rfl, (by intro h; cases h), (by intro h; cases h)⟩
  inv3 := ⟨fun _ _ => rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
           (by intro h; rcases h with h | h <;> cases h)⟩
  inv4 := rfl
  inv5 := Nat.zero_le 1
  snapScansZeroIfUncons := fun hp _ => by rcases hp with hp | hp <;> cases hp
  cYoungNoG1Ref := rfl
  cYoungNoRSet1 := rfl
  g1ReclPhase := by intro h; cases h
  g0AbsentPhase := by intro h; cases h
  ygcOnlyAllowed := by intro h; cases h
  g1ActiveCoveredDirect := by intro h; cases h
  cYoungDemotedG0 := by intro h; cases h
  cYoungDemotedM0 := by intro h; cases h
  cYoungDemotedBG := by intro h; cases h
  cYoungDemotedG1 := by intro h; cases h

private theorem cov_lift_updCardTable {s : State} {c k : CardId} {v : CardVal}
    (hNe : c ≠ k) (hCov : isCoveredForG1 s c) :
    isCoveredForG1 { s with cardTable := updC s.cardTable k v } c := by
  rcases hCov with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by simp [updC, hNe, h2]))
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))

private theorem cov_lift_casCardTable {s : State} {c k : CardId} {b : Bool}
    (hCov : isCoveredForG1 s c) :
    isCoveredForG1 { s with
      cardTable := if b then updC s.cardTable k (casDemoteYoungOnly (s.cardTable k))
                   else s.cardTable } c := by
  rcases hCov with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact Or.inl h1
  · exact Or.inr (Or.inl (by
      dsimp only
      split
      · by_cases hEq : c = k
        · subst hEq; simp [updC, casDemote_eq_dirty_of_dirty h2]
        · simp [updC, hEq, h2]
      · exact h2))
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))

private theorem youngCov_lift_updCardTable_ne {s : State} {c : CardId} (k : CardId) (v : CardVal)
    (hNe : c ≠ k) (hYC : isYoungCovered s c) :
    ((updC s.cardTable k v c).isNonZero = true ∨
     (s.cardSnapshot c).isNonZero = true ∨
     (s.snapYoungConsumed = false ∧ (s.oldGroupCardSnapshot c).isNonZero = true) ∨
     (s.oldGroupDrainCards c).isNonZero = true) := by
  rcases hYC with h1 | h2 | h3 | h4
  · exact Or.inl (by simp [updC, hNe, h1])
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

private theorem youngCov_after_initGroup {s : State} {c : CardId}
    (hSnapC : s.cardSnapshot c = .clean)
    (hOldSnapC : s.oldGroupCardSnapshot c = .clean)
    (hDrainC : s.oldGroupDrainCards c = .clean)
    (hYC : isYoungCovered s c) :
    ((s.oldGroupCardSnapshot c).isNonZero = true ∨
     (s.cardSnapshot c).isNonZero = true ∨
     (false = false ∧ (s.cardTable c).isNonZero = true) ∨
     (s.oldGroupDrainCards c).isNonZero = true) := by
  rcases hYC with h1 | h2 | ⟨_, h3⟩ | h4
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩))
  · rw [hSnapC] at h2; cases h2
  · rw [hOldSnapC] at h3; cases h3
  · rw [hDrainC] at h4; cases h4

private theorem youngCov_after_finishGroup {s : State} {c : CardId}
    (hSnapC : s.cardSnapshot c = .clean)
    (hDrainC : s.oldGroupDrainCards c = .clean)
    (hYC : isYoungCovered s c) :
    ((s.oldGroupDrainCards c).isNonZero = true ∨
     (s.cardSnapshot c).isNonZero = true ∨
     (s.snapYoungConsumed = false ∧ (s.oldGroupCardSnapshot c).isNonZero = true) ∨
     (s.cardTable c).isNonZero = true) := by
  rcases hYC with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inr (Or.inr h1))
  · rw [hSnapC] at h2; cases h2
  · exact Or.inr (Or.inr (Or.inl h3))
  · rw [hDrainC] at h4; cases h4

private theorem youngCov_after_merge {s : State} {c : CardId}
    (hSnapC : s.cardSnapshot c = .clean)
    (hYC : isYoungCovered s c) :
    ((if (s.oldGroupDrainCards c).isNonZero ||
         (!s.snapYoungConsumed && (s.oldGroupCardSnapshot c).isNonZero)
      then casDemoteYoungOnly (s.cardTable c)
      else s.cardTable c).isNonZero = true) := by
  rcases hYC with h1 | h2 | ⟨hUn, h3⟩ | h4
  · split
    · exact casDemote_isNonZero _
    · exact h1
  · rw [hSnapC] at h2; cases h2
  · simp [hUn, h3, casDemote_isNonZero]
  · simp [h4, casDemote_isNonZero]

private theorem youngCov_after_youngInit {s : State} {c : CardId}
    (hSnapC : s.cardSnapshot c = .clean)
    (hYC : isYoungCovered s c) :
    ((s.cardSnapshot c).isNonZero = true ∨
     (s.cardTable c).isNonZero = true ∨
     (s.snapYoungConsumed = false ∧ (s.oldGroupCardSnapshot c).isNonZero = true) ∨
     (s.oldGroupDrainCards c).isNonZero = true) := by
  rcases hYC with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inl h1)
  · rw [hSnapC] at h2; cases h2
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

private theorem youngCov_after_youngEvac {s : State} {c : CardId}
    (hHasY : cardHasOldToYoung s c = true)
    (hDrainC : s.oldGroupDrainCards c = .clean)
    (hYC : isYoungCovered s c) :
    ((if cardHasOldToYoung s c && youngScansCard s c
      then casDemoteYoungOnly (s.cardTable c)
      else s.cardTable c).isNonZero = true) := by
  rcases hYC with h1 | h2 | ⟨hUn, h3⟩ | h4
  · split
    · exact casDemote_isNonZero _
    · exact h1
  · have hScan : youngScansCard s c = true := by simp [youngScansCard, h2]
    simp [hHasY, hScan, casDemote_isNonZero]
  · have hScan : youngScansCard s c = true := by simp [youngScansCard, hUn, h3]
    simp [hHasY, hScan, casDemote_isNonZero]
  · rw [hDrainC] at h4; cases h4

theorem step_preserves_indInv {s s' : State} (h : IndInv s) (hStep : Step s s') :
    IndInv s' := by
  cases hStep with
  | mutatorWriteFutureG1 hBefore =>
    have hNotDone : s.phase ≠ .g1Merge ∧ s.phase ≠ .done := by
      rcases hBefore with hp | hp | hp | hp <;> simp [hp]
    have hNotG1 : s.phase ≠ .g1Active := by
      rcases hBefore with hp | hp | hp | hp <;> simp [hp]
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true =>
        rcases h.g1ReclPhase hr with h1 | h1
        · exact absurd h1 hNotDone.1
        · exact absurd h1 hNotDone.2
    refine { h with
      inv1 := ?_
      inv2 := ⟨youngCov_lift_updCardTable_ne .cMut .dirty (by decide) h.inv2.1,
               fun hg => youngCov_lift_updCardTable_ne .cMut .dirty (by decide) (h.inv2.2.1 hg),
               fun hl => youngCov_lift_updCardTable_ne .cMut .dirty (by decide) (h.inv2.2.2 hl)⟩
      inv3 := h.inv3
      inv4 := h.inv4
      cYoungNoG1Ref := by simp [updC, h.cYoungNoG1Ref]
      g1ActiveCoveredDirect := fun hc => absurd hc hNotG1
      cYoungDemotedG0 := fun hc => by simpa [updC] using h.cYoungDemotedG0 hc
      cYoungDemotedM0 := fun hc => by simpa [updC] using h.cYoungDemotedM0 hc
      cYoungDemotedBG := fun hc => by simpa [updC] using h.cYoungDemotedBG hc
      cYoungDemotedG1 := fun hc => absurd hc hNotG1 }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro _
        refine ⟨fun ⟨hg1, _⟩ => absurd hg1 hNotG1, hNotDone, ?_⟩
        exact Or.inr (Or.inl (by simp [updC]))
      · intro hPr
        have hOrig := h.inv1.2.2.1 (by simpa [updC] using hPr)
        exact ⟨hOrig.1, hOrig.2.1, cov_lift_updCardTable (by decide) hOrig.2.2⟩
      · intro hg0 hr0
        have hOrig := h.inv1.2.2.2.1 hg0 (by simpa [updC] using hr0)
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with hAct | hCov
        · exact Or.inl hAct
        · exact Or.inr (cov_lift_updCardTable (by decide) hCov)
      · intro hg0To hrTo
        have hOrig := h.inv1.2.2.2.2 hg0To (by simpa [updC] using hrTo)
        exact ⟨hOrig.1, hOrig.2.1, cov_lift_updCardTable (by decide) hOrig.2.2⟩

  | mutatorWriteG1NewDuringG1 hPh =>
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true => rcases h.g1ReclPhase hr with h1 | h1 <;> (rw [hPh] at h1; cases h1)
    refine { h with
      inv1 := ?_
      inv2 := ⟨youngCov_lift_updCardTable_ne .cMut .dirty (by decide) h.inv2.1,
               fun hg => youngCov_lift_updCardTable_ne .cMut .dirty (by decide) (h.inv2.2.1 hg),
               fun hl => youngCov_lift_updCardTable_ne .cMut .dirty (by decide) (h.inv2.2.2 hl)⟩
      inv3 := h.inv3
      inv4 := h.inv4
      cYoungNoG1Ref := by simp [updC, h.cYoungNoG1Ref]
      g1ActiveCoveredDirect := fun hp c hC hRef => by
        rcases hC with rfl | rfl | ⟨rfl, hg0⟩ | ⟨rfl, hg0To⟩
        · simp [updC] at hRef
        · exact h.g1ActiveCoveredDirect hp .cPromo (Or.inr (Or.inl rfl)) (by simpa [updC] using hRef)
        · exact h.g1ActiveCoveredDirect hp .cG0 (Or.inr (Or.inr (Or.inl ⟨rfl, hg0⟩))) (by simpa [updC] using hRef)
        · exact h.g1ActiveCoveredDirect hp .cG0To (Or.inr (Or.inr (Or.inr ⟨rfl, hg0To⟩))) (by simpa [updC] using hRef)
      cYoungDemotedG0 := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedM0 := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedBG := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedG1 := fun hp => by simpa [updC] using h.cYoungDemotedG1 hp }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro hMut; simp [updC] at hMut
      · intro hPr
        have hOrig := h.inv1.2.2.1 (by simpa [updC] using hPr)
        exact ⟨hOrig.1, hOrig.2.1, cov_lift_updCardTable (by decide) hOrig.2.2⟩
      · intro hg0 hr0
        have hOrig := h.inv1.2.2.2.1 hg0 (by simpa [updC] using hr0)
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with hAct | hCov
        · exact Or.inl hAct
        · exact Or.inr (cov_lift_updCardTable (by decide) hCov)
      · intro hg0To hrTo
        have hOrig := h.inv1.2.2.2.2 hg0To (by simpa [updC] using hrTo)
        exact ⟨hOrig.1, hOrig.2.1, cov_lift_updCardTable (by decide) hOrig.2.2⟩

  | initGroup0STW hPh hY =>
    have hIdle := h.inv3.2.1 (Or.inl hPh)
    have hSnapC := h.inv3.1 hY
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true => rcases h.g1ReclPhase hr with h1 | h1 <;> (rw [hPh] at h1; cases h1)
    refine { h with
      inv1 := ?_
      inv2 := ⟨youngCov_after_initGroup (hSnapC .cYoung) (hIdle.1 .cYoung) (hIdle.2.1 .cYoung) h.inv2.1,
               fun hg => youngCov_after_initGroup (hSnapC .cG0ToY) (hIdle.1 .cG0ToY) (hIdle.2.1 .cG0ToY) (h.inv2.2.1 hg),
               fun hl => youngCov_after_initGroup (hSnapC .cLateY) (hIdle.1 .cLateY) (hIdle.2.1 .cLateY) (h.inv2.2.2 hl)⟩
      inv3 := ⟨fun _ => hSnapC, (by intro hc; rcases hc with hc | hc | hc <;> cases hc),
               fun _ => hIdle.2.1⟩
      inv5 := Nat.zero_le 1
      snapScansZeroIfUncons := fun _ _ => rfl
      g1ReclPhase := by intro hr; rw [hNoRecl] at hr; cases hr
      g0AbsentPhase := fun hg0 => by
        rcases h.g0AbsentPhase hg0 with hp | hp | hp | hp | hp <;> (rw [hPh] at hp; cases hp)
      ygcOnlyAllowed := by intro hc; rw [hY] at hc; cases hc
      g1ActiveCoveredDirect := by intro hc; cases hc
      cYoungDemotedG0 := fun _ =>
        ⟨(by dsimp only; rw [hIdle.1 .cYoung]; decide),
         (by dsimp only; rw [hSnapC .cYoung]; decide),
         hIdle.2.2.1 .cYoung⟩
      cYoungDemotedM0 := by intro hc; cases hc
      cYoungDemotedBG := by intro hc; cases hc
      cYoungDemotedG1 := by intro hc; cases hc }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro hMut
        have hCov := (h.inv1.2.1 hMut).2.2
        refine ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨hp, _⟩ | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl h2⟩)))))
        · rw [hSnapC .cMut] at h3; cases h3
        · rw [hIdle.2.1 .cMut] at h4; cases h4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr h5⟩)))))
        · rw [hPh] at hp; cases hp
        · rw [hPh] at hp; cases hp
      · intro hPr
        have hCov := (h.inv1.2.2.1 hPr).2.2
        refine ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨hp, _⟩ | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl h2⟩)))))
        · rw [hSnapC .cPromo] at h3; cases h3
        · rw [hIdle.2.1 .cPromo] at h4; cases h4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr h5⟩)))))
        · rw [hPh] at hp; cases hp
        · rw [hPh] at hp; cases hp
      · intro _ _
        exact ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, Or.inl rfl⟩
      · intro hg0To hrTo
        have hCov := (h.inv1.2.2.2.2 hg0To hrTo).2.2
        refine ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨hp, _⟩ | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl h2⟩)))))
        · rw [hSnapC .cG0To] at h3; cases h3
        · rw [hIdle.2.1 .cG0To] at h4; cases h4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr h5⟩)))))
        · rw [hPh] at hp; cases hp
        · rw [hPh] at hp; cases hp

  | group0EvacCopy hPh hY hNotCreated hNotScanned =>
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true => rcases h.g1ReclPhase hr with h1 | h1 <;> (rw [hPh] at h1; cases h1)
    have hLiftYC : ∀ c, c ≠ .cG0To → isYoungCovered s c →
        isYoungCovered { s with
          g0ToCreated := true
          slotRef := updC s.slotRef .cG0To (s.slotRef .cG0)
          oldGroupCardSnapshot := updC s.oldGroupCardSnapshot .cG0To .dirty
          cardTable := if s.snapYoungConsumed
                       then updC s.cardTable .cG0To (casDemoteYoungOnly (s.cardTable .cG0To))
                       else s.cardTable } c := by
      intro c hNe hYC
      rcases hYC with h1 | h2 | ⟨hUn, h3⟩ | h4
      · exact Or.inl (by dsimp only; split <;> simp [updC, hNe, h1])
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨hUn, by simp [updC, hNe, h3]⟩))
      · exact Or.inr (Or.inr (Or.inr h4))
    refine { h with
      inv1 := ?_
      inv2 := ⟨hLiftYC .cYoung (by decide) h.inv2.1,
               fun hg => hLiftYC .cG0ToY (by decide) (h.inv2.2.1 hg),
               fun hl => hLiftYC .cLateY (by decide) (h.inv2.2.2 hl)⟩
      inv3 := ⟨h.inv3.1,
               (by intro hc; rcases hc with hc | hc | hc <;> (rw [hPh] at hc; cases hc)),
               h.inv3.2.2⟩
      cYoungNoG1Ref := by simp [updC, h.cYoungNoG1Ref]
      g1ActiveCoveredDirect := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedG0 := fun hp =>
        let hd := h.cYoungDemotedG0 hp
        ⟨(by dsimp only; split <;> simp [updC, hd.1]), hd.2.1, hd.2.2⟩
      cYoungDemotedM0 := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedBG := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedG1 := fun hc => by rw [hPh] at hc; cases hc }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro hMut
        have hOrig := h.inv1.2.1 (by simpa [updC] using hMut)
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with h1 | h2 | h3 | h4 | h5 | ⟨hp, hs, h6⟩ | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl (by dsimp only; split <;> simp [updC, h2]))
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hs, by
            rcases h6 with ha | hb
            · exact Or.inl (by simp [updC, ha])
            · exact Or.inr hb⟩)))))
        · rw [hPh] at hp; cases hp
      · intro hPr
        have hOrig := h.inv1.2.2.1 (by simpa [updC] using hPr)
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with h1 | h2 | h3 | h4 | h5 | ⟨hp, hs, h6⟩ | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl (by dsimp only; split <;> simp [updC, h2]))
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hs, by
            rcases h6 with ha | hb
            · exact Or.inl (by simp [updC, ha])
            · exact Or.inr hb⟩)))))
        · rw [hPh] at hp; cases hp
      · intro _ _
        exact ⟨(by intro ⟨hc, _⟩; rw [hPh] at hc; cases hc),
               ⟨(by rw [hPh]; decide), (by rw [hPh]; decide)⟩, Or.inl hPh⟩
      · intro _ _
        refine ⟨(by intro ⟨hc, _⟩; rw [hPh] at hc; cases hc),
                ⟨(by rw [hPh]; decide), (by rw [hPh]; decide)⟩, ?_⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hPh, hNotScanned, Or.inl (by simp [updC])⟩)))))

  | group0EvacCopyWithYoung hPh hY hNotCreated hNotScanned =>
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true => rcases h.g1ReclPhase hr with h1 | h1 <;> (rw [hPh] at h1; cases h1)
    have hLiftCov : ∀ c, c ≠ .cG0ToY → isCoveredForG1 s c →
        isCoveredForG1 { s with
          g0ToYCreated := true
          oldGroupCardSnapshot := updC s.oldGroupCardSnapshot .cG0ToY .dirty
          cardTable := if s.snapYoungConsumed
                       then updC s.cardTable .cG0ToY (casDemoteYoungOnly (s.cardTable .cG0ToY))
                       else s.cardTable } c := by
      intro c hNe hCov
      rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨hp, hs, h6⟩ | ⟨hp, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (by dsimp only; split <;> simp [updC, hNe, h2]))
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hs, by
          rcases h6 with ha | hb
          · exact Or.inl (by simp [updC, hNe, ha])
          · exact Or.inr hb⟩)))))
      · rw [hPh] at hp; cases hp
    have hLiftYC : ∀ c, c ≠ .cG0ToY → isYoungCovered s c →
        isYoungCovered { s with
          g0ToYCreated := true
          oldGroupCardSnapshot := updC s.oldGroupCardSnapshot .cG0ToY .dirty
          cardTable := if s.snapYoungConsumed
                       then updC s.cardTable .cG0ToY (casDemoteYoungOnly (s.cardTable .cG0ToY))
                       else s.cardTable } c := by
      intro c hNe hYC
      rcases hYC with h1 | h2 | ⟨hUn, h3⟩ | h4
      · exact Or.inl (by dsimp only; split <;> simp [updC, hNe, h1])
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨hUn, by simp [updC, hNe, h3]⟩))
      · exact Or.inr (Or.inr (Or.inr h4))
    refine { h with
      inv1 := ?_
      inv2 := ⟨hLiftYC .cYoung (by decide) h.inv2.1,
               fun _ => by
                 cases hc : s.snapYoungConsumed with
                 | true => exact Or.inl (by dsimp only; simp [hc, updC, casDemote_isNonZero])
                 | false => exact Or.inr (Or.inr (Or.inl ⟨rfl, by simp [updC]; decide⟩)),
               fun hl => hLiftYC .cLateY (by decide) (h.inv2.2.2 hl)⟩
      inv3 := ⟨h.inv3.1,
               (by intro hc; rcases hc with hc | hc | hc <;> (rw [hPh] at hc; cases hc)),
               h.inv3.2.2⟩
      g1ActiveCoveredDirect := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedG0 := fun hp =>
        let hd := h.cYoungDemotedG0 hp
        ⟨(by dsimp only; split <;> simp [updC, hd.1]), hd.2.1, hd.2.2⟩
      cYoungDemotedM0 := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedBG := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedG1 := fun hc => by rw [hPh] at hc; cases hc }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro hMut
        have hOrig := h.inv1.2.1 hMut
        exact ⟨hOrig.1, hOrig.2.1, hLiftCov .cMut (by decide) hOrig.2.2⟩
      · intro hPr
        have hOrig := h.inv1.2.2.1 hPr
        exact ⟨hOrig.1, hOrig.2.1, hLiftCov .cPromo (by decide) hOrig.2.2⟩
      · intro _ _
        exact ⟨(by intro ⟨hc, _⟩; rw [hPh] at hc; cases hc),
               ⟨(by rw [hPh]; decide), (by rw [hPh]; decide)⟩, Or.inl hPh⟩
      · intro hg0To hrTo
        have hOrig := h.inv1.2.2.2.2 hg0To hrTo
        exact ⟨hOrig.1, hOrig.2.1, hLiftCov .cG0To (by decide) hOrig.2.2⟩

  | group0Phase43LateCopyWithYoung hPh hY hNotCreated hNotScanned =>
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true => rcases h.g1ReclPhase hr with h1 | h1 <;> (rw [hPh] at h1; cases h1)
    refine { h with
      inv1 := ?_
      inv2 := ⟨youngCov_lift_updCardTable_ne .cLateY (casDemoteYoungOnly (s.cardTable .cLateY)) (by decide) h.inv2.1,
               fun hg => youngCov_lift_updCardTable_ne .cLateY (casDemoteYoungOnly (s.cardTable .cLateY)) (by decide) (h.inv2.2.1 hg),
               fun _ => Or.inl (by simp [updC, casDemote_isNonZero])⟩
      inv3 := h.inv3
      g1ActiveCoveredDirect := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedG0 := fun hp => by simpa [updC] using h.cYoungDemotedG0 hp
      cYoungDemotedM0 := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedBG := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedG1 := fun hc => by rw [hPh] at hc; cases hc }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro hMut
        have hOrig := h.inv1.2.1 hMut
        exact ⟨hOrig.1, hOrig.2.1, cov_lift_updCardTable (by decide) hOrig.2.2⟩
      · intro hPr
        have hOrig := h.inv1.2.2.1 hPr
        exact ⟨hOrig.1, hOrig.2.1, cov_lift_updCardTable (by decide) hOrig.2.2⟩
      · intro _ _
        exact ⟨(by intro ⟨hc, _⟩; rw [hPh] at hc; cases hc),
               ⟨(by rw [hPh]; decide), (by rw [hPh]; decide)⟩, Or.inl hPh⟩
      · intro hg0To hrTo
        have hOrig := h.inv1.2.2.2.2 hg0To hrTo
        exact ⟨hOrig.1, hOrig.2.1, cov_lift_updCardTable (by decide) hOrig.2.2⟩

  | pinGroup0MidEvac hPh =>
    exact { h with }

  | group0UpdateAndDemote hPh hY hNot hEvacDone =>
    have hSnapC := h.inv3.1 hY
    have hDrainC := h.inv3.2.2 (Or.inl hPh)
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true => rcases h.g1ReclPhase hr with h1 | h1 <;> (rw [hPh] at h1; cases h1)
    have hLiftYC : ∀ c, (c == .cMut || c == .cG0To || c == .cPromo) = false →
        isYoungCovered s c →
        isYoungCovered { s with
          g0Scanned := true
          groupRSet1 := fun x =>
            if (x = .cMut ∨ x = .cG0To ∨ x = .cPromo) ∧
               (s.oldGroupCardSnapshot x = .dirty ∨ s.oldGroupDeltaSnap x = true) ∧
               s.slotRef x = .toG1Old
            then true else s.groupRSet1 x
          oldGroupCardSnapshot := fun x =>
            if !s.snapYoungConsumed &&
               (x == .cMut || x == .cG0To || x == .cPromo) &&
               (s.oldGroupCardSnapshot x == .dirty || s.oldGroupDeltaSnap x)
            then .clean else s.oldGroupCardSnapshot x } c := by
      intro c hNotP hYC
      rcases hYC with h1 | h2 | ⟨hUn, h3⟩ | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨hUn, by dsimp only; simp [hNotP, h3]⟩))
      · exact Or.inr (Or.inr (Or.inr h4))
    refine { h with
      inv1 := ?_
      inv2 := ⟨hLiftYC .cYoung rfl h.inv2.1,
               fun hg => hLiftYC .cG0ToY rfl (h.inv2.2.1 hg),
               fun hl => hLiftYC .cLateY rfl (h.inv2.2.2 hl)⟩
      inv3 := ⟨h.inv3.1,
               (by intro hc; rcases hc with hc | hc | hc <;> (rw [hPh] at hc; cases hc)),
               h.inv3.2.2⟩
      cYoungNoRSet1 := by simp [h.cYoungNoRSet1]
      g1ActiveCoveredDirect := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedG1 := fun hc => by rw [hPh] at hc; cases hc }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro hMut
        have hCov := (h.inv1.2.1 hMut).2.2
        refine ⟨(by intro ⟨hc, _⟩; rw [hPh] at hc; cases hc),
                ⟨(by rw [hPh]; decide), (by rw [hPh]; decide)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨_, _, h6⟩ | ⟨hp, _⟩
        · exact Or.inl (by simp [h1])
        · exact Or.inr (Or.inl h2)
        · rw [hSnapC .cMut] at h3; cases h3
        · rw [hDrainC .cMut] at h4; cases h4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inl (by dsimp only at hMut; rcases h6 with h6 | h6 <;> simp [h6, hMut])
        · rw [hPh] at hp; cases hp
      · intro hPr
        have hCov := (h.inv1.2.2.1 hPr).2.2
        refine ⟨(by intro ⟨hc, _⟩; rw [hPh] at hc; cases hc),
                ⟨(by rw [hPh]; decide), (by rw [hPh]; decide)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨_, _, h6⟩ | ⟨hp, _⟩
        · exact Or.inl (by simp [h1])
        · exact Or.inr (Or.inl h2)
        · rw [hSnapC .cPromo] at h3; cases h3
        · rw [hDrainC .cPromo] at h4; cases h4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inl (by dsimp only at hPr; rcases h6 with h6 | h6 <;> simp [h6, hPr])
        · rw [hPh] at hp; cases hp
      · intro _ _
        exact ⟨(by intro ⟨hc, _⟩; rw [hPh] at hc; cases hc),
               ⟨(by rw [hPh]; decide), (by rw [hPh]; decide)⟩, Or.inl hPh⟩
      · intro hg0To hrTo
        have hCov := (h.inv1.2.2.2.2 hg0To hrTo).2.2
        refine ⟨(by intro ⟨hc, _⟩; rw [hPh] at hc; cases hc),
                ⟨(by rw [hPh]; decide), (by rw [hPh]; decide)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨_, _, h6⟩ | ⟨hp, _⟩
        · exact Or.inl (by simp [h1])
        · exact Or.inr (Or.inl h2)
        · rw [hSnapC .cG0To] at h3; cases h3
        · rw [hDrainC .cG0To] at h4; cases h4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inl (by dsimp only at hrTo; rcases h6 with h6 | h6 <;> simp [h6, hrTo])
        · rw [hPh] at hp; cases hp

  | finishGroup0STW hPh hY hScan =>
    have hSnapC := h.inv3.1 hY
    have hDrainC := h.inv3.2.2 (Or.inl hPh)
    have hDemG0 := h.cYoungDemotedG0 hPh
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true => rcases h.g1ReclPhase hr with h1 | h1 <;> (rw [hPh] at h1; cases h1)
    refine { h with
      inv1 := ?_
      inv2 := ⟨youngCov_after_finishGroup (hSnapC .cYoung) (hDrainC .cYoung) h.inv2.1,
               fun hg => youngCov_after_finishGroup (hSnapC .cG0ToY) (hDrainC .cG0ToY) (h.inv2.2.1 hg),
               fun hl => youngCov_after_finishGroup (hSnapC .cLateY) (hDrainC .cLateY) (h.inv2.2.2 hl)⟩
      inv3 := ⟨fun _ => hSnapC,
               (by intro hc; rcases hc with hc | hc | hc <;> cases hc),
               (by intro hc; rcases hc with hc | hc <;> cases hc)⟩
      snapScansZeroIfUncons := fun hp _ => by rcases hp with hp | hp <;> cases hp
      g1ReclPhase := by intro hr; rw [hNoRecl] at hr; cases hr
      g0AbsentPhase := fun _ => Or.inl rfl
      ygcOnlyAllowed := by intro hc; rw [hY] at hc; cases hc
      g1ActiveCoveredDirect := by intro hc; cases hc
      cYoungDemotedG0 := by intro hc; cases hc
      cYoungDemotedM0 := fun _ =>
        ⟨(by dsimp only; rw [hDrainC .cYoung]; decide),
         hDemG0.2.1,
         hDemG0.1,
         (by dsimp only; cases hp : s.g0Pinned <;> simp [updC, hDemG0.2.2])⟩
      cYoungDemotedBG := by intro hc; cases hc
      cYoungDemotedG1 := by intro hc; cases hc }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro hMut
        have hCov := (h.inv1.2.1 hMut).2.2
        refine ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨_, hS, _⟩ | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
        · rw [hSnapC .cMut] at h3; cases h3
        · rw [hDrainC .cMut] at h4; cases h4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by cases s.g0Pinned <;> simp [updC, h5])))))
        · rw [hScan] at hS; cases hS
        · rw [hPh] at hp; cases hp
      · intro hPr
        have hCov := (h.inv1.2.2.1 hPr).2.2
        refine ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨_, hS, _⟩ | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
        · rw [hSnapC .cPromo] at h3; cases h3
        · rw [hDrainC .cPromo] at h4; cases h4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by cases s.g0Pinned <;> simp [updC, h5])))))
        · rw [hScan] at hS; cases hS
        · rw [hPh] at hp; cases hp
      · intro hg0 _
        dsimp only at hg0
        refine ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by dsimp only; simp [hg0, updC]))))))
      · intro hg0To hrTo
        have hCov := (h.inv1.2.2.2.2 hg0To hrTo).2.2
        refine ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨_, hS, _⟩ | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
        · rw [hSnapC .cG0To] at h3; cases h3
        · rw [hDrainC .cG0To] at h4; cases h4
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by cases s.g0Pinned <;> simp [updC, h5])))))
        · rw [hScan] at hS; cases hS
        · rw [hPh] at hp; cases hp

  | mergeCardsAfterG0 hPh hY =>
    have hSnapC := h.inv3.1 hY
    have hDemM0 := h.cYoungDemotedM0 hPh
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true => rcases h.g1ReclPhase hr with h1 | h1 <;> (rw [hPh] at h1; cases h1)
    have hDrainYNotDirty : (s.oldGroupDrainCards .cYoung == .dirty) = false := by
      cases hv : s.oldGroupDrainCards .cYoung with
      | clean => rfl
      | dirty => exact absurd hv hDemM0.2.2.1
      | youngOnly => rfl
    refine { h with
      inv1 := ?_
      inv2 := ⟨Or.inl (youngCov_after_merge (hSnapC .cYoung) h.inv2.1),
               fun hg => Or.inl (youngCov_after_merge (hSnapC .cG0ToY) (h.inv2.2.1 hg)),
               fun hl => Or.inl (youngCov_after_merge (hSnapC .cLateY) (h.inv2.2.2 hl))⟩
      inv3 := ⟨fun _ => hSnapC,
               fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
               by intro hc; rcases hc with hc | hc <;> cases hc⟩
      snapScansZeroIfUncons := fun hp _ => by rcases hp with hp | hp <;> cases hp
      g1ReclPhase := by intro hr; rw [hNoRecl] at hr; cases hr
      g0AbsentPhase := fun _ => Or.inr (Or.inl rfl)
      ygcOnlyAllowed := by intro hc; rw [hY] at hc; cases hc
      g1ActiveCoveredDirect := by intro hc; cases hc
      cYoungDemotedG0 := by intro hc; cases hc
      cYoungDemotedM0 := by intro hc; cases hc
      cYoungDemotedBG := fun _ =>
        ⟨(by
           dsimp only
           split
           · exact casDemote_ne_dirty hDemM0.1
           · exact hDemM0.1),
         hDemM0.2.1,
         (by simp [hDemM0.2.2.2, hDrainYNotDirty])⟩
      cYoungDemotedG1 := by intro hc; cases hc }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro hMut
        have hCov := (h.inv1.2.1 hMut).2.2
        refine ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨hp, _⟩ | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl (by dsimp only; split; exact casDemote_eq_dirty_of_dirty h2; exact h2))
        · rw [hSnapC .cMut] at h3; cases h3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h4])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h5])))))
        · rw [hPh] at hp; cases hp
        · rw [hPh] at hp; cases hp
      · intro hPr
        have hCov := (h.inv1.2.2.1 hPr).2.2
        refine ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨hp, _⟩ | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl (by dsimp only; split; exact casDemote_eq_dirty_of_dirty h2; exact h2))
        · rw [hSnapC .cPromo] at h3; cases h3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h4])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h5])))))
        · rw [hPh] at hp; cases hp
        · rw [hPh] at hp; cases hp
      · intro hg0 hr0
        have hOrig := h.inv1.2.2.2.1 hg0 hr0
        refine ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, Or.inr ?_⟩
        rcases hOrig.2.2 with hAct | hCov
        · rw [hPh] at hAct; cases hAct
        · rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨hp, _⟩ | ⟨hp, _⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl (by dsimp only; split; exact casDemote_eq_dirty_of_dirty h2; exact h2))
          · rw [hSnapC .cG0] at h3; cases h3
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h4])))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h5])))))
          · rw [hPh] at hp; cases hp
          · rw [hPh] at hp; cases hp
      · intro hg0To hrTo
        have hCov := (h.inv1.2.2.2.2 hg0To hrTo).2.2
        refine ⟨(by intro ⟨hc, _⟩; cases hc), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨hp, _⟩ | ⟨hp, _⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl (by dsimp only; split; exact casDemote_eq_dirty_of_dirty h2; exact h2))
        · rw [hSnapC .cG0To] at h3; cases h3
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h4])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h5])))))
        · rw [hPh] at hp; cases hp
        · rw [hPh] at hp; cases hp

  | youngInitSTW hPh hY =>
    have hSnapC := h.inv3.1 hY
    have hNotM0 : s.phase ≠ .g0Merge := by
      rcases hPh with hp | hp | hp | hp <;> simp [hp]
    refine { h with
      inv1 := ?_
      inv2 := ⟨youngCov_after_youngInit (hSnapC .cYoung) h.inv2.1,
               fun hg => youngCov_after_youngInit (hSnapC .cG0ToY) (h.inv2.2.1 hg),
               fun hl => youngCov_after_youngInit (hSnapC .cLateY) (h.inv2.2.2 hl)⟩
      inv3 := ⟨(by intro hc; cases hc), h.inv3.2.1, h.inv3.2.2⟩
      ygcOnlyAllowed := fun _ => hPh
      g1ActiveCoveredDirect := h.g1ActiveCoveredDirect
      cYoungDemotedG0 := fun hp =>
        let hd := h.cYoungDemotedG0 hp
        ⟨(by dsimp only; rw [hSnapC .cYoung]; decide), hd.1, hd.2.2⟩
      cYoungDemotedM0 := fun hp => absurd hp hNotM0
      cYoungDemotedBG := fun hp =>
        let hd := h.cYoungDemotedBG hp
        ⟨(by dsimp only; rw [hSnapC .cYoung]; decide), hd.1, hd.2.2⟩
      cYoungDemotedG1 := fun hp =>
        let hd := h.cYoungDemotedG1 hp
        ⟨(by dsimp only; rw [hSnapC .cYoung]; decide), hd.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩ }
    · refine ⟨h.inv1.1, ?_, ?_, ?_, ?_⟩
      · intro hMut
        have hOrig := h.inv1.2.1 hMut
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with h1 | h2 | h3 | h4 | h5 | h6 | h7
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h2))
        · rw [hSnapC .cMut] at h3; cases h3
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
      · intro hPr
        have hOrig := h.inv1.2.2.1 hPr
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with h1 | h2 | h3 | h4 | h5 | h6 | h7
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h2))
        · rw [hSnapC .cPromo] at h3; cases h3
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
      · intro hg0 hr0
        have hOrig := h.inv1.2.2.2.1 hg0 hr0
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with hAct | hCov
        · exact Or.inl hAct
        · exact Or.inr (by
            rcases hCov with h1 | h2 | h3 | h4 | h5 | h6 | h7
            · exact Or.inl h1
            · exact Or.inr (Or.inr (Or.inl h2))
            · rw [hSnapC .cG0] at h3; cases h3
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))))
      · intro hg0To hrTo
        have hOrig := h.inv1.2.2.2.2 hg0To hrTo
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with h1 | h2 | h3 | h4 | h5 | h6 | h7
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inl h2))
        · rw [hSnapC .cG0To] at h3; cases h3
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))

  | youngSkipCSetZero _ _ =>
    exact h

  | youngPromoteToG1InPreG0 hPh hY _ =>
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true => rcases h.g1ReclPhase hr with h1 | h1 <;> (rw [hPh] at h1; cases h1)
    have liftOldDelta : ∀ c, c ≠ .cPromo → isCoveredForG1 s c →
        isCoveredForG1 { s with
          slotRef := updC s.slotRef .cPromo .toG1Old
          oldDeltaCards := updC s.oldDeltaCards .cPromo true } c := by
      intro c hNe hCov
      rcases hCov with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [updC, hNe, h5])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
    refine { h with
      inv1 := ?_
      cYoungNoG1Ref := by simp [updC, h.cYoungNoG1Ref]
      g1ActiveCoveredDirect := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedG0 := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedM0 := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedBG := fun hc => by rw [hPh] at hc; cases hc
      cYoungDemotedG1 := fun hc => by rw [hPh] at hc; cases hc }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro hMut
        have hOrig := h.inv1.2.1 (by simpa [updC] using hMut)
        exact ⟨hOrig.1, hOrig.2.1, liftOldDelta .cMut (by decide) hOrig.2.2⟩
      · intro _
        refine ⟨(by intro ⟨hc, _⟩; rw [hPh] at hc; cases hc),
                ⟨(by rw [hPh]; decide), (by rw [hPh]; decide)⟩, ?_⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [updC])))))
      · intro hg0 hr0
        have hOrig := h.inv1.2.2.2.1 hg0 (by simpa [updC] using hr0)
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with hAct | hCov
        · exact Or.inl hAct
        · exact Or.inr (liftOldDelta .cG0 (by decide) hCov)
      · intro hg0To hrTo
        have hOrig := h.inv1.2.2.2.2 hg0To (by simpa [updC] using hrTo)
        exact ⟨hOrig.1, hOrig.2.1, liftOldDelta .cG0To (by decide) hOrig.2.2⟩

  | youngEvacAndFinish hY =>
    have hPh := h.ygcOnlyAllowed hY
    have hNotM0 : s.phase ≠ .g0Merge := by
      rcases hPh with hp | hp | hp | hp <;> simp [hp]
    have hDrainClean : ∀ c, s.oldGroupDrainCards c = .clean := by
      intro c
      rcases hPh with hp | hp | hp | hp
      · exact (h.inv3.2.1 (Or.inl hp)).2.1 c
      · exact h.inv3.2.2 (Or.inl hp) c
      · exact (h.inv3.2.1 (Or.inr (Or.inl hp))).2.1 c
      · exact h.inv3.2.2 (Or.inr hp) c
    have hCardPresDirty : ∀ c, s.cardTable c = .dirty →
        (if cardHasOldToYoung s c && youngScansCard s c
         then casDemoteYoungOnly (s.cardTable c) else s.cardTable c) = .dirty := by
      intro c hd
      split
      · exact casDemote_eq_dirty_of_dirty hd
      · exact hd
    have hCardPresNotDirty : ∀ c, s.cardTable c ≠ .dirty →
        (if cardHasOldToYoung s c && youngScansCard s c
         then casDemoteYoungOnly (s.cardTable c) else s.cardTable c) ≠ .dirty := by
      intro c hnd
      split
      · exact casDemote_ne_dirty hnd
      · exact hnd
    have hInv5' :
        (if (s.phase == .g0Active || s.phase == .g1Active) && !s.snapYoungConsumed
         then s.snapYoungScansInGroup + 1 else s.snapYoungScansInGroup) ≤ 1 := by
      split
      · rename_i hCond
        have hParts : (s.phase = .g0Active ∨ s.phase = .g1Active) ∧
                      s.snapYoungConsumed = false := by
          cases hp : s.phase <;> cases hc : s.snapYoungConsumed <;> simp [hp, hc] at hCond
          · exact ⟨Or.inl rfl, rfl⟩
          · exact ⟨Or.inr rfl, rfl⟩
        rw [h.snapScansZeroIfUncons hParts.1 hParts.2]
        exact Nat.le_refl 1
      · exact h.inv5
    have hIdleUncons' :
        (s.phase = .preG0 ∨ s.phase = .betweenG0G1 ∨ s.phase = .done) →
        (if s.phase == .g0Active || s.phase == .g1Active
         then true else s.snapYoungConsumed) = false := by
      intro hi
      have hOld := (h.inv3.2.1 hi).2.2.2
      rcases hi with hp | hp | hp <;> simp [hp, hOld]
    refine { h with
      inv1 := ?_
      inv2 := ⟨Or.inl (youngCov_after_youngEvac rfl (hDrainClean .cYoung) h.inv2.1),
               fun hg => Or.inl (youngCov_after_youngEvac
                 (by dsimp only at hg; simp [cardHasOldToYoung, hg]) (hDrainClean .cG0ToY) (h.inv2.2.1 hg)),
               fun hl => Or.inl (youngCov_after_youngEvac
                 (by dsimp only at hl; simp [cardHasOldToYoung, hl]) (hDrainClean .cLateY) (h.inv2.2.2 hl))⟩
      inv3 := ⟨fun _ _ => rfl,
               fun hi =>
                 let hid := h.inv3.2.1 hi
                 ⟨hid.1, hid.2.1, hid.2.2.1, hIdleUncons' hi⟩,
               h.inv3.2.2⟩
      inv5 := hInv5'
      snapScansZeroIfUncons := fun hp hUn => by
        dsimp only at hp hUn
        rcases hp with hp | hp <;> simp [hp] at hUn
      ygcOnlyAllowed := by intro hc; cases hc
      g1ActiveCoveredDirect := h.g1ActiveCoveredDirect
      cYoungDemotedG0 := fun hp =>
        let hd := h.cYoungDemotedG0 hp
        have hSY : (s.cardSnapshot .cYoung == .dirty) = false := by
          cases hv : s.cardSnapshot .cYoung with
          | clean => rfl
          | dirty => exact absurd hv hd.2.1
          | youngOnly => rfl
        ⟨hCardPresNotDirty .cYoung hd.1, (by intro hc; cases hc), (by dsimp only; simp [hd.2.2, hSY])⟩
      cYoungDemotedM0 := fun hp => absurd hp hNotM0
      cYoungDemotedBG := fun hp =>
        let hd := h.cYoungDemotedBG hp
        have hSY : (s.cardSnapshot .cYoung == .dirty) = false := by
          cases hv : s.cardSnapshot .cYoung with
          | clean => rfl
          | dirty => exact absurd hv hd.2.1
          | youngOnly => rfl
        ⟨hCardPresNotDirty .cYoung hd.1, (by intro hc; cases hc), (by dsimp only; simp [hd.2.2, hSY])⟩
      cYoungDemotedG1 := fun hp =>
        let hd := h.cYoungDemotedG1 hp
        have hSY : (s.cardSnapshot .cYoung == .dirty) = false := by
          cases hv : s.cardSnapshot .cYoung with
          | clean => rfl
          | dirty => exact absurd hv hd.2.1
          | youngOnly => rfl
        ⟨hCardPresNotDirty .cYoung hd.1,
         (by intro hc; cases hc),
         hd.2.2.1,
         hd.2.2.2.1,
         (by dsimp only; simp [hd.2.2.2.2, hSY])⟩ }
    · refine ⟨h.inv1.1, ?_, ?_, ?_, ?_⟩
      · intro hMut
        have hOrig := h.inv1.2.1 hMut
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with h1 | h2 | h3 | h4 | h5 | h6 | h7
        · exact Or.inl h1
        · exact Or.inr (Or.inl (hCardPresDirty .cMut h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h3])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h5])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
      · intro hPr
        have hOrig := h.inv1.2.2.1 hPr
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with h1 | h2 | h3 | h4 | h5 | h6 | h7
        · exact Or.inl h1
        · exact Or.inr (Or.inl (hCardPresDirty .cPromo h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h3])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h5])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
      · intro hg0 hr0
        have hOrig := h.inv1.2.2.2.1 hg0 hr0
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with hAct | hCov
        · exact Or.inl hAct
        · exact Or.inr (by
            rcases hCov with h1 | h2 | h3 | h4 | h5 | h6 | h7
            · exact Or.inl h1
            · exact Or.inr (Or.inl (hCardPresDirty .cG0 h2))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h3])))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h5])))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7))))))
      · intro hg0To hrTo
        have hOrig := h.inv1.2.2.2.2 hg0To hrTo
        refine ⟨hOrig.1, hOrig.2.1, ?_⟩
        rcases hOrig.2.2 with h1 | h2 | h3 | h4 | h5 | h6 | h7
        · exact Or.inl h1
        · exact Or.inr (Or.inl (hCardPresDirty .cG0To h2))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h3])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [h5])))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))

  | initGroup1STW hPh hY =>
    have hIdle := h.inv3.2.1 (Or.inr (Or.inl hPh))
    have hSnapC := h.inv3.1 hY
    have hDemBG := h.cYoungDemotedBG hPh
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true => rcases h.g1ReclPhase hr with h1 | h1 <;> (rw [hPh] at h1; cases h1)
    have hDirectOfCov : ∀ c, isCoveredForG1 s c →
        s.groupRSet1 c = true ∨ s.cardTable c = .dirty ∨ s.oldDeltaCards c = true := by
      intro c hCov
      rcases hCov with h1 | h2 | h3 | h4 | h5 | ⟨hp, _⟩ | ⟨hp, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rw [hSnapC c] at h3; cases h3
      · rw [hIdle.2.1 c] at h4; cases h4
      · exact Or.inr (Or.inr h5)
      · rw [hPh] at hp; cases hp
      · rw [hPh] at hp; cases hp
    refine { h with
      inv1 := ?_
      inv2 := ⟨youngCov_after_initGroup (hSnapC .cYoung) (hIdle.1 .cYoung) (hIdle.2.1 .cYoung) h.inv2.1,
               fun hg => youngCov_after_initGroup (hSnapC .cG0ToY) (hIdle.1 .cG0ToY) (hIdle.2.1 .cG0ToY) (h.inv2.2.1 hg),
               fun hl => youngCov_after_initGroup (hSnapC .cLateY) (hIdle.1 .cLateY) (hIdle.2.1 .cLateY) (h.inv2.2.2 hl)⟩
      inv3 := ⟨fun _ => hSnapC,
               (by intro hc; rcases hc with hc | hc | hc <;> cases hc),
               fun _ => hIdle.2.1⟩
      inv5 := Nat.zero_le 1
      snapScansZeroIfUncons := fun _ _ => rfl
      g1ReclPhase := by intro hr; rw [hNoRecl] at hr; cases hr
      g0AbsentPhase := fun _ => Or.inr (Or.inr (Or.inl rfl))
      ygcOnlyAllowed := by intro hc; rw [hY] at hc; cases hc
      g1ActiveCoveredDirect := fun _ c hC hRef => by
        refine ⟨rfl, ?_⟩
        rcases hC with rfl | rfl | ⟨rfl, hg0⟩ | ⟨rfl, hg0To⟩
        · exact hDirectOfCov .cMut (h.inv1.2.1 hRef).2.2
        · exact hDirectOfCov .cPromo (h.inv1.2.2.1 hRef).2.2
        · rcases (h.inv1.2.2.2.1 hg0 hRef).2.2 with hAct | hCov
          · rw [hPh] at hAct; cases hAct
          · exact hDirectOfCov .cG0 hCov
        · exact hDirectOfCov .cG0To (h.inv1.2.2.2.2 hg0To hRef).2.2
      cYoungDemotedG0 := by intro hc; cases hc
      cYoungDemotedM0 := by intro hc; cases hc
      cYoungDemotedBG := by intro hc; cases hc
      cYoungDemotedG1 := fun _ =>
        ⟨(by dsimp only; rw [hIdle.1 .cYoung]; decide),
         (by dsimp only; rw [hSnapC .cYoung]; decide),
         hDemBG.1, hDemBG.2.2, hIdle.2.2.1 .cYoung⟩ }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro hMut
        refine ⟨(by intro ⟨_, hs⟩; cases hs), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hDirectOfCov .cMut (h.inv1.2.1 hMut).2.2 with h1 | h2 | h5
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl h2⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr h5⟩)))))
      · intro hPr
        refine ⟨(by intro ⟨_, hs⟩; cases hs), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hDirectOfCov .cPromo (h.inv1.2.2.1 hPr).2.2 with h1 | h2 | h5
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl h2⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr h5⟩)))))
      · intro hg0 hr0
        refine ⟨(by intro ⟨_, hs⟩; cases hs), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, Or.inr ?_⟩
        rcases (h.inv1.2.2.2.1 hg0 hr0).2.2 with hAct | hCov
        · rw [hPh] at hAct; cases hAct
        · rcases hDirectOfCov .cG0 hCov with h1 | h2 | h5
          · exact Or.inl h1
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl h2⟩)))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr h5⟩)))))
      · intro hg0To hrTo
        refine ⟨(by intro ⟨_, hs⟩; cases hs), ⟨(by intro hc; cases hc), (by intro hc; cases hc)⟩, ?_⟩
        rcases hDirectOfCov .cG0To (h.inv1.2.2.2.2 hg0To hrTo).2.2 with h1 | h2 | h5
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inl h2⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, Or.inr h5⟩)))))

  | group1UpdateRefs hPh hY hNot =>
    have hDemG1 := h.cYoungDemotedG1 hPh
    have hNoRecl : s.g1Reclaimed = false := by
      cases hr : s.g1Reclaimed with
      | false => rfl
      | true => rcases h.g1ReclPhase hr with h1 | h1 <;> (rw [hPh] at h1; cases h1)
    have hYNotDirty : (s.oldGroupCardSnapshot .cYoung == .dirty) = false := by
      cases hv : s.oldGroupCardSnapshot .cYoung with
      | clean => rfl
      | dirty => exact absurd hv hDemG1.2.2.1
      | youngOnly => rfl
    have hYNotScanned :
        (s.groupRSet1 .cYoung || s.oldGroupCardSnapshot .cYoung == .dirty ||
         s.oldGroupDeltaSnap .cYoung) = false := by
      simp [h.cYoungNoRSet1, hYNotDirty, hDemG1.2.2.2.1]
    have hTriggerOfDirect : ∀ c,
        (s.groupRSet1 c = true ∨ s.oldGroupCardSnapshot c = .dirty ∨ s.oldGroupDeltaSnap c = true) →
        (s.groupRSet1 c || s.oldGroupCardSnapshot c == .dirty || s.oldGroupDeltaSnap c) = true := by
      intro c hd
      rcases hd with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    have hCleared : ∀ c,
        (c = .cMut ∨ c = .cPromo ∨
         (c = .cG0 ∧ s.g0Exists = true) ∨ (c = .cG0To ∧ s.g0ToCreated = true)) →
        (if (s.groupRSet1 c || s.oldGroupCardSnapshot c == .dirty || s.oldGroupDeltaSnap c) &&
            s.slotRef c == .toG1Old
         then RefState.toG1New else s.slotRef c) ≠ .toG1Old := by
      intro c hC hEq
      cases hs : s.slotRef c with
      | none => simp [hs] at hEq
      | toG1New => simp [hs] at hEq
      | toG1Old =>
        have hTrig := hTriggerOfDirect c (h.g1ActiveCoveredDirect hPh c hC hs).2
        simp [hTrig, hs] at hEq
    have hLiftYC : ∀ c, (c == .cMut || c == .cG0To || c == .cPromo) = false →
        isYoungCovered s c →
        isYoungCovered { s with
          g1Scanned := true
          g1ScannedCYoung := s.g1ScannedCYoung ||
            (s.groupRSet1 .cYoung || s.oldGroupCardSnapshot .cYoung == .dirty ||
             s.oldGroupDeltaSnap .cYoung)
          slotRef := fun x =>
            if (s.groupRSet1 x || s.oldGroupCardSnapshot x == .dirty || s.oldGroupDeltaSnap x) &&
               s.slotRef x == .toG1Old
            then .toG1New else s.slotRef x
          oldGroupCardSnapshot := fun x =>
            if !s.snapYoungConsumed &&
               (x == .cMut || x == .cG0To || x == .cPromo) &&
               (s.oldGroupCardSnapshot x == .dirty || s.oldGroupDeltaSnap x)
            then .clean else s.oldGroupCardSnapshot x } c := by
      intro c hNotP hYC
      rcases hYC with h1 | h2 | ⟨hUn, h3⟩ | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl ⟨hUn, by dsimp only; simp [hNotP, h3]⟩))
      · exact Or.inr (Or.inr (Or.inr h4))
    refine { h with
      inv1 := ?_
      inv2 := ⟨hLiftYC .cYoung rfl h.inv2.1,
               fun hg => hLiftYC .cG0ToY rfl (h.inv2.2.1 hg),
               fun hl => hLiftYC .cLateY rfl (h.inv2.2.2 hl)⟩
      inv3 := ⟨h.inv3.1,
               (by intro hc; rcases hc with hc | hc | hc <;> (rw [hPh] at hc; cases hc)),
               h.inv3.2.2⟩
      inv4 := by
        dsimp only [Inv4_NoSpuriousG1YoungRescan]
        rw [hYNotScanned]
        simpa using h.inv4
      cYoungNoG1Ref := by dsimp only; simp [hYNotScanned, h.cYoungNoG1Ref]
      g1ActiveCoveredDirect := fun _ c hC hRef =>
        absurd hRef (hCleared c hC)
      cYoungDemotedG1 := fun _ =>
        ⟨hDemG1.1, hDemG1.2.1, (by dsimp only; simp [hDemG1.2.2.1]), hDemG1.2.2.2.1, hDemG1.2.2.2.2⟩ }
    · refine ⟨(by intro hr; rw [hNoRecl] at hr; cases hr), ?_, ?_, ?_, ?_⟩
      · intro hMut; exact absurd hMut (hCleared .cMut (Or.inl rfl))
      · intro hPr; exact absurd hPr (hCleared .cPromo (Or.inr (Or.inl rfl)))
      · intro hg0 hr0; exact absurd hr0 (hCleared .cG0 (Or.inr (Or.inr (Or.inl ⟨rfl, hg0⟩))))
      · intro hg0To hrTo; exact absurd hrTo (hCleared .cG0To (Or.inr (Or.inr (Or.inr ⟨rfl, hg0To⟩))))

  | finishGroup1STW hPh hY hScan =>
    have hSnapC := h.inv3.1 hY
    have hDrainC := h.inv3.2.2 (Or.inr hPh)
    have hNoMutOld : s.slotRef .cMut ≠ .toG1Old := fun hm => (h.inv1.2.1 hm).1 ⟨hPh, hScan⟩
    have hNoPromoOld : s.slotRef .cPromo ≠ .toG1Old := fun hp => (h.inv1.2.2.1 hp).1 ⟨hPh, hScan⟩
    have hNoG0Old : s.g0Exists = true → s.slotRef .cG0 ≠ .toG1Old :=
      fun hg0 hr0 => (h.inv1.2.2.2.1 hg0 hr0).1 ⟨hPh, hScan⟩
    have hNoG0ToOld : s.g0ToCreated = true → s.slotRef .cG0To ≠ .toG1Old :=
      fun hg0To hrTo => (h.inv1.2.2.2.2 hg0To hrTo).1 ⟨hPh, hScan⟩
    refine { h with
      inv1 := ⟨fun _ => ⟨hNoMutOld, hNoPromoOld, hNoG0Old, hNoG0ToOld⟩,
               fun hm => absurd hm hNoMutOld,
               fun hp => absurd hp hNoPromoOld,
               fun hg0 hr0 => absurd hr0 (hNoG0Old hg0),
               fun hg0To hrTo => absurd hrTo (hNoG0ToOld hg0To)⟩
      inv2 := ⟨youngCov_after_finishGroup (hSnapC .cYoung) (hDrainC .cYoung) h.inv2.1,
               fun hg => youngCov_after_finishGroup (hSnapC .cG0ToY) (hDrainC .cG0ToY) (h.inv2.2.1 hg),
               fun hl => youngCov_after_finishGroup (hSnapC .cLateY) (hDrainC .cLateY) (h.inv2.2.2 hl)⟩
      inv3 := ⟨fun _ => hSnapC,
               (by intro hc; rcases hc with hc | hc | hc <;> cases hc),
               (by intro hc; rcases hc with hc | hc <;> cases hc)⟩
      snapScansZeroIfUncons := fun hp _ => by rcases hp with hp | hp <;> cases hp
      g1ReclPhase := fun _ => Or.inl rfl
      g0AbsentPhase := fun _ => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      ygcOnlyAllowed := by intro hc; rw [hY] at hc; cases hc
      g1ActiveCoveredDirect := by intro hc; cases hc
      cYoungDemotedG0 := by intro hc; cases hc
      cYoungDemotedM0 := by intro hc; cases hc
      cYoungDemotedBG := by intro hc; cases hc
      cYoungDemotedG1 := by intro hc; cases hc }

  | mergeCardsAfterG1 hPh hY =>
    have hSnapC := h.inv3.1 hY
    have hNoMutOld : s.slotRef .cMut ≠ .toG1Old := fun hm => (h.inv1.2.1 hm).2.1.1 hPh
    have hNoPromoOld : s.slotRef .cPromo ≠ .toG1Old := fun hp => (h.inv1.2.2.1 hp).2.1.1 hPh
    have hNoG0Old : s.g0Exists = true → s.slotRef .cG0 ≠ .toG1Old :=
      fun hg0 hr0 => (h.inv1.2.2.2.1 hg0 hr0).2.1.1 hPh
    have hNoG0ToOld : s.g0ToCreated = true → s.slotRef .cG0To ≠ .toG1Old :=
      fun hg0To hrTo => (h.inv1.2.2.2.2 hg0To hrTo).2.1.1 hPh
    refine { h with
      inv1 := ⟨fun _ => ⟨hNoMutOld, hNoPromoOld, hNoG0Old, hNoG0ToOld⟩,
               fun hm => absurd hm hNoMutOld,
               fun hp => absurd hp hNoPromoOld,
               fun hg0 hr0 => absurd hr0 (hNoG0Old hg0),
               fun hg0To hrTo => absurd hrTo (hNoG0ToOld hg0To)⟩
      inv2 := ⟨Or.inl (youngCov_after_merge (hSnapC .cYoung) h.inv2.1),
               fun hg => Or.inl (youngCov_after_merge (hSnapC .cG0ToY) (h.inv2.2.1 hg)),
               fun hl => Or.inl (youngCov_after_merge (hSnapC .cLateY) (h.inv2.2.2 hl))⟩
      inv3 := ⟨fun _ => hSnapC,
               fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
               by intro hc; rcases hc with hc | hc <;> cases hc⟩
      snapScansZeroIfUncons := fun hp _ => by rcases hp with hp | hp <;> cases hp
      g1ReclPhase := fun _ => Or.inr rfl
      g0AbsentPhase := fun _ => Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      ygcOnlyAllowed := by intro hc; rw [hY] at hc; cases hc
      g1ActiveCoveredDirect := by intro hc; cases hc
      cYoungDemotedG0 := by intro hc; cases hc
      cYoungDemotedM0 := by intro hc; cases hc
      cYoungDemotedBG := by intro hc; cases hc
      cYoungDemotedG1 := by intro hc; cases hc }

theorem delta_demotion_reachable_safe {s : State} (hr : Reachable s) : Safe s := by
  have hi : IndInv s := by
    induction hr with
    | init => exact init_indInv
    | step _ hStep ih => exact step_preserves_indInv ih hStep
  exact indInv_implies_safe hi

/-! ## 7. Constructive Non-Vacuity Witnesses (Pinned Rescue & Non-Pinned Mainline) -/

/-- Witness 1 (Pin-Rescue + Between-Group YGC):
    Pre-G0 mutator write -> Init-G0 -> mid-G0 pin -> G0 demotion (`cMut -> groupRSet1`)
    -> Finish-G0 rescues `cG0` into `oldDeltaCards` -> MergeCards demotes `cYoung` to
    `youngOnly` -> Between-group YGC -> Init-G1 -> G1 updates BOTH `cMut` and `cG0`
    while skipping `cYoung` -> Done! -/
theorem delta_demotion_full_witness :
    ∃ s : State,
      Reachable s ∧
      s.phase = .done ∧
      s.g1Reclaimed = true ∧
      s.g0Exists = true ∧
      s.slotRef .cMut = .toG1New ∧
      s.slotRef .cG0 = .toG1New ∧
      s.g1ScannedCYoung = false ∧
      s.cardTable .cYoung = .youngOnly := by
  have r0 := Reachable.init
  have r1 := Reachable.step r0 (Step.mutatorWriteFutureG1 _ (Or.inl rfl))
  have r2 := Reachable.step r1 (Step.initGroup0STW _ rfl rfl)
  have r3 := Reachable.step r2 (Step.pinGroup0MidEvac _ rfl)
  have r4 := Reachable.step r3 (Step.group0UpdateAndDemote _ rfl rfl rfl (Or.inl rfl))
  have r5 := Reachable.step r4 (Step.finishGroup0STW _ rfl rfl rfl)
  have r6 := Reachable.step r5 (Step.mergeCardsAfterG0 _ rfl rfl)
  have r7 := Reachable.step r6 (Step.youngInitSTW _ (Or.inr (Or.inr (Or.inl rfl))) rfl)
  have r8 := Reachable.step r7 (Step.youngEvacAndFinish _ rfl)
  have r9 := Reachable.step r8 (Step.initGroup1STW _ rfl rfl)
  have r10 := Reachable.step r9 (Step.group1UpdateRefs _ rfl rfl rfl)
  have r11 := Reachable.step r10 (Step.finishGroup1STW _ rfl rfl rfl)
  have r12 := Reachable.step r11 (Step.mergeCardsAfterG1 _ rfl rfl)
  exact ⟨_, r12, rfl, rfl, rfl, (by decide), (by decide), (by decide), (by decide)⟩

/-- Witness 2 (Mainline Non-Pinned Group 0 Evacuation + Preemptive Mid-G0 &
    Mid-G1 Young GC + Mid-G0 Future Write + Mid-G1 LVB To-Space Write):
    1. Init-G0 swaps `cardTable` (`cYoung=dirty`) & `oldDeltaCards` (`cG0`).
    2. Phase 4.2 (`group0EvacCopy`) evacuates non-pinned Group 0 `cG0 -> cG0To`,
       marking `oldGroupCardSnapshot[cG0To] = dirty`.
    3. Mid-G0 mutator writes `toG1Old` into `cMut` (`cardTable[cMut] = dirty`).
    4. Preemptive mid-G0 Young GC runs (`cMut` flows `cardTable -> cardSnapshot -> oldDeltaCards`).
    5. Phase 4.3 (`group0UpdateAndDemote`) routes `cG0To -> groupRSet1`.
    6. Finish-G0 reclaims non-pinned Group 0 (`g0Exists = false`, `g0ToCreated = true`).
    7. MergeCards demotes `cYoung` to `youngOnly (2)`.
    8. Init-G1 + Preemptive mid-G1 Young GC + Mid-G1 LVB To-Space write
       (`mutatorWriteG1NewDuringG1`) + Group 1 updates `cG0To` via `groupRSet1`
       while skipping `cYoung` -> Done! -/
theorem delta_demotion_nonpinned_preempt_ygc_witness :
    ∃ s : State,
      Reachable s ∧
      s.phase = .done ∧
      s.g1Reclaimed = true ∧
      s.g0Exists = false ∧
      s.g0ToCreated = true ∧
      s.slotRef .cG0To = .toG1New ∧
      s.slotRef .cMut = .toG1New ∧
      s.g1ScannedCYoung = false ∧
      s.cardTable .cYoung = .youngOnly := by
  have r0 := Reachable.init
  have r1 := Reachable.step r0 (Step.initGroup0STW _ rfl rfl)
  have r2 := Reachable.step r1 (Step.group0EvacCopy _ rfl rfl rfl rfl)
  have r3 := Reachable.step r2 (Step.mutatorWriteFutureG1 _ (Or.inr (Or.inl rfl)))
  have r4 := Reachable.step r3 (Step.youngInitSTW _ (Or.inr (Or.inl rfl)) rfl)
  have r5 := Reachable.step r4 (Step.youngEvacAndFinish _ rfl)
  have r6 := Reachable.step r5 (Step.group0UpdateAndDemote _ rfl rfl rfl (Or.inr rfl))
  have r7 := Reachable.step r6 (Step.finishGroup0STW _ rfl rfl rfl)
  have r8 := Reachable.step r7 (Step.mergeCardsAfterG0 _ rfl rfl)
  have r9 := Reachable.step r8 (Step.initGroup1STW _ rfl rfl)
  have r10 := Reachable.step r9 (Step.youngInitSTW _ (Or.inr (Or.inr (Or.inr rfl))) rfl)
  have r11 := Reachable.step r10 (Step.youngEvacAndFinish _ rfl)
  have r12 := Reachable.step r11 (Step.group1UpdateRefs _ rfl rfl rfl)
  have r13 := Reachable.step r12 (Step.mutatorWriteG1NewDuringG1 _ rfl)
  have r14 := Reachable.step r13 (Step.finishGroup1STW _ rfl rfl rfl)
  have r15 := Reachable.step r14 (Step.mergeCardsAfterG1 _ rfl rfl)
  exact ⟨_, r15, rfl, rfl, rfl, rfl, (by decide), (by decide), (by decide), (by decide)⟩

/-- Witness 3 (Co-running Young->Old Promotion from a `YOUNG_ONLY (2)` Card):
    1. `cPromo` starts in `PRE_G0` with `cardTable[cPromo] = youngOnly` and
       `oldDeltaCards[cPromo] = false`.
    2. Co-running Young GC starts (`youngInitSTW`: `cardSnapshot[cPromo] = youngOnly`).
    3. `youngPromoteToG1InPreG0` (modeling `youngVisitSlot` or LVB
       `helixLoadBarrierEvacSlow`) promotes the Young target to a fresh Old
       region grouped into Group 1 and marks `oldDeltaCards[cPromo] = true`.
    4. `youngEvacAndFinish` clears `cardSnapshot`.
    5. `Init-G0` swaps `oldDeltaCards -> oldGroupDeltaSnap`; Phase 4.2 evacuates
       Group 0; Phase 4.3 demotes `cPromo -> groupRSet1`.
    6. Group 1 updates `cPromo` to `toG1New` while skipping quiet `cYoung`
       (`g1ScannedCYoung = false`) -> Done! -/
theorem delta_demotion_young_promo_witness :
    ∃ s : State,
      Reachable s ∧
      s.phase = .done ∧
      s.g1Reclaimed = true ∧
      s.slotRef .cPromo = .toG1New ∧
      s.groupRSet1 .cPromo = true ∧
      s.cardTable .cPromo = .clean ∧
      s.g1ScannedCYoung = false ∧
      s.cardTable .cYoung = .youngOnly := by
  have r0 := Reachable.init
  have r1 := Reachable.step r0 (Step.youngInitSTW _ (Or.inl rfl) rfl)
  have r2 := Reachable.step r1 (Step.youngPromoteToG1InPreG0 _ rfl rfl rfl)
  have r3 := Reachable.step r2 (Step.youngEvacAndFinish _ rfl)
  have r4 := Reachable.step r3 (Step.initGroup0STW _ rfl rfl)
  have r5 := Reachable.step r4 (Step.group0EvacCopy _ rfl rfl rfl rfl)
  have r6 := Reachable.step r5 (Step.group0UpdateAndDemote _ rfl rfl rfl (Or.inr rfl))
  have r7 := Reachable.step r6 (Step.finishGroup0STW _ rfl rfl rfl)
  have r8 := Reachable.step r7 (Step.mergeCardsAfterG0 _ rfl rfl)
  have r9 := Reachable.step r8 (Step.initGroup1STW _ rfl rfl)
  have r10 := Reachable.step r9 (Step.group1UpdateRefs _ rfl rfl rfl)
  have r11 := Reachable.step r10 (Step.finishGroup1STW _ rfl rfl rfl)
  have r12 := Reachable.step r11 (Step.mergeCardsAfterG1 _ rfl rfl)
  exact ⟨_, r12, rfl, rfl, (by decide), (by decide), (by decide), (by decide), (by decide)⟩

/-- Constructive Negative Counterexample (Regression Proof for Test 21 Bug):
    If a co-running Young->Old promotion from a `youngOnly (2)` card omits
    marking `oldDeltaCards[cPromo] := true`, the exact same Group 0 -> Group 1
    schedule finishes reclaiming Group 1 while `slotRef .cPromo = .toG1Old`
    (violating `Inv1_NoDanglingFutureGroup` with a live dangling pointer!). -/
theorem broken_young_promo_without_oldDelta_violates_inv1 :
    let s1 : State := { initState with
      ygcActive    := true
      cardTable    := initState.cardSnapshot
      cardSnapshot := initState.cardTable }
    -- BROKEN transition: promotes `cPromo -> toG1Old` WITHOUT setting `oldDeltaCards .cPromo := true`
    let s2 : State := { s1 with slotRef := updC s1.slotRef .cPromo .toG1Old }
    let s3 : State := { s2 with
      ygcActive     := false
      oldDeltaCards := fun c => s2.oldDeltaCards c || (s2.cardSnapshot c == CardVal.dirty)
      cardTable     := updC s2.cardTable .cYoung (casDemoteYoungOnly (s2.cardTable .cYoung))
      cardSnapshot  := fun _ => .clean }
    let s4 : State := { s3 with
      phase                := .g0Active
      g0Scanned            := false
      cardTable            := s3.oldGroupCardSnapshot
      oldGroupCardSnapshot := s3.cardTable
      oldDeltaCards        := s3.oldGroupDeltaSnap
      oldGroupDeltaSnap    := s3.oldDeltaCards }
    let s5 : State := { s4 with
      g0ToCreated          := true
      slotRef              := updC s4.slotRef .cG0To (s4.slotRef .cG0)
      oldGroupCardSnapshot := updC s4.oldGroupCardSnapshot .cG0To .dirty }
    let s6 : State := { s5 with
      g0Scanned  := true
      groupRSet1 := fun c =>
        if (c = CardId.cMut ∨ c = CardId.cG0To ∨ c = CardId.cPromo) ∧
           (s5.oldGroupCardSnapshot c = CardVal.dirty ∨ s5.oldGroupDeltaSnap c = true) ∧
           s5.slotRef c = RefState.toG1Old
        then true else s5.groupRSet1 c }
    let s7 : State := { s6 with
      phase              := .g0Merge
      cardTable          := s6.oldGroupDrainCards
      oldGroupDrainCards := s6.cardTable
      g0Exists           := s6.g0Pinned }
    let s8 : State := { s7 with
      phase                := .betweenG0G1
      cardTable            := fun c =>
        if (s7.oldGroupDrainCards c).isNonZero || (s7.oldGroupCardSnapshot c).isNonZero
        then casDemoteYoungOnly (s7.cardTable c) else s7.cardTable c
      oldDeltaCards        := fun c => s7.oldDeltaCards c || (s7.oldGroupDrainCards c == CardVal.dirty)
      oldGroupDrainCards   := fun _ => .clean
      oldGroupCardSnapshot := fun _ => .clean
      oldGroupDeltaSnap    := fun _ => false }
    let s9 : State := { s8 with
      phase                := .g1Active
      g1Scanned            := false
      cardTable            := s8.oldGroupCardSnapshot
      oldGroupCardSnapshot := s8.cardTable
      oldDeltaCards        := s8.oldGroupDeltaSnap
      oldGroupDeltaSnap    := s8.oldDeltaCards }
    let s10 : State := { s9 with
      g1Scanned := true
      slotRef   := fun c =>
        if (s9.groupRSet1 c || s9.oldGroupCardSnapshot c == CardVal.dirty || s9.oldGroupDeltaSnap c) &&
           s9.slotRef c == RefState.toG1Old
        then .toG1New else s9.slotRef c }
    let s11 : State := { s10 with
      phase              := .g1Merge
      g1Reclaimed        := true
      cardTable          := s10.oldGroupDrainCards
      oldGroupDrainCards := s10.cardTable }
    ¬ Inv1_NoDanglingFutureGroup s11 := by
  intro s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 hInv
  have hNoDangling : s11.slotRef .cPromo ≠ .toG1Old := (hInv.1 rfl).2.1
  have hDangling : s11.slotRef .cPromo = .toG1Old := by decide
  exact hNoDangling hDangling

/-- Witness 4 (1C+ Multi-Preemptive-YGC Anti-Snowball + Post-YGC Dual-Mark +
    Phase 4.3 Late Copy + `csetCount == 0` Skip):
    1. `Init-G0` swaps `cYoung` into `oldGroupCardSnapshot`.
    2. `youngSkipCSetZero` fires BEFORE YGC #1 (leaves `snapYoungConsumed = false`).
    3. Preemptive YGC #1 scans `oldGroupCardSnapshot`, re-dirties `cYoung`, and
       sets `snapYoungConsumed = true`, `snapYoungScansInGroup = 1`.
    4. Resumed Phase 4.2 creates pure-Old `cG0To` AND Old->Young `cG0ToY`
       (dual-marked into `cardTable` via `CAS(0 -> 2)`!), plus Phase 4.3 late
       copy `cLateY` (marked strictly into `cardTable`).
    5. Preemptive YGC #2 and YGC #3 BOTH skip `oldGroupCardSnapshot`
       (`snapYoungScansInGroup` remains strictly `1`!), while preserving
       `cYoung`, `cG0ToY`, and `cLateY` in `cardTable`!
    6. Finish-G0 + MergeCards skips `oldGroupCardSnapshot` -> `cYoung`,
       `cG0ToY`, and `cLateY` are all `.youngOnly`, while `cMut` is `.clean`! -/
theorem delta_demotion_1c_multi_preempt_ygc_witness :
    ∃ sMid sEnd : State,
      Reachable sMid ∧
      Reachable sEnd ∧
      sMid.phase = .betweenG0G1 ∧
      sMid.snapYoungScansInGroup = 1 ∧
      sMid.cardTable .cYoung = .youngOnly ∧
      sMid.cardTable .cG0ToY = .youngOnly ∧
      sMid.cardTable .cLateY = .youngOnly ∧
      sMid.cardTable .cMut = .clean ∧
      sEnd.phase = .done ∧
      sEnd.g1Reclaimed = true ∧
      sEnd.slotRef .cG0To = .toG1New ∧
      sEnd.g1ScannedCYoung = false ∧
      sEnd.cardTable .cYoung = .youngOnly ∧
      sEnd.cardTable .cG0ToY = .youngOnly ∧
      sEnd.cardTable .cLateY = .youngOnly := by
  have r0 := Reachable.init
  have r1 := Reachable.step r0 (Step.initGroup0STW _ rfl rfl)
  have r2 := Reachable.step r1 (Step.youngSkipCSetZero _ (Or.inr (Or.inl rfl)) rfl)
  -- Preemptive YGC #1: consumes oldGroupCardSnapshot (`snapYoungScansInGroup = 1`)
  have r3 := Reachable.step r2 (Step.youngInitSTW _ (Or.inr (Or.inl rfl)) rfl)
  have r4 := Reachable.step r3 (Step.youngEvacAndFinish _ rfl)
  -- Post-YGC-#1 Phase 4.2 copies (dual-marked!) + Phase 4.3 late copy
  have r5 := Reachable.step r4 (Step.group0EvacCopy _ rfl rfl rfl rfl)
  have r6 := Reachable.step r5 (Step.group0EvacCopyWithYoung _ rfl rfl rfl rfl)
  have r7 := Reachable.step r6 (Step.group0Phase43LateCopyWithYoung _ rfl rfl rfl rfl)
  -- Preemptive YGC #2 & #3: BOTH skip oldGroupCardSnapshot!
  have r8 := Reachable.step r7 (Step.youngInitSTW _ (Or.inr (Or.inl rfl)) rfl)
  have r9 := Reachable.step r8 (Step.youngEvacAndFinish _ rfl)
  have r10 := Reachable.step r9 (Step.youngInitSTW _ (Or.inr (Or.inl rfl)) rfl)
  have r11 := Reachable.step r10 (Step.youngEvacAndFinish _ rfl)
  have r12 := Reachable.step r11 (Step.group0UpdateAndDemote _ rfl rfl rfl (Or.inr rfl))
  have r13 := Reachable.step r12 (Step.finishGroup0STW _ rfl rfl rfl)
  have r14 := Reachable.step r13 (Step.mergeCardsAfterG0 _ rfl rfl)
  have r15 := Reachable.step r14 (Step.initGroup1STW _ rfl rfl)
  have r16 := Reachable.step r15 (Step.group1UpdateRefs _ rfl rfl rfl)
  have r17 := Reachable.step r16 (Step.finishGroup1STW _ rfl rfl rfl)
  have r18 := Reachable.step r17 (Step.mergeCardsAfterG1 _ rfl rfl)
  exact ⟨_, _, r14, r18, rfl, (by decide), (by decide), (by decide), (by decide),
         (by decide), rfl, rfl, (by decide), (by decide), (by decide), (by decide), (by decide)⟩

/-- Witness 5 (1C+ Zero-Preemptive-YGC Phase 4.3 Dead-Card Pruning):
    With ZERO preemptive Young GCs during Group 0, pre-G0 pure-Old mutation
    `cMut` and Phase 4.2 pure-Old To-Space copy `cG0To` are pruned out of
    `oldGroupCardSnapshot` in Phase 4.3 (`!sawYoungTarget`), so after
    `mergeCardsAfterG0` BOTH `cardTable .cMut = .clean` AND
    `cardTable .cG0To = .clean` (zero `YOUNG_ONLY` snowball!), while
    `cardTable .cYoung = .youngOnly` AND `cardTable .cG0ToY = .youngOnly`! -/
theorem delta_demotion_1c_zero_preempt_pruning_witness :
    ∃ sMid : State,
      Reachable sMid ∧
      sMid.phase = .betweenG0G1 ∧
      sMid.snapYoungScansInGroup = 0 ∧
      sMid.cardTable .cMut = .clean ∧
      sMid.cardTable .cG0To = .clean ∧
      sMid.cardTable .cYoung = .youngOnly ∧
      sMid.cardTable .cG0ToY = .youngOnly ∧
      sMid.groupRSet1 .cMut = true ∧
      sMid.groupRSet1 .cG0To = true := by
  have r0 := Reachable.init
  have r1 := Reachable.step r0 (Step.mutatorWriteFutureG1 _ (Or.inl rfl))
  have r2 := Reachable.step r1 (Step.initGroup0STW _ rfl rfl)
  have r3 := Reachable.step r2 (Step.group0EvacCopy _ rfl rfl rfl rfl)
  have r4 := Reachable.step r3 (Step.group0EvacCopyWithYoung _ rfl rfl rfl rfl)
  have r5 := Reachable.step r4 (Step.group0UpdateAndDemote _ rfl rfl rfl (Or.inr rfl))
  have r6 := Reachable.step r5 (Step.finishGroup0STW _ rfl rfl rfl)
  have r7 := Reachable.step r6 (Step.mergeCardsAfterG0 _ rfl rfl)
  exact ⟨_, r7, rfl, (by decide), (by decide), (by decide), (by decide),
         (by decide), (by decide), (by decide)⟩

/-- Constructive Negative Counterexample (1C+ Missing Post-YGC Phase 4.2 Dual-Mark):
    From a provably reachable state `s4` where Preemptive YGC #1 has set
    `snapYoungConsumed = true`, if Phase 4.2 `group0EvacCopyWithYoung` marks
    ONLY `oldGroupCardSnapshot .cG0ToY = .dirty` and omits `CAS(0 -> 2)` on
    `cardTable .cG0ToY`, `Inv2_CrossGenYoungPreserved` is immediately violated! -/
theorem broken_1c_missing_dual_mark_after_consumed_violates_inv2 :
    ∃ sPre : State,
      Reachable sPre ∧
      let sBroken : State := { sPre with
        g0ToYCreated         := true
        oldGroupCardSnapshot := updC sPre.oldGroupCardSnapshot .cG0ToY .dirty }
      ¬ Inv2_CrossGenYoungPreserved sBroken := by
  have r0 := Reachable.init
  have r1 := Reachable.step r0 (Step.initGroup0STW _ rfl rfl)
  have r2 := Reachable.step r1 (Step.youngInitSTW _ (Or.inr (Or.inl rfl)) rfl)
  have r3 := Reachable.step r2 (Step.youngEvacAndFinish _ rfl)
  refine ⟨_, r3, ?_⟩
  dsimp only
  intro hInv
  have hCov := hInv.2.1 rfl
  rcases hCov with h1 | h2 | ⟨hUn, _⟩ | h4
  · cases h1
  · cases h2
  · cases hUn
  · cases h4

/-- Constructive Negative Counterexample (1C+ `csetCount == 0` Skip Erroneously
    Setting `snapYoungConsumed = true`):
    From a provably reachable `g0Active` state right after `initGroup0STW`
    (where `cYoung` lives ONLY in `oldGroupCardSnapshot`), if a `csetCount == 0`
    Young GC skip sets `snapYoungConsumed := true` without scanning
    `oldGroupCardSnapshot`, `Inv2_CrossGenYoungPreserved` is immediately
    violated for `cYoung`! -/
theorem broken_1c_cset_zero_sets_consumed_violates_inv2 :
    ∃ sPre : State,
      Reachable sPre ∧
      let sBroken : State := { sPre with snapYoungConsumed := true }
      ¬ Inv2_CrossGenYoungPreserved sBroken := by
  have r0 := Reachable.init
  have r1 := Reachable.step r0 (Step.initGroup0STW _ rfl rfl)
  refine ⟨_, r1, ?_⟩
  dsimp only
  intro hInv
  have hCov := hInv.1
  rcases hCov with h1 | h2 | ⟨hUn, _⟩ | h4
  · cases h1
  · cases h2
  · cases hUn
  · cases h4

/-! ## 6. O(1) Init-Young STW Non-CSet Full-Scan Flag (`HELIX_REGION_FLAG_YOUNG_FULL_SCAN`)

Formal unbounded safety and STW-work-elimination proof for replacing the legacy
`O(overflowRegions * regionSize / 512)` single-threaded `memset(cardTable, ...)`
inside `Init-Young` STW (`HelixYoungGC.c`) with an `O(1)` per-region atomic flag
(`HELIX_REGION_FLAG_YOUNG_FULL_SCAN`, bit 10 of `HelixRegion.regionFlags`)
tracked in the idle `heap->youngReclaimIds[0 .. youngFullScanCount - 1]` buffer
and cleared outside STW immediately after `HelixHeap_RunYoungEvacTask` joins.

### Model Correspondence
- Two non-CSet Young regions evaluated at `Init-Young` STW:
  - `rOverflow`: stays `HELIX_REGION_YOUNG` (overflow `csetCount >= maxYoungCSet`
    or pinned with `oldActive = true`), holds:
    - clean card `cClean` containing a Young->Young-CSet edge (never card-marked)
    - pre-existing dirty card `cDirty` containing an Old-relevant pointer
  - `rTenured`: pinned Young region tenured in-place to `HELIX_REGION_OLD`
    inside `Init-Young` STW (when `!oldActive`), removed from `youngRegionBitmap`,
    holding a clean card `cTenuredClean` containing a Young->Young-CSet edge.
- Parallel worker scan covers BOTH direct scan AND `deferred[]` bitmap-materialization
  retry (where another worker was materializing `allocBitmap` when the slice was
  claimed).
- Cleanup clears `HELIX_REGION_FLAG_YOUNG_FULL_SCAN` via the explicit
  `recordedFullScan` ID list (covering BOTH `rOverflow` and in-place tenured
  `rTenured`) outside STW after all workers join, OR before exiting `Init-Young`
  STW on the `csetCount == 0` early bailout path. -/

inductive YfsPhase where
  | idle
  | initDone        -- Init-Young STW completed (csetCount > 0), workers scanning
  | workersJoined   -- RunYoungEvacTask joined all parallel workers (pre-clear)
  | cleared         -- YOUNG_FULL_SCAN flags cleared outside STW (before Finish-Young)
  | finished        -- Finish-Young STW reclaimed Young CSet
  | postRecoverIdle -- After csetCount==0 skip or fork() child recovery, before next YGC
  | nextYgcDone     -- Subsequent Young GC completed after skip/fork recovery
  deriving DecidableEq, Repr

inductive YfsRegionKind where
  | young
  | tenuredOld
  deriving DecidableEq, Repr

structure YfsState where
  phase                 : YfsPhase
  oldActive             : Bool
  -- Region states & flags
  overflowKind          : YfsRegionKind
  tenuredKind           : YfsRegionKind
  flagOverflow          : Bool
  flagTenured           : Bool
  recOverflow           : Bool -- recorded in `youngReclaimIds[0..youngFullScanCount)`
  recTenured            : Bool
  -- Card tables (`cardTable` for tenured OLD recovery + swapped `cardSnapshot`) & `oldDeltaCards`
  cardTableTenured      : CardVal
  snapOverflowClean     : CardVal
  snapOverflowDirty     : CardVal
  snapTenuredClean      : CardVal
  oldDeltaOverflowClean : Bool
  oldDeltaOverflowDirty : Bool
  -- Young->CSet edge liveness (true = still points to unforwarded Young CSet!)
  edgeOverflowCleanCSet : Bool
  edgeTenuredCleanCSet  : Bool
  -- Worker progress (direct vs deferred bitmap materialization retry)
  overflowDeferred      : Bool
  overflowScanned       : Bool
  tenuredScanned        : Bool
  csetReclaimed         : Bool
  stwCardWrites         : Nat
  deriving DecidableEq, Repr

def yfsInit (oldAct : Bool) : YfsState :=
  { phase                 := .idle
    oldActive             := oldAct
    overflowKind          := .young
    tenuredKind           := .young
    flagOverflow          := false
    flagTenured           := false
    recOverflow           := false
    recTenured            := false
    cardTableTenured      := .clean
    snapOverflowClean     := .clean
    snapOverflowDirty     := .clean
    snapTenuredClean      := .clean
    oldDeltaOverflowClean := false
    oldDeltaOverflowDirty := false
    edgeOverflowCleanCSet := true
    edgeTenuredCleanCSet  := true
    overflowDeferred      := false
    overflowScanned       := false
    tenuredScanned        := false
    csetReclaimed         := false
    stwCardWrites         := 0 }

inductive YfsStep : YfsState → YfsState → Prop where
  /-- Init-Young STW (`csetCount > 0`): sets `YOUNG_FULL_SCAN` + records IDs in
      `youngReclaimIds` in O(1) (0 card-table writes!), optionally tenures
      `rTenured` in-place to `OLD` when `!oldActive`, and swaps `cardTable`
      (where `cDirty` was `.dirty` and clean cards were `.clean`) into `cardSnapshot`. -/
  | initYoungSTW (s : YfsState) (tenurePin : Bool) :
      s.phase = .idle →
      (tenurePin = true → s.oldActive = false) →
      YfsStep s { s with
        phase             := .initDone
        overflowKind      := .young
        tenuredKind       := if tenurePin then .tenuredOld else .young
        flagOverflow      := true
        flagTenured       := true
        recOverflow       := true
        recTenured        := true
        cardTableTenured  := .clean
        snapOverflowClean := .clean
        snapOverflowDirty := .dirty
        snapTenuredClean  := .clean
        overflowDeferred  := false
        overflowScanned   := false
        tenuredScanned    := false
        csetReclaimed     := false
        stwCardWrites     := 0 }

  /-- Init-Young STW (`csetCount == 0` skip, `HelixYoungGC.c:2553-2585`):
      sets flags and optionally tenures `rTenured` in-place to `OLD` (when
      `!oldActive`), then clears every recorded `YOUNG_FULL_SCAN` flag before
      releasing STW AND conservatively dirties `cardTableTenured := .dirty`
      if `rTenured` transitioned to `.tenuredOld` (so it left `youngRegionBitmap`). -/
  | initYoungSkipZeroCSet (s : YfsState) (tenurePin : Bool) :
      s.phase = .idle →
      (tenurePin = true → s.oldActive = false) →
      YfsStep s { s with
        phase            := .postRecoverIdle
        tenuredKind      := if tenurePin then .tenuredOld else .young
        flagOverflow     := false
        flagTenured      := false
        recOverflow      := false
        recTenured       := false
        cardTableTenured := if tenurePin then .dirty else s.cardTableTenured
        stwCardWrites    := if tenurePin then 1 else 0 }

  /-- Worker claims `rOverflow` slice while another worker is materializing
      `allocBitmap` -> defers slice into `deferred[]` for retry. -/
  | deferOverflowSlice (s : YfsState) :
      s.phase = .initDone →
      s.overflowScanned = false →
      s.overflowDeferred = false →
      YfsStep s { s with overflowDeferred := true }

  /-- Worker scans `rOverflow` (either direct OR via `deferred[]` retry):
      observes `flagOverflow = true`, scans EVERY card (including clean
      `cClean` -> forwards `edgeOverflowCleanCSet := false`), clears non-zero
      `cardSnapshot` bytes, and propagates ONLY genuine `.dirty` cards to
      `oldDeltaCards` when `oldActive = true`. -/
  | scanOverflow (s : YfsState) :
      s.phase = .initDone →
      s.overflowScanned = false →
      YfsStep s { s with
        overflowDeferred      := false
        overflowScanned       := true
        edgeOverflowCleanCSet := if s.flagOverflow || s.snapOverflowClean.isNonZero
                                 then false else s.edgeOverflowCleanCSet
        oldDeltaOverflowClean := s.oldDeltaOverflowClean ||
                                 (s.oldActive && (s.snapOverflowClean == .dirty))
        oldDeltaOverflowDirty := s.oldDeltaOverflowDirty ||
                                 (s.oldActive && (s.snapOverflowDirty == .dirty))
        snapOverflowClean     := .clean
        snapOverflowDirty     := .clean }

  /-- Worker scans `rTenured` (whether still `YOUNG` or in-place tenured `OLD`):
      observes `flagTenured = true`, forwards `edgeTenuredCleanCSet := false`,
      and clears `cardSnapshot`. -/
  | scanTenured (s : YfsState) :
      s.phase = .initDone →
      s.tenuredScanned = false →
      YfsStep s { s with
        tenuredScanned       := true
        edgeTenuredCleanCSet := if s.flagTenured || s.snapTenuredClean.isNonZero
                                then false else s.edgeTenuredCleanCSet
        snapTenuredClean     := .clean }

  /-- `fork()` child recovery mid-Young-GC (`HelixHeap_AfterForkChild`,
      `HelixHeap.c:2659-2683`): parent forked during `.initDone` before
      `scanTenured` completed. Child clears `YOUNG_FULL_SCAN` on all regions,
      conservatively dirties `cardTableTenured := .dirty` whenever `rTenured`
      already had `YOUNG_FULL_SCAN` and `state == OLD` (so it left
      `youngRegionBitmap`), and clears `cardSnapshot` before resuming child. -/
  | forkRecoverChild (s : YfsState) :
      s.phase = .initDone →
      YfsStep s { s with
        phase             := .postRecoverIdle
        cardTableTenured  := if s.flagTenured && (s.tenuredKind == .tenuredOld)
                             then .dirty else s.cardTableTenured
        flagOverflow      := false
        flagTenured       := false
        recOverflow       := false
        recTenured        := false
        snapOverflowClean := .clean
        snapOverflowDirty := .clean
        snapTenuredClean  := .clean
        overflowDeferred  := false }

  /-- Subsequent Young GC cycle after `csetCount == 0` skip or `fork()` child
      recovery (`.postRecoverIdle`): `rOverflow` is still `.young` (gets
      `YOUNG_FULL_SCAN` or enters CSet); `rTenured` gets `YOUNG_FULL_SCAN` ONLY
      if still `.young`, otherwise (`.tenuredOld`) relies strictly on
      `cardTableTenured` being non-clean to update `edgeTenuredCleanCSet`
      before reclaiming CSet (`csetReclaimed := true`). -/
  | nextYoungGCAfterRecover (s : YfsState) :
      s.phase = .postRecoverIdle →
      YfsStep s { s with
        phase                 := .nextYgcDone
        edgeOverflowCleanCSet := false
        edgeTenuredCleanCSet  := if (s.tenuredKind == .young) || s.cardTableTenured.isNonZero
                                 then false else s.edgeTenuredCleanCSet
        flagOverflow          := false
        flagTenured           := false
        csetReclaimed         := true }

  /-- `HelixHeap_RunYoungEvacTask` worker join barrier after all slices finish. -/
  | joinWorkers (s : YfsState) :
      s.phase = .initDone →
      s.overflowScanned = true →
      s.overflowDeferred = false →
      s.tenuredScanned = true →
      YfsStep s { s with phase := .workersJoined }

  /-- Post-`RunYoungEvacTask` & post-residual-drain quiescent cleanup outside STW:
      iterates the exact recorded list `youngReclaimIds[0 .. youngFullScanCount)`
      and clears `YOUNG_FULL_SCAN` on BOTH `rOverflow` AND in-place tenured `rTenured`! -/
  | clearRecordedFlags (s : YfsState) :
      s.phase = .workersJoined →
      YfsStep s { s with
        phase        := .cleared
        flagOverflow := if s.recOverflow then false else s.flagOverflow
        flagTenured  := if s.recTenured  then false else s.flagTenured
        recOverflow  := false
        recTenured   := false }

  /-- `Finish-Young` STW reclaims Young CSet regions. -/
  | finishYoungSTW (s : YfsState) :
      s.phase = .cleared →
      YfsStep s { s with
        phase         := .finished
        csetReclaimed := true }

inductive YfsReachable (oldAct : Bool) : YfsState → Prop where
  | init : YfsReachable oldAct (yfsInit oldAct)
  | step {s s' : YfsState} : YfsReachable oldAct s → YfsStep s s' → YfsReachable oldAct s'

def YfsInv (oldAct : Bool) (s : YfsState) : Prop :=
  s.oldActive = oldAct ∧
  s.oldDeltaOverflowClean = false ∧
  (s.phase = .idle →
    s.stwCardWrites = 0 ∧
    s.flagOverflow = false ∧ s.flagTenured = false ∧
    s.recOverflow = false ∧ s.recTenured = false ∧
    s.snapOverflowClean = .clean ∧ s.snapOverflowDirty = .clean ∧
    s.snapTenuredClean = .clean ∧ s.csetReclaimed = false) ∧
  (s.phase = .initDone →
    s.stwCardWrites = 0 ∧
    s.flagOverflow = true ∧ s.flagTenured = true ∧
    s.recOverflow = true ∧ s.recTenured = true ∧
    s.csetReclaimed = false ∧
    (s.overflowScanned = false → s.snapOverflowClean = .clean ∧ s.snapOverflowDirty = .dirty) ∧
    (s.overflowScanned = true →
      s.edgeOverflowCleanCSet = false ∧
      s.snapOverflowClean = .clean ∧ s.snapOverflowDirty = .clean ∧
      (oldAct = true → s.oldDeltaOverflowDirty = true)) ∧
    (s.tenuredScanned = true →
      s.edgeTenuredCleanCSet = false ∧ s.snapTenuredClean = .clean)) ∧
  (s.phase = .workersJoined →
    s.stwCardWrites = 0 ∧
    s.recOverflow = true ∧ s.recTenured = true ∧
    s.csetReclaimed = false ∧
    s.edgeOverflowCleanCSet = false ∧ s.edgeTenuredCleanCSet = false ∧
    s.snapOverflowClean = .clean ∧ s.snapOverflowDirty = .clean ∧
    s.snapTenuredClean = .clean ∧
    (oldAct = true → s.oldDeltaOverflowDirty = true)) ∧
  ((s.phase = .cleared ∨ s.phase = .finished) →
    s.stwCardWrites = 0 ∧
    s.flagOverflow = false ∧ s.flagTenured = false ∧
    s.recOverflow = false ∧ s.recTenured = false ∧
    s.edgeOverflowCleanCSet = false ∧ s.edgeTenuredCleanCSet = false ∧
    s.snapOverflowClean = .clean ∧ s.snapOverflowDirty = .clean ∧
    s.snapTenuredClean = .clean ∧
    (oldAct = true → s.oldDeltaOverflowDirty = true)) ∧
  (s.phase = .postRecoverIdle →
    s.flagOverflow = false ∧ s.flagTenured = false ∧
    s.recOverflow = false ∧ s.recTenured = false ∧
    s.snapOverflowClean = .clean ∧ s.snapOverflowDirty = .clean ∧
    s.snapTenuredClean = .clean ∧ s.csetReclaimed = false ∧
    (s.tenuredKind = .tenuredOld → s.cardTableTenured = .dirty)) ∧
  (s.phase = .nextYgcDone →
    s.flagOverflow = false ∧ s.flagTenured = false ∧
    s.edgeOverflowCleanCSet = false ∧ s.edgeTenuredCleanCSet = false ∧
    s.snapOverflowClean = .clean ∧ s.snapOverflowDirty = .clean ∧
    s.snapTenuredClean = .clean)

private theorem yfsInv_init (oldAct : Bool) : YfsInv oldAct (yfsInit oldAct) := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; rcases h with h | h <;> cases h
  · intro h; cases h
  · intro h; cases h

private theorem yfsInv_step {oldAct : Bool} {s s' : YfsState}
    (hi : YfsInv oldAct s) (hs : YfsStep s s') : YfsInv oldAct s' := by
  rcases hi with ⟨hOld, hNoSpur, hIdle, hInit, hJoin, hDone, hRecIdle, hNextDone⟩
  cases hs with
  | initYoungSTW tenurePin hp _ =>
      refine ⟨hOld, hNoSpur, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro _
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
        · intro _; exact ⟨rfl, rfl⟩
        · intro h; cases h
        · intro h; cases h
      · intro h; cases h
      · intro h; rcases h with h | h <;> cases h
      · intro h; cases h
      · intro h; cases h
  | initYoungSkipZeroCSet tenurePin hp _ =>
      have hi0 := hIdle hp
      refine ⟨hOld, hNoSpur, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; rcases h with h | h <;> cases h
      · intro _
        refine ⟨rfl, rfl, rfl, rfl,
                hi0.2.2.2.2.2.1, hi0.2.2.2.2.2.2.1, hi0.2.2.2.2.2.2.2.1, hi0.2.2.2.2.2.2.2.2, ?_⟩
        intro hTen
        cases tenurePin
        · simp at hTen
        · rfl
      · intro h; cases h
  | deferOverflowSlice hp _ _ =>
      have hi1 := hInit hp
      refine ⟨hOld, hNoSpur, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; rw [hp] at h; cases h
      · intro _; exact hi1
      · intro h; rw [hp] at h; cases h
      · intro h; rcases h with h | h <;> (rw [hp] at h; cases h)
      · intro h; rw [hp] at h; cases h
      · intro h; rw [hp] at h; cases h
  | scanOverflow hp hUn =>
      have hi1 := hInit hp
      have hSnaps := hi1.2.2.2.2.2.2.1 hUn
      have hFlag : s.flagOverflow = true := hi1.2.1
      have hSC : s.snapOverflowClean = .clean := hSnaps.1
      have hSD : s.snapOverflowDirty = .dirty := hSnaps.2
      refine ⟨hOld, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hNoSpur, hSC]
      · intro h; rw [hp] at h; cases h
      · intro _
        refine ⟨hi1.1, hi1.2.1, hi1.2.2.1, hi1.2.2.2.1, hi1.2.2.2.2.1, hi1.2.2.2.2.2.1,
                ?_, ?_, hi1.2.2.2.2.2.2.2.2⟩
        · intro h; cases h
        · intro _
          refine ⟨by simp [hFlag], rfl, rfl, ?_⟩
          intro hAct
          simp [hOld, hAct, hSD]
      · intro h; rw [hp] at h; cases h
      · intro h; rcases h with h | h <;> (rw [hp] at h; cases h)
      · intro h; rw [hp] at h; cases h
      · intro h; rw [hp] at h; cases h
  | scanTenured hp _ =>
      have hi1 := hInit hp
      have hFlagT : s.flagTenured = true := hi1.2.2.1
      refine ⟨hOld, hNoSpur, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; rw [hp] at h; cases h
      · intro _
        refine ⟨hi1.1, hi1.2.1, hi1.2.2.1, hi1.2.2.2.1, hi1.2.2.2.2.1, hi1.2.2.2.2.2.1,
                hi1.2.2.2.2.2.2.1, hi1.2.2.2.2.2.2.2.1, ?_⟩
        intro _; exact ⟨by simp [hFlagT], rfl⟩
      · intro h; rw [hp] at h; cases h
      · intro h; rcases h with h | h <;> (rw [hp] at h; cases h)
      · intro h; rw [hp] at h; cases h
      · intro h; rw [hp] at h; cases h
  | forkRecoverChild hp =>
      have hi1 := hInit hp
      have hFlagT : s.flagTenured = true := hi1.2.2.1
      refine ⟨hOld, hNoSpur, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; rcases h with h | h <;> cases h
      · intro _
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hi1.2.2.2.2.2.1, ?_⟩
        intro hTen
        dsimp only at hTen
        simp [hFlagT, hTen]
      · intro h; cases h
  | nextYoungGCAfterRecover hp =>
      have hiR := hRecIdle hp
      refine ⟨hOld, hNoSpur, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro h; rcases h with h | h <;> cases h
      · intro h; cases h
      · intro _
        refine ⟨rfl, rfl, rfl, ?_, hiR.2.2.2.2.1, hiR.2.2.2.2.2.1, hiR.2.2.2.2.2.2.1⟩
        cases hk : s.tenuredKind
        · simp
        · have hDirty := hiR.2.2.2.2.2.2.2.2 hk
          simp [hDirty, CardVal.isNonZero]
  | joinWorkers hp hOv _ hTen =>
      have hi1 := hInit hp
      have hOvPost := hi1.2.2.2.2.2.2.2.1 hOv
      have hTenPost := hi1.2.2.2.2.2.2.2.2 hTen
      refine ⟨hOld, hNoSpur, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · intro _
        exact ⟨hi1.1, hi1.2.2.2.1, hi1.2.2.2.2.1, hi1.2.2.2.2.2.1, hOvPost.1, hTenPost.1,
               hOvPost.2.1, hOvPost.2.2.1, hTenPost.2, hOvPost.2.2.2⟩
      · intro h; rcases h with h | h <;> cases h
      · intro h; cases h
      · intro h; cases h
  | clearRecordedFlags hp =>
      have hi2 := hJoin hp
      refine ⟨hOld, hNoSpur, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro _
        exact ⟨hi2.1, by simp [hi2.2.1], by simp [hi2.2.2.1], rfl, rfl,
               hi2.2.2.2.2.1, hi2.2.2.2.2.2.1, hi2.2.2.2.2.2.2.1,
               hi2.2.2.2.2.2.2.2.1, hi2.2.2.2.2.2.2.2.2.1, hi2.2.2.2.2.2.2.2.2.2⟩
      · intro h; cases h
      · intro h; cases h
  | finishYoungSTW hp =>
      have hi3 := hDone (Or.inl hp)
      refine ⟨hOld, hNoSpur, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro h; cases h
      · intro h; cases h
      · intro _; exact hi3
      · intro h; cases h
      · intro h; cases h

/-- Main Unbounded Theorem for O(1) `HELIX_REGION_FLAG_YOUNG_FULL_SCAN`:
    For ALL reachable executions (`oldActive = false` or `true`, direct or
    `deferred[]` bitmap-materialization retry, in-place tenuring to `OLD`,
    `csetCount == 0` skip + next Young GC, and mid-cycle `fork()` child
    recovery + next Young GC):
    1. Zero spurious `oldDeltaCards` pollution on clean cards.
    2. Whenever `csetCount > 0` runs (`phase = .initDone / .workersJoined /
       .cleared / .finished`), `Init-Young` STW performs `0` card-table writes!
    3. Whenever Young CSet is reclaimed (`csetReclaimed = true`, whether on the
       primary cycle `.finished` OR after `csetCount == 0` skip / `fork()`
       child recovery on `.nextYgcDone`), ZERO dangling Young->CSet pointers
       remain in `rOverflow` or `rTenured`, ALL `YOUNG_FULL_SCAN` flags are
       cleared, and `cardSnapshot` is completely clean; on the primary cycle
       `.finished`, any pre-existing `DIRTY` card during `oldActive = true`
       was strictly preserved into `oldDeltaCards`. -/
theorem young_full_scan_reachable_safe (oldAct : Bool) {s : YfsState}
    (hr : YfsReachable oldAct s) :
    s.oldDeltaOverflowClean = false ∧
    ((s.phase = .initDone ∨ s.phase = .workersJoined ∨ s.phase = .cleared ∨ s.phase = .finished) →
      s.stwCardWrites = 0) ∧
    (s.csetReclaimed = true →
      s.edgeOverflowCleanCSet = false ∧
      s.edgeTenuredCleanCSet = false ∧
      s.flagOverflow = false ∧
      s.flagTenured = false ∧
      s.snapOverflowClean = .clean ∧
      s.snapOverflowDirty = .clean ∧
      s.snapTenuredClean = .clean ∧
      (s.phase = .finished → oldAct = true → s.oldDeltaOverflowDirty = true)) := by
  have hi : YfsInv oldAct s := by
    induction hr with
    | init => exact yfsInv_init oldAct
    | step _ hs ih => exact yfsInv_step ih hs
  rcases hi with ⟨_, hNoSpur, hIdle, hInit, hJoin, hDone, hRecIdle, hNextDone⟩
  refine ⟨hNoSpur, ?_, ?_⟩
  · intro hp
    rcases hp with hp | hp | hp | hp
    · exact (hInit hp).1
    · exact (hJoin hp).1
    · exact (hDone (Or.inl hp)).1
    · exact (hDone (Or.inr hp)).1
  · intro hRec
    cases hp : s.phase
    · exfalso; have h := (hIdle hp).2.2.2.2.2.2.2.2; rw [h] at hRec; cases hRec
    · exfalso; have h := (hInit hp).2.2.2.2.2.1; rw [h] at hRec; cases hRec
    · exfalso; have h := (hJoin hp).2.2.2.1; rw [h] at hRec; cases hRec
    · have h := hDone (Or.inl hp)
      exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.1, h.2.2.1,
             h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
             fun hFin => by cases hFin⟩
    · have h := hDone (Or.inr hp)
      exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.1, h.2.2.1,
             h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
             fun _ hAct => h.2.2.2.2.2.2.2.2.2.2 hAct⟩
    · exfalso; have h := (hRecIdle hp).2.2.2.2.2.2.2.1; rw [h] at hRec; cases hRec
    · have h := hNextDone hp
      exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1,
             h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2,
             fun hFin => by cases hFin⟩

/-- Exact STW card-write elimination theorem tied directly to `YfsReachable`:
    for every reachable active Young GC (`csetCount > 0`, `phase = .initDone`)
    and every `k >= 1` overflow/pinned regions of `cardsPerRegion >= 1` cards,
    `s.stwCardWrites = 0 < k * cardsPerRegion` (vs `364 * 16384 = 5,963,776`
    bytes in the legacy 12 GiB / 8 MiB STW `memset`). -/
theorem young_full_scan_zero_stw_card_writes (oldAct : Bool) {s : YfsState}
    (hr : YfsReachable oldAct s) (hp : s.phase = .initDone)
    (k cardsPerRegion : Nat) (hk : k ≥ 1) (hc : cardsPerRegion ≥ 1) :
    s.stwCardWrites = 0 ∧ s.stwCardWrites < k * cardsPerRegion ∧ 364 * 16384 = 5963776 := by
  have h0 := (young_full_scan_reachable_safe oldAct hr).2.1 (Or.inl hp)
  exact ⟨h0, by rw [h0]; exact Nat.mul_pos hk hc, rfl⟩

/-- Constructive positive witnesses covering ALL FOUR lifecycle paths:
    (a) `oldActive = true` with `deferred[]` retry preserving `oldDeltaCards`
        and clearing all flags/snapshots with `0` STW card writes;
    (b) `oldActive = false` with in-place tenuring `rTenured -> OLD`, proving
        `flagTenured = false` after `Finish-Young`;
    (c) `csetCount == 0` skip with in-place tenuring `rTenured -> OLD` followed
        by next Young GC (`edgeTenuredCleanCSet = false`, `flagTenured = false`);
    (d) `fork()` child recovery mid-Young-GC on in-place tenured `rTenured -> OLD`
        followed by child's next Young GC (`edgeTenuredCleanCSet = false`). -/
theorem young_full_scan_full_witness :
    (∃ s : YfsState, YfsReachable true s ∧
      s.csetReclaimed = true ∧
      s.edgeOverflowCleanCSet = false ∧
      s.edgeTenuredCleanCSet = false ∧
      s.oldDeltaOverflowDirty = true ∧
      s.oldDeltaOverflowClean = false ∧
      s.flagOverflow = false ∧ s.flagTenured = false) ∧
    (∃ s : YfsState, YfsReachable false s ∧
      s.csetReclaimed = true ∧
      s.tenuredKind = .tenuredOld ∧
      s.edgeTenuredCleanCSet = false ∧
      s.flagTenured = false) ∧
    (∃ s : YfsState, YfsReachable false s ∧
      s.phase = .nextYgcDone ∧
      s.csetReclaimed = true ∧
      s.tenuredKind = .tenuredOld ∧
      s.edgeTenuredCleanCSet = false ∧
      s.flagTenured = false) ∧
    (∃ s : YfsState, YfsReachable false s ∧
      s.phase = .nextYgcDone ∧
      s.csetReclaimed = true ∧
      s.tenuredKind = .tenuredOld ∧
      s.cardTableTenured = .dirty ∧
      s.edgeTenuredCleanCSet = false ∧
      s.flagTenured = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have r0 : YfsReachable true (yfsInit true) := .init
    have r1 := YfsReachable.step r0 (YfsStep.initYoungSTW _ false rfl (by intro h; cases h))
    have r2 := YfsReachable.step r1 (YfsStep.deferOverflowSlice _ rfl rfl rfl)
    have r3 := YfsReachable.step r2 (YfsStep.scanOverflow _ rfl rfl)
    have r4 := YfsReachable.step r3 (YfsStep.scanTenured _ rfl rfl)
    have r5 := YfsReachable.step r4 (YfsStep.joinWorkers _ rfl rfl rfl rfl)
    have r6 := YfsReachable.step r5 (YfsStep.clearRecordedFlags _ rfl)
    have r7 := YfsReachable.step r6 (YfsStep.finishYoungSTW _ rfl)
    exact ⟨_, r7, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have r0 : YfsReachable false (yfsInit false) := .init
    have r1 := YfsReachable.step r0 (YfsStep.initYoungSTW _ true rfl (fun _ => rfl))
    have r2 := YfsReachable.step r1 (YfsStep.scanOverflow _ rfl rfl)
    have r3 := YfsReachable.step r2 (YfsStep.scanTenured _ rfl rfl)
    have r4 := YfsReachable.step r3 (YfsStep.joinWorkers _ rfl rfl rfl rfl)
    have r5 := YfsReachable.step r4 (YfsStep.clearRecordedFlags _ rfl)
    have r6 := YfsReachable.step r5 (YfsStep.finishYoungSTW _ rfl)
    exact ⟨_, r6, rfl, rfl, rfl, rfl⟩
  · have r0 : YfsReachable false (yfsInit false) := .init
    have r1 := YfsReachable.step r0 (YfsStep.initYoungSkipZeroCSet _ true rfl (fun _ => rfl))
    have r2 := YfsReachable.step r1 (YfsStep.nextYoungGCAfterRecover _ rfl)
    exact ⟨_, r2, rfl, rfl, rfl, rfl, rfl⟩
  · have r0 : YfsReachable false (yfsInit false) := .init
    have r1 := YfsReachable.step r0 (YfsStep.initYoungSTW _ true rfl (fun _ => rfl))
    have r2 := YfsReachable.step r1 (YfsStep.forkRecoverChild _ rfl)
    have r3 := YfsReachable.step r2 (YfsStep.nextYoungGCAfterRecover _ rfl)
    exact ⟨_, r3, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Constructive negative counterexample #1: if the `deferred[]` retry loop
    omits checking `flagOverflow` and skips clean `cardSnapshot` entries,
    `Finish-Young` reclaims CSet while `edgeOverflowCleanCSet = true` (dangling)! -/
theorem broken_deferred_ignores_full_scan_misses_cset_edge :
    let s1 : YfsState := { yfsInit true with
      phase := .initDone, flagOverflow := true, recOverflow := true,
      snapOverflowClean := .clean, snapOverflowDirty := .dirty }
    let s2 : YfsState := { s1 with overflowDeferred := true }
    -- BROKEN deferred retry: checks ONLY `snapOverflowClean.isNonZero`, ignoring `flagOverflow`!
    let s3 : YfsState := { s2 with
      overflowDeferred      := false
      overflowScanned       := true
      edgeOverflowCleanCSet := if s2.snapOverflowClean.isNonZero then false else s2.edgeOverflowCleanCSet
      csetReclaimed         := true }
    s3.csetReclaimed = true ∧ s3.edgeOverflowCleanCSet = true := by
  decide

/-- Constructive negative counterexample #2: if post-scan cleanup clears
    `YOUNG_FULL_SCAN` only over `youngRegionBitmap` (ignoring `rTenured` which
    was tenured in-place to `OLD` and removed from `youngRegionBitmap`), then
    `flagTenured` leaks as `true` permanently across future Young GCs! -/
theorem broken_young_bitmap_only_clear_leaks_tenured_flag :
    let s1 : YfsState := { yfsInit false with
      phase := .workersJoined, overflowKind := .young, tenuredKind := .tenuredOld,
      flagOverflow := true, flagTenured := true, recOverflow := true, recTenured := true }
    -- BROKEN clear: clears ONLY regions whose kind is `.young`!
    let s2 : YfsState := { s1 with
      phase        := .finished
      csetReclaimed := true
      flagOverflow := if s1.overflowKind == .young then false else s1.flagOverflow
      flagTenured  := if s1.tenuredKind == .young then false else s1.flagTenured }
    s2.csetReclaimed = true ∧ s2.tenuredKind = .tenuredOld ∧ s2.flagTenured = true := by
  decide

/-- Real 2-cycle theorem over `YfsReachable` + constructive negative counterexample
    for `csetCount == 0` skip AND mid-Young-GC `fork()` child recovery on an
    in-place tenured `OLD` region:
    1. For EVERY reachable state that entered `.postRecoverIdle` (either via
       `initYoungSkipZeroCSet` OR via `forkRecoverChild`) with `tenuredKind = .tenuredOld`,
       `flagTenured = false`, `cardTableTenured = .dirty`, and the subsequent
       `nextYoungGCAfterRecover` strictly yields `edgeTenuredCleanCSet = false`;
    2. If EITHER `initYoungSkipZeroCSet` OR `forkRecoverChild` clears
       `flagTenured := false` WITHOUT dirtying `cardTableTenured` on `.tenuredOld`,
       then executing the exact `YfsStep.nextYoungGCAfterRecover` transition
       reclaims CSet while leaving `edgeTenuredCleanCSet = true` (dangling UAF)! -/
theorem skip_cset_zero_tenured_old_card_safety :
    (∀ s : YfsState, YfsReachable false s → s.phase = .postRecoverIdle →
      s.tenuredKind = .tenuredOld →
      s.flagTenured = false ∧ s.cardTableTenured = .dirty ∧
      ∀ s', YfsStep s s' → s'.csetReclaimed = true → s'.edgeTenuredCleanCSet = false) ∧
    (∃ sBroken sAfter : YfsState,
      -- Broken skip/fork state: tenured to OLD, cleared flag, left card CLEAN!
      sBroken = { yfsInit false with
        phase := .postRecoverIdle, tenuredKind := .tenuredOld,
        flagTenured := false, cardTableTenured := .clean } ∧
      YfsStep sBroken sAfter ∧
      sAfter.csetReclaimed = true ∧
      sAfter.edgeTenuredCleanCSet = true) := by
  constructor
  · intro s hr hp hTen
    have hi : YfsInv false s := by
      clear hp hTen
      induction hr with
      | init => exact yfsInv_init false
      | step _ hs ih => exact yfsInv_step ih hs
    rcases hi with ⟨_, _, _, _, _, _, hRecIdle, _⟩
    have hR := hRecIdle hp
    refine ⟨hR.2.1, hR.2.2.2.2.2.2.2.2 hTen, ?_⟩
    intro s' hStep hRec
    have hr' : YfsReachable false s' := YfsReachable.step hr hStep
    exact (young_full_scan_reachable_safe false hr').2.2 hRec |>.2.1
  · let sBroken : YfsState := { yfsInit false with
      phase := .postRecoverIdle, tenuredKind := .tenuredOld,
      flagTenured := false, cardTableTenured := .clean }
    have hStep := YfsStep.nextYoungGCAfterRecover sBroken rfl
    exact ⟨sBroken, _, rfl, hStep, rfl, rfl⟩

/-!
## 8. Unbounded Live-Filtered Verified-Start Card Scan & Dekker Snapshot Proof

Models the exact synchronization and safety invariant enabling `verifiedObjectStart = true`
during `helix_workerYoungEvac` Step 1 (`scanCardPreciseSlotsEx` /
`helix_scanYoungRangePreciseSlotsEx`) and Step 2 (`HELIX_YOUNG_ITEM_VERIFIED_TAG`)
whenever `youngOldLiveValid` (snapshotted inside `Init-Young STW` while `youngGcActive = true`)
is `true`:

1. **Dekker Exclusion (`HelixYoungGC.c` ↔ `HelixOldEvac.c`)**:
   - `CollectYoung` executes `CAS(youngGcActive, false -> true, seq_cst)` BEFORE
     snapshotting `youngOldLiveValid := load(oldLiveBitmapValid, seq_cst)`.
   - `CollectOld` executes `wasValid := exchange(oldLiveBitmapValid, false, seq_cst)`
     and if `wasValid && load(youngGcActive, seq_cst)`, blocks in `helix_waitYoungGcIdle`
     until `youngGcActive == false` BEFORE zeroing `liveBitmap`.
   - Therefore, whenever `youngOldLiveValid == true`, `liveBitmap` remains immutable and
     authoritative for the entire duration of the in-flight Young GC (even if a concurrent
     Old GC invalidates `oldLiveBitmapValid` mid-cycle and waits to preclear).

2. **Zero-TOCTOU Coupling (`filterLiveOld ↔ cardVerified`)**:
   - Passing the single snapshotted `youngOldLiveValid` boolean into BOTH the pre-TAMS
     `liveBitmap` filter (`filterLiveOld`) AND `sctx.verifiedObjectStart` (`cardVerified`)
     guarantees that dead pre-TAMS corpses (which may hold stale interior pointers into
     recycled `HELIX_BM_ANCHORS_ONLY` Young CSet regions) are NEVER visited with
     `verifiedObjectStart = true`.
   - Meanwhile, all live pre-TAMS (`liveBitmap == 1`) and post-TAMS (`addr >= tams`) Old
     and pinned-Young parents pass `verifiedObjectStart = true`, eliminating
     `VerifyAndMaterializeObjectStartInSlice` linear dead-TLAB walks in BOTH Step 1 and
     transitive Step 2 (`HELIX_YOUNG_ITEM_VERIFIED_TAG`) during steady-state Young GCs.
   - When `youngOldLiveValid == false` (co-running Old Phase 1 Mark, post-`fork()` recovery),
     `cardVerified` falls back to `!oldReclaimedEver`, keeping unverified corpses strictly
     quarantined.
-/

structure VcsState where
  oldReclaimedEver     : Bool
  oldLiveBitmapValid   : Bool
  liveBitmapZeroed     : Bool
  youngGcActive        : Bool
  youngSnapshotTaken   : Bool
  youngOldLiveSnap     : Bool
  oldWaitingYoung      : Bool
  -- Whether dead pre-TAMS Old/Pinned-Young corpses hold stale interior pointers
  -- into recycled `HELIX_BM_ANCHORS_ONLY` Young CSet regions.
  deadCorpseHasStale   : Bool
  -- Whether this Young GC cycle has scanned Step 1 & Step 2, whether Step 1
  -- visited a dead pre-TAMS corpse holding a stale interior pointer, and
  -- whether Step 2 items carry `HELIX_YOUNG_ITEM_VERIFIED_TAG`.
  step1Scanned         : Bool
  step1VisitedCorpse   : Bool
  step2Drained         : Bool
  step2VerifiedTag     : Bool
  -- Telemetry: number of `VerifyAndMaterializeObjectStartInSlice` walks performed
  -- on valid live targets in the current/last Young GC.
  sliceWalkCalls       : Nat
  -- Safety oracles (must stay `false` on every reachable state).
  interiorCorrupted    : Bool
  liveBitmapUseAfter0  : Bool
  liveEdgeMissed       : Bool
  deriving DecidableEq, Repr

def vcsInit : VcsState :=
  { oldReclaimedEver    := false
    oldLiveBitmapValid  := false
    liveBitmapZeroed    := true
    youngGcActive       := false
    youngSnapshotTaken  := false
    youngOldLiveSnap    := false
    oldWaitingYoung     := false
    deadCorpseHasStale  := false
    step1Scanned        := false
    step1VisitedCorpse  := false
    step2Drained        := false
    step2VerifiedTag    := false
    sliceWalkCalls      := 0
    interiorCorrupted   := false
    liveBitmapUseAfter0 := false
    liveEdgeMissed      := false }

/-- Exact runtime rule for whether `scanCardPreciseSlotsEx` /
    `helix_scanYoungRangePreciseSlotsEx` may set `cardVerified = true`. -/
def vcsCardVerified (oldReclaimedEver filterLiveOld : Bool) : Bool :=
  (!oldReclaimedEver) || filterLiveOld

/-- Exact runtime rule for Step 2 (`HELIX_YOUNG_ITEM_VERIFIED_TAG`). -/
def vcsStep2Verified (oldReclaimedEver itemTag : Bool) : Bool :=
  (!oldReclaimedEver) || itemTag

def vcsStep1Next (s : VcsState) : VcsState :=
  let filter := s.youngOldLiveSnap
  let cv := vcsCardVerified s.oldReclaimedEver filter
  let readZeroed := filter && s.liveBitmapZeroed
  let corpseVisited := (!filter) && s.deadCorpseHasStale
  let badInterior := corpseVisited && cv
  let walks := s.sliceWalkCalls + (if cv then 0 else 1)
  { s with
    step1Scanned        := true
    step1VisitedCorpse  := corpseVisited
    step2VerifiedTag    := cv
    sliceWalkCalls      := walks
    interiorCorrupted   := s.interiorCorrupted || badInterior
    liveBitmapUseAfter0 := s.liveBitmapUseAfter0 || readZeroed
    -- Scanning pre-TAMS live Old objects with `filter = true` against a zeroed
    -- `liveBitmap` treats live Old parents as dead and drops live Old->Young edges.
    liveEdgeMissed      := s.liveEdgeMissed || readZeroed }

def vcsStep2Next (s : VcsState) : VcsState :=
  let iv := vcsStep2Verified s.oldReclaimedEver s.step2VerifiedTag
  let badStep2 := s.step1VisitedCorpse && iv
  let walks := s.sliceWalkCalls + (if iv then 0 else 1)
  { s with
    step2Drained      := true
    sliceWalkCalls    := walks
    interiorCorrupted := s.interiorCorrupted || badStep2 }

inductive VcsStep : VcsState → VcsState → Prop where
  /-- Old GC Final-Mark (or Full STW) publishes valid `liveBitmap`, flips
      `oldReclaimedEver = true`, `oldLiveBitmapValid = true`, and dead pre-TAMS
      corpses may now hold stale interior pointers into future recycled CSet
      regions. Runtime guard (`HelixOldEvac.c` `helix_collectOldImpl`):
      `youngGcBlocked = true` and `helix_waitYoungGcIdle` strictly precede
      Final-Mark STW under `gcCycleLock`, guaranteeing `youngGcActive = false`
      and `oldWaitingYoung = false` at publication. -/
  | finalMarkPublish (s : VcsState)
      (hIdle : s.youngGcActive = false)
      (hNotWait : s.oldWaitingYoung = false) :
      VcsStep s
        { s with
          oldReclaimedEver   := true
          oldLiveBitmapValid := true
          liveBitmapZeroed   := false
          youngSnapshotTaken := false
          youngOldLiveSnap   := false
          deadCorpseHasStale := true
          step1Scanned       := false
          step1VisitedCorpse := false
          step2Drained       := false }

  /-- `helix_collectYoungImpl` executes `CAS(youngGcActive, false -> true, seq_cst)`
      outside STW. Deliberately has NO `oldWaitingYoung = false` guard: during
      Old preclear drain before `youngGcBlocked` is armed, another Young GC may
      claim `youngGcActive` and later snapshot `oldLiveBitmapValid = false`. -/
  | youngClaimActive (s : VcsState)
      (hIdle : s.youngGcActive = false) :
      VcsStep s
        { s with
          youngGcActive      := true
          youngSnapshotTaken := false
          youngOldLiveSnap   := false
          step1Scanned       := false
          step1VisitedCorpse := false
          step2Drained       := false
          step2VerifiedTag   := false
          sliceWalkCalls     := 0 }

  /-- `helix_collectYoungImpl` captures `youngOldLiveSnap := load(oldLiveBitmapValid, seq_cst)`
      inside Init-Young STW. Separated from `youngClaimActive` so
      `oldInvalidateWhileYoungActive` can interleave between CAS and Init-Young STW. -/
  | youngInitStwSnapshot (s : VcsState)
      (hYoung : s.youngGcActive = true)
      (hNoSnap : s.youngSnapshotTaken = false) :
      VcsStep s
        { s with
          youngSnapshotTaken := true
          youngOldLiveSnap   := s.oldLiveBitmapValid }

  /-- `helix_collectYoungImpl` early abort before Step 1/2: clears
      `youngGcActive` and `youngOldLiveSnap`. -/
  | youngAbortEarly (s : VcsState)
      (hYoung : s.youngGcActive = true)
      (hNotS1 : s.step1Scanned = false) :
      VcsStep s
        { s with
          youngGcActive      := false
          youngSnapshotTaken := false
          youngOldLiveSnap   := false
          step1VisitedCorpse := false }

  /-- Mid-evacuation abort/rescue after Step 1 (`evacAbortState != NORMAL`,
      worker join + emergency-pin rescue in Finish-Young STW before Step 2
      drains): flips `oldReclaimedEver := true`, `deadCorpseHasStale := true`,
      and clears `youngGcActive` / `youngOldLiveSnap`. -/
  | youngAbortAfterStep1 (s : VcsState)
      (hYoung : s.youngGcActive = true)
      (hS1 : s.step1Scanned = true)
      (hNotS2 : s.step2Drained = false) :
      VcsStep s
        { s with
          oldReclaimedEver   := true
          deadCorpseHasStale := true
          youngGcActive      := false
          youngSnapshotTaken := false
          youngOldLiveSnap   := false
          step1VisitedCorpse := false }

  /-- Concurrent `helix_collectOldImpl` (serialized by `gcCycleLock`, hence
      `oldWaitingYoung = false`) executes
      `wasValid := exchange(oldLiveBitmapValid, false, seq_cst)`.
      Case A: `wasValid && youngGcActive` → MUST wait in `helix_waitYoungGcIdle`
      (leaves `liveBitmapZeroed = false` until `youngGcActive = false`). -/
  | oldInvalidateWhileYoungActive (s : VcsState)
      (hNotWait : s.oldWaitingYoung = false)
      (hYoung : s.youngGcActive = true)
      (hValid : s.oldLiveBitmapValid = true) :
      VcsStep s
        { s with
          oldLiveBitmapValid := false
          oldWaitingYoung    := true }

  /-- Concurrent `helix_collectOldImpl` (serialized by `gcCycleLock`, hence
      `oldWaitingYoung = false`) invalidates `oldLiveBitmapValid` when
      `!(wasValid && youngGcActive)` (`hNoConflict`) and immediately zeros
      `liveBitmap` for Old Phase 1 Mark. Notice there is NO guard on
      `youngOldLiveSnap` — non-interference with any in-flight Young GC is
      proved purely from `gcCycleLock` (`hNotWait`) + Dekker check (`hNoConflict`). -/
  | oldInvalidateAndZeroIdle (s : VcsState)
      (hNotWait : s.oldWaitingYoung = false)
      (hNoConflict : s.youngGcActive = false ∨ s.oldLiveBitmapValid = false) :
      VcsStep s
        { s with
          oldLiveBitmapValid := false
          liveBitmapZeroed   := true
          oldWaitingYoung    := false }

  /-- `helix_workerYoungEvac` Step 1 card scan using the SINGLE snapshotted boolean
      `filter := s.youngOldLiveSnap` for BOTH `filterLiveOld` and `cardVerified`. -/
  | youngStep1Scan (s : VcsState)
      (hYoung : s.youngGcActive = true)
      (hSnap : s.youngSnapshotTaken = true)
      (hNotYet : s.step1Scanned = false) :
      VcsStep s (vcsStep1Next s)

  /-- `helix_workerYoungEvac` Step 2 draining evacuated To-Space items with
      `HELIX_YOUNG_ITEM_VERIFIED_TAG` propagation and corpse-reachability check. -/
  | youngStep2Drain (s : VcsState)
      (hYoung : s.youngGcActive = true)
      (hS1 : s.step1Scanned = true)
      (hNotYet : s.step2Drained = false) :
      VcsStep s (vcsStep2Next s)

  /-- `Finish-Young` completes normally: clears `youngGcActive := false` and
      `youngOldLiveSnap := false`. If `oldWaitingYoung = true`, Old GC #2 can
      now proceed to zero `liveBitmap`. -/
  | youngFinish (s : VcsState)
      (hYoung : s.youngGcActive = true)
      (hS2 : s.step2Drained = true) :
      VcsStep s
        { s with
          youngGcActive      := false
          youngSnapshotTaken := false
          youngOldLiveSnap   := false
          step1VisitedCorpse := false }

  /-- `Finish-Young` with emergency-pin rescue (`helix_rescuePinnedCSetRegionsSTW`):
      flips `oldReclaimedEver := true` (and `deadCorpseHasStale := true` for
      rescued pinned regions) even before Old GC #1 completes
      (`oldLiveBitmapValid = false`). -/
  | youngFinishEmergencyPin (s : VcsState)
      (hYoung : s.youngGcActive = true)
      (hS2 : s.step2Drained = true) :
      VcsStep s
        { s with
          oldReclaimedEver   := true
          deadCorpseHasStale := true
          youngGcActive      := false
          youngSnapshotTaken := false
          youngOldLiveSnap   := false
          step1VisitedCorpse := false }

  /-- Waiting Old GC #2 wakes from `helix_waitYoungGcIdle` once `youngGcActive = false`
      and safely zeros `liveBitmap`. -/
  | oldDrainCompleteAndZero (s : VcsState)
      (hWait : s.oldWaitingYoung = true)
      (hIdle : s.youngGcActive = false) :
      VcsStep s
        { s with
          liveBitmapZeroed   := true
          oldWaitingYoung    := false }

  /-- Post-`fork()` child recovery (`HelixHeap_AfterForkChild`): single-threaded
      reset clears `oldLiveBitmapValid = false` and `youngGcActive = false`. -/
  | forkRecoverChild (s : VcsState) :
      VcsStep s
        { s with
          oldLiveBitmapValid := false
          liveBitmapZeroed   := true
          youngGcActive      := false
          youngSnapshotTaken := false
          youngOldLiveSnap   := false
          oldWaitingYoung    := false
          step1Scanned       := false
          step1VisitedCorpse := false
          step2Drained       := false }

inductive VcsReachable : VcsState → Prop where
  | init : VcsReachable vcsInit
  | step {s s' : VcsState} : VcsReachable s → VcsStep s s' → VcsReachable s'

def VcsInv (s : VcsState) : Prop :=
  s.interiorCorrupted = false ∧
  s.liveBitmapUseAfter0 = false ∧
  s.liveEdgeMissed = false ∧
  (s.deadCorpseHasStale = true → s.oldReclaimedEver = true) ∧
  (s.oldLiveBitmapValid = true → s.liveBitmapZeroed = false) ∧
  (s.youngOldLiveSnap = true →
    s.youngGcActive = true ∧
    s.liveBitmapZeroed = false ∧
    (s.oldLiveBitmapValid = true ∨ s.oldWaitingYoung = true)) ∧
  (s.oldWaitingYoung = true → s.oldLiveBitmapValid = false) ∧
  (s.step1VisitedCorpse = true → s.oldReclaimedEver = true ∧ s.step2VerifiedTag = false)

private theorem vcsInv_init : VcsInv vcsInit := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

private theorem vcsInv_step {s s' : VcsState} (hi : VcsInv s) (hs : VcsStep s s') :
    VcsInv s' := by
  rcases hi with ⟨hInt, hUaz, hMiss, hCorpse, hValidLive, hSnapLive, hWaitValid, hStep2Corpse⟩
  cases hs with
  | finalMarkPublish _ hNotWait =>
    refine ⟨hInt, hUaz, hMiss, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩
    · intro h; cases h
    · intro h; rw [hNotWait] at h; cases h
    · intro h; cases h
  | youngClaimActive _ =>
    refine ⟨hInt, hUaz, hMiss, hCorpse, hValidLive, ?_, hWaitValid, ?_⟩
    · intro h; cases h
    · intro h; cases h
  | youngInitStwSnapshot hYoung _ =>
    refine ⟨hInt, hUaz, hMiss, hCorpse, hValidLive, ?_, hWaitValid, hStep2Corpse⟩
    intro hSnap
    exact ⟨hYoung, hValidLive hSnap, Or.inl hSnap⟩
  | youngAbortEarly _ _ =>
    refine ⟨hInt, hUaz, hMiss, hCorpse, hValidLive, ?_, hWaitValid, ?_⟩
    · intro h; cases h
    · intro h; cases h
  | youngAbortAfterStep1 _ _ _ =>
    refine ⟨hInt, hUaz, hMiss, fun _ => rfl, hValidLive, ?_, hWaitValid, ?_⟩
    · intro h; cases h
    · intro h; cases h
  | oldInvalidateWhileYoungActive _ _ _ =>
    refine ⟨hInt, hUaz, hMiss, hCorpse, ?_, ?_, fun _ => rfl, hStep2Corpse⟩
    · intro h; cases h
    · intro hSnap
      have hS := hSnapLive hSnap
      exact ⟨hS.1, hS.2.1, Or.inr rfl⟩
  | oldInvalidateAndZeroIdle hNotWait hNoConflict =>
    refine ⟨hInt, hUaz, hMiss, hCorpse, ?_, ?_, ?_, hStep2Corpse⟩
    · intro h; cases h
    · intro hSnap
      have hS := hSnapLive hSnap
      have hVal : s.oldLiveBitmapValid = true := by
        rcases hS.2.2 with hV | hW
        · exact hV
        · rw [hNotWait] at hW; cases hW
      rcases hNoConflict with hIdle | hInv
      · rw [hIdle] at hS; cases hS.1
      · rw [hInv] at hVal; cases hVal
    · intro h; cases h
  | youngStep1Scan _ _ _ =>
    have hBad : ((!s.youngOldLiveSnap && s.deadCorpseHasStale) &&
                 vcsCardVerified s.oldReclaimedEver s.youngOldLiveSnap) = false := by
      cases hSnap : s.youngOldLiveSnap with
      | true => rfl
      | false =>
        cases hStale : s.deadCorpseHasStale with
        | false => rfl
        | true =>
          have hOld := hCorpse hStale
          simp [vcsCardVerified, hOld]
    have hRead0 : (s.youngOldLiveSnap && s.liveBitmapZeroed) = false := by
      cases hSnap : s.youngOldLiveSnap with
      | false => rfl
      | true =>
        have hNz := (hSnapLive hSnap).2.1
        simp [hNz]
    refine ⟨?_, ?_, ?_, hCorpse, hValidLive, hSnapLive, hWaitValid, ?_⟩
    · simp only [vcsStep1Next, hInt, hBad]; rfl
    · simp only [vcsStep1Next, hUaz, hRead0]; rfl
    · simp only [vcsStep1Next, hMiss, hRead0]; rfl
    · intro hCv
      simp only [vcsStep1Next] at hCv ⊢
      cases hSnap : s.youngOldLiveSnap with
      | true => simp [hSnap] at hCv
      | false =>
        cases hStale : s.deadCorpseHasStale with
        | false => simp [hSnap, hStale] at hCv
        | true =>
          have hOld := hCorpse hStale
          exact ⟨hOld, by simp [vcsCardVerified, hOld, hSnap]⟩
  | youngStep2Drain _ _ _ =>
    have hBad2 : (s.step1VisitedCorpse &&
                  vcsStep2Verified s.oldReclaimedEver s.step2VerifiedTag) = false := by
      cases hC : s.step1VisitedCorpse with
      | false => rfl
      | true =>
        have ⟨hOld, hTag⟩ := hStep2Corpse hC
        simp [vcsStep2Verified, hOld, hTag]
    refine ⟨?_, hUaz, hMiss, hCorpse, hValidLive, hSnapLive, hWaitValid, hStep2Corpse⟩
    simp only [vcsStep2Next, hInt, hBad2]; rfl
  | youngFinish _ _ =>
    refine ⟨hInt, hUaz, hMiss, hCorpse, hValidLive, ?_, hWaitValid, ?_⟩
    · intro h; cases h
    · intro h; cases h
  | youngFinishEmergencyPin _ _ =>
    refine ⟨hInt, hUaz, hMiss, fun _ => rfl, hValidLive, ?_, hWaitValid, ?_⟩
    · intro h; cases h
    · intro h; cases h
  | oldDrainCompleteAndZero hWait hIdle =>
    refine ⟨hInt, hUaz, hMiss, hCorpse, ?_, ?_, ?_, hStep2Corpse⟩
    · intro hV
      exact absurd hV (by rw [hWaitValid hWait]; decide)
    · intro hSnap
      have hY := (hSnapLive hSnap).1
      rw [hIdle] at hY
      cases hY
    · intro h; cases h
  | forkRecoverChild =>
    refine ⟨hInt, hUaz, hMiss, hCorpse, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- Theorem 1 (Unbounded Safety): Across ALL reachable interleavings of Old GC Final-Mark,
    concurrent Old GC preclear invalidation, split `youngClaimActive` / `youngInitStwSnapshot`,
    `youngAbortEarly`, `youngAbortAfterStep1`, `youngFinishEmergencyPin`, steady-state &
    co-running Young GCs, and `fork()` child recovery:
    1. `evacuateObjectCore` NEVER skips object-start verification on a stale interior
       pointer in either Step 1 or Step 2 (`interiorCorrupted = false`);
    2. Young card scanning NEVER reads a zeroed `liveBitmap` (`liveBitmapUseAfter0 = false`);
    3. Live pre-TAMS Old->Young edges are NEVER dropped (`liveEdgeMissed = false`);
    4. Whenever `youngOldLiveSnap = true`, `liveBitmapZeroed = false`. -/
theorem verified_card_scan_reachable_safe {s : VcsState} (hr : VcsReachable s) :
    s.interiorCorrupted = false ∧
    s.liveBitmapUseAfter0 = false ∧
    s.liveEdgeMissed = false ∧
    (s.youngOldLiveSnap = true → s.liveBitmapZeroed = false) := by
  have hi : VcsInv s := by
    induction hr with
    | init => exact vcsInv_init
    | step _ hs ih => exact vcsInv_step ih hs
  exact ⟨hi.1, hi.2.1, hi.2.2.1, fun h => (hi.2.2.2.2.2.1 h).2.1⟩

/-- Theorem 2 (Zero Steady-State Slice Walks + Mid-Flight Dekker Drain Witness):
    Witnesses a reachable steady-state execution after Old GC #1 publishes
    `oldLiveBitmapValid = true` (`oldReclaimedEver = true`, `deadCorpseHasStale = true`),
    where a Young GC racing concurrent Old GC #2 `oldInvalidateWhileYoungActive`
    completes BOTH Step 1 and Step 2 with **0** `VerifyAndMaterializeObjectStartInSlice`
    calls (`sliceWalkCalls = 0`), propagates `HELIX_YOUNG_ITEM_VERIFIED_TAG`
    (`step2VerifiedTag = true`), keeps `interiorCorrupted = false`,
    `liveBitmapUseAfter0 = false`, and `liveEdgeMissed = false`, and where Old GC #2
    zeros `liveBitmap` after `youngFinish` (universal exclusion is proved in Theorem 1). -/
theorem verified_card_scan_steady_state_zero_walks :
    ∃ sMid sFinal : VcsState,
      VcsReachable sMid ∧
      VcsReachable sFinal ∧
      sMid.oldReclaimedEver = true ∧
      sMid.deadCorpseHasStale = true ∧
      sMid.youngOldLiveSnap = true ∧
      sMid.oldLiveBitmapValid = false ∧
      sMid.oldWaitingYoung = true ∧
      sMid.liveBitmapZeroed = false ∧
      sMid.step2Drained = true ∧
      sMid.step2VerifiedTag = true ∧
      sMid.sliceWalkCalls = 0 ∧
      sMid.interiorCorrupted = false ∧
      sMid.liveBitmapUseAfter0 = false ∧
      sMid.liveEdgeMissed = false ∧
      sFinal.youngGcActive = false ∧
      sFinal.liveBitmapZeroed = true ∧
      sFinal.oldWaitingYoung = false := by
  have r0 : VcsReachable vcsInit := .init
  have r1 := VcsReachable.step r0 (VcsStep.finalMarkPublish _ rfl rfl)
  have r2 := VcsReachable.step r1 (VcsStep.youngClaimActive _ rfl)
  have r3 := VcsReachable.step r2 (VcsStep.youngInitStwSnapshot _ rfl rfl)
  have r4 := VcsReachable.step r3 (VcsStep.oldInvalidateWhileYoungActive _ rfl rfl rfl)
  have r5 := VcsReachable.step r4 (VcsStep.youngStep1Scan _ rfl rfl rfl)
  have r6 := VcsReachable.step r5 (VcsStep.youngStep2Drain _ rfl rfl rfl)
  have r7 := VcsReachable.step r6 (VcsStep.youngFinish _ rfl rfl)
  have r8 := VcsReachable.step r7 (VcsStep.oldDrainCompleteAndZero _ rfl rfl)
  exact ⟨_, _, r6, r8, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 3 (Co-Running Old Phase 1 Quarantine Witness):
    Once Old GC #2 has invalidated `oldLiveBitmapValid = false` and zeroed `liveBitmap`,
    a co-running Young GC observes `youngOldLiveSnap = false`, keeps `cardVerified = false`
    and `step2VerifiedTag = false`, safely rejects stale interior pointers from dead
    pre-TAMS corpses in both Step 1 and Step 2 (`interiorCorrupted = false`), and never
    reads the zeroed `liveBitmap` (`liveBitmapUseAfter0 = false`, `liveEdgeMissed = false`). -/
theorem verified_card_scan_corunning_quarantine_witness :
    ∃ s : VcsState,
      VcsReachable s ∧
      s.oldReclaimedEver = true ∧
      s.oldLiveBitmapValid = false ∧
      s.liveBitmapZeroed = true ∧
      s.youngOldLiveSnap = false ∧
      s.step1VisitedCorpse = true ∧
      s.step2Drained = true ∧
      s.step2VerifiedTag = false ∧
      s.sliceWalkCalls = 2 ∧
      s.interiorCorrupted = false ∧
      s.liveBitmapUseAfter0 = false ∧
      s.liveEdgeMissed = false := by
  have r0 : VcsReachable vcsInit := .init
  have r1 := VcsReachable.step r0 (VcsStep.finalMarkPublish _ rfl rfl)
  have r2 := VcsReachable.step r1 (VcsStep.oldInvalidateAndZeroIdle _ rfl (Or.inl rfl))
  have r3 := VcsReachable.step r2 (VcsStep.youngClaimActive _ rfl)
  have r4 := VcsReachable.step r3 (VcsStep.youngInitStwSnapshot _ rfl rfl)
  have r5 := VcsReachable.step r4 (VcsStep.youngStep1Scan _ rfl rfl rfl)
  have r6 := VcsReachable.step r5 (VcsStep.youngStep2Drain _ rfl rfl rfl)
  exact ⟨_, r6, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 4 (Constructive Negative Counterexample #1 — TOCTOU Split from Reachable Pre-State):
    From a provably reachable state `sMid` where an in-flight Young GC snapshotted
    `youngOldLiveSnap = true` and concurrent Old GC #2 flipped `oldLiveBitmapValid = false`,
    if `cardVerified` uses `youngOldLiveSnap = true` while `scanCardPreciseSlots` re-reads
    `oldLiveBitmapValid = false` (`brokenFilter = false`), a dead pre-TAMS corpse holding
    a stale interior pointer is visited with `cardVerified = true`, immediately triggering
    `interiorCorrupted = true`! -/
theorem broken_toctou_mismatch_corrupts_interior :
    ∃ sMid : VcsState,
      VcsReachable sMid ∧
      let brokenFilter := sMid.oldLiveBitmapValid
      let brokenCv := vcsCardVerified sMid.oldReclaimedEver sMid.youngOldLiveSnap
      let corpseVisited := (!brokenFilter) && sMid.deadCorpseHasStale
      let interiorCorrupted := corpseVisited && brokenCv
      interiorCorrupted = true := by
  have r0 : VcsReachable vcsInit := .init
  have r1 := VcsReachable.step r0 (VcsStep.finalMarkPublish _ rfl rfl)
  have r2 := VcsReachable.step r1 (VcsStep.youngClaimActive _ rfl)
  have r3 := VcsReachable.step r2 (VcsStep.youngInitStwSnapshot _ rfl rfl)
  have r4 := VcsReachable.step r3 (VcsStep.oldInvalidateWhileYoungActive _ rfl rfl rfl)
  exact ⟨_, r4, rfl⟩

/-- Theorem 5 (Constructive Negative Counterexample #2 — Missing Dekker Drain from Reachable Pre-State):
    From a provably reachable state `sPre` where an in-flight Young GC snapshotted
    `youngOldLiveSnap = true`, if Old GC #2 violates Dekker drain and clears `liveBitmap`
    immediately without waiting for `youngGcActive = false`, then `vcsStep1Next` immediately
    triggers BOTH `liveBitmapUseAfter0 = true` AND `liveEdgeMissed = true`! -/
theorem broken_unpaired_zero_without_wait_reads_zeroed_bitmap :
    ∃ sPre : VcsState,
      VcsReachable sPre ∧
      let sBroken : VcsState :=
        { sPre with oldLiveBitmapValid := false, liveBitmapZeroed := true }
      let sAfter := vcsStep1Next sBroken
      sAfter.liveBitmapUseAfter0 = true ∧ sAfter.liveEdgeMissed = true := by
  have r0 : VcsReachable vcsInit := .init
  have r1 := VcsReachable.step r0 (VcsStep.finalMarkPublish _ rfl rfl)
  have r2 := VcsReachable.step r1 (VcsStep.youngClaimActive _ rfl)
  have r3 := VcsReachable.step r2 (VcsStep.youngInitStwSnapshot _ rfl rfl)
  exact ⟨_, r3, rfl, rfl⟩

/-! ## 6. Young-Source CRDT Skip Soundness & Exact Phase-3 CRDT Card Partition

    Models two production invariants introduced alongside opt-in CRDT telemetry:
    1. In `HelixOldMark.c:helix_workerOldMark` and `HelixOldEvac.c` WeakRef
       recording, skipping `HelixCRDT_Record` when the source object resides in
       `youngRegionBitmap` (`YOUNG` / `YOUNG_SURVIVOR`) preserves 100% Phase-4.3
       reference-update completeness because:
       - While `oldGcActive == true`, in-place `YOUNG -> OLD` tenuring is
         strictly forbidden (`HelixYoungGC.c:4043 assert(!oldActive)`).
       - Surviving `YOUNG` / `YOUNG_SURVIVOR` objects are scanned directly by
         Phase 4.3 `helix_workerOldUpdateRefs` regardless of `groupRSets[g]`.
       - Any Young object copied into `OLD` by a co-running Young GC lands
         post-TAMS and dirties `oldDeltaCards`, covered by Phase 4.3 delta scan.
       - Skipping Young-source CRDT recording guarantees zero spurious Young
         `crdtOverflowCards` inflation.
    2. In `HelixOldMark.c:helix_workerOldBuildRSet`, every active scanned card
       falls into exactly one disjoint CRDT bucket (`empty`, `oneOrTwo`, or
       `overflow`), so `active = zero + c12 + ovf` and `c12 + ovf <= active`
       (no subtraction underflow in `zero = active - c12 - ovf`). -/

inductive CrdtSrcOrigin where
  | oldPreTams
  | humongousPreTams
  | youngSurviving
  | youngPromotedCopy
  | youngDead
  deriving DecidableEq, Repr

/-- Whether `helix_workerOldMark` records CRDT for a live outgoing edge from `src`
    into a selected `OLD` group region (`youngRegionBitmap` skip enabled). -/
def recordsCrdtWithYoungSkip (src : CrdtSrcOrigin) : Bool :=
  match src with
  | .oldPreTams | .humongousPreTams => true
  | .youngSurviving | .youngPromotedCopy | .youngDead => false

/-- Whether Phase 4.3 `helix_workerOldUpdateRefs` covers a live outgoing edge
    from `src` into an evacuated Group `g` region, either via `groupRSets[g]`
    (populated from CRDT), direct surviving-Young scan, or `oldDeltaCards`
    (populated by co-running Young->Old promotion copies). -/
def coveredInPhase43 (src : CrdtSrcOrigin) (crdtRecorded : Bool) : Bool :=
  match src with
  | .oldPreTams | .humongousPreTams => crdtRecorded
  | .youngSurviving => true
  | .youngPromotedCopy => true
  | .youngDead => true

theorem young_source_crdt_skip_preserves_phase4_completeness :
    ∀ src : CrdtSrcOrigin,
      coveredInPhase43 src (recordsCrdtWithYoungSkip src) = true ∧
      ((src = .youngSurviving ∨ src = .youngPromotedCopy ∨ src = .youngDead) →
        recordsCrdtWithYoungSkip src = false) := by
  intro src
  cases src <;> simp [coveredInPhase43, recordsCrdtWithYoungSkip]

/-- Constructive negative counterexample: if in-place `YOUNG -> OLD` tenuring
    were erroneously allowed while `oldGcActive = true`, a Young source skipped
    during Phase 1 CRDT recording (`crdtRecorded = false`) would become an `OLD`
    region with `oldDeltaCards = false`, losing its Group-`g` update edge! -/
theorem broken_inplace_tenure_during_old_gc_misses_crdt_counterexample :
    let crdtRecorded := recordsCrdtWithYoungSkip .youngSurviving
    let becomesOldPreTamsAfterBrokenInPlaceTenure := CrdtSrcOrigin.oldPreTams
    coveredInPhase43 becomesOldPreTamsAfterBrokenInPlaceTenure crdtRecorded = false := by
  decide

inductive CrdtCardBucket where
  | zero
  | oneOrTwo
  | overflow
  deriving DecidableEq, Repr

def countCrdtBucket (b : CrdtCardBucket) : List CrdtCardBucket → Nat
  | [] => 0
  | x :: xs =>
      (match b, x with
       | .zero, .zero => 1
       | .oneOrTwo, .oneOrTwo => 1
       | .overflow, .overflow => 1
       | _, _ => 0) + countCrdtBucket b xs

theorem crdt_bucket_sum_eq_length (cards : List CrdtCardBucket) :
    countCrdtBucket .zero cards + countCrdtBucket .oneOrTwo cards +
      countCrdtBucket .overflow cards = cards.length := by
  induction cards with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [countCrdtBucket, List.length, Nat.zero_add]
    · rw [Nat.add_comm 1, Nat.add_right_comm _ 1, Nat.add_right_comm _ 1, ih]
    · rw [Nat.add_comm 1, ← Nat.add_assoc, Nat.add_right_comm _ 1, ih]
    · rw [Nat.add_comm 1, ← Nat.add_assoc, ih]

theorem crdt_bucket_partition_exact (cards : List CrdtCardBucket) :
    let active := cards.length
    let zeroCards := countCrdtBucket .zero cards
    let c12 := countCrdtBucket .oneOrTwo cards
    let ovf := countCrdtBucket .overflow cards
    zeroCards + c12 + ovf = active ∧
    c12 + ovf ≤ active ∧
    active - c12 - ovf = zeroCards ∧
    ovf ≤ c12 + ovf := by
  intro active zeroCards c12 ovf
  have hSum : zeroCards + c12 + ovf = active := crdt_bucket_sum_eq_length cards
  have hSumAssoc : zeroCards + (c12 + ovf) = active := by
    rw [← Nat.add_assoc]; exact hSum
  refine ⟨hSum, ?_, ?_, Nat.le_add_left ovf c12⟩
  · rw [← hSumAssoc]; exact Nat.le_add_left (c12 + ovf) zeroCards
  · rw [← hSumAssoc, Nat.sub_sub, Nat.add_sub_cancel]

end HelixDeltaDemotion
