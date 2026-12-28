/-!
# Helix GC Formal Proof: 4x Medium Super-Region Quad Preservation, Generational
# Segregation, Tail-Shrink Invariance & Zero-Active-Mutator Trap Elision
(Lean 4.19.0 — Core/Std Only, Zero `sorry`, Zero `Classical.choice`)

Machine-checked **unbounded** constructive proofs + bit-precise 64-bit SWAR
algebra verification for Helix GC's tight-heap 4x Medium Super-Region (`span = 4`)
anti-fragmentation, zero-livelock liveness, `TryShrinkTail` LAFF preservation,
atomic 4-quad deferred reclamation, and STW safepoint trap-arm elision:

## Correspondence to C Implementation (`nativelib/.../gc/helix/`)
- `swarFullQuadsMask64` / `swarOldTaintedMask64`
    ↔ O(1) 64-bit SWAR nibble classifiers in `HelixHeap.c`
      (`combPadded & (combPadded >> 1) & (combPadded >> 2) & (combPadded >> 3)
        & 0x1111111111111111ULL`, multiplied by `0xFULL` with zero cross-nibble
        carry; `combPadded = freeComb | ~validMask` pads uncommitted tail bits
        `>= committed` with `1`s)
- `AllocKind.ephemeral` (`youngPartial -> oldPartial -> fullQuads`)
    ↔ `HELIX_REGION_YOUNG` / `HELIX_REGION_YOUNG_SURVIVOR` & `hotFreeMag` refill
- `AllocKind.longLived` (`oldPartial -> youngPartial -> fullQuads`)
    ↔ `HELIX_REGION_OLD` (1-region copy) & `HELIX_REGION_RESERVED`
- `alignReclaimPrefixToQuad`
    ↔ 4-aligned quad atomic boundary in `HelixOldEvac.c` (`earlyGroupReclaim`),
      `helixReclaimQueuePopBatchLocked`, and `helixReclaimQueuePopAnyOneLocked`
- `dekker_skip_trap_arm_preserves_stw_exclusion`
    ↔ `HelixSynchronizer.c` skipping `YieldPointTrap_arm` / `disarm` (`mprotect`)
      when every registered mutator is verified `IsAtSafepoint` after
      `stopThreads = true` + `AsymmetricHeavyBarrier()`
-/

namespace HelixSuperRegionQuads

/-! ## 1. Bit-Precise 64-Bit SWAR Nibble Classification Algebra -/

def kNibbleAnchors64 : UInt64 := 0x1111111111111111
def kNibbleSpreadFactor64 : UInt64 := 0xF

/-- Exact production O(1) SWAR full-quad mask over 16 x 4-bit nibbles. -/
def swarFullQuadsMask64 (combPadded : UInt64) : UInt64 :=
  let anchors :=
    combPadded &&& (combPadded >>> 1) &&& (combPadded >>> 2) &&&
      (combPadded >>> 3) &&& kNibbleAnchors64
  anchors * kNibbleSpreadFactor64

/-- Exact production O(1) SWAR old-tainted quad mask over 16 x 4-bit nibbles. -/
def swarOldTaintedMask64 (nonYoungOcc : UInt64) : UInt64 :=
  let anchors :=
    (nonYoungOcc ||| (nonYoungOcc >>> 1) ||| (nonYoungOcc >>> 2) |||
      (nonYoungOcc >>> 3)) &&& kNibbleAnchors64
  anchors * kNibbleSpreadFactor64

/-- Single 4-bit nibble (`0..15`) specification of the 3-way SWAR partition. -/
def checkSingleNibbleSpec (tierNib freeNib youngNib validNib : Nat) : Bool :=
  let t := tierNib % 16
  let f := freeNib % 16
  let y := youngNib % 16
  let v := validNib % 16
  if (t &&& v) != t || (f &&& v) != f || (t &&& f) != t || (y &&& v) != y ||
     (f &&& y) != 0 then
    true
  else
    let combPadded := f ||| (15 - v)
    let fullAnchor :=
      combPadded &&& (combPadded >>> 1) &&& (combPadded >>> 2) &&&
        (combPadded >>> 3) &&& 1
    let fullMask := fullAnchor * 15
    let nonYoungOcc := (15 - f) &&& (15 - y) &&& v
    let oldAnchor :=
      (nonYoungOcc ||| (nonYoungOcc >>> 1) ||| (nonYoungOcc >>> 2) |||
        (nonYoungOcc >>> 3)) &&& 1
    let oldMask := oldAnchor * 15
    let partialBits := t &&& (15 - fullMask)
    let youngPartial := partialBits &&& (15 - oldMask)
    let oldPartial := partialBits &&& oldMask
    let fullBits := t &&& fullMask
    let partitionOk :=
      ((youngPartial &&& oldPartial) == 0) &&
      ((youngPartial &&& fullBits) == 0) &&
      ((oldPartial &&& fullBits) == 0) &&
      ((youngPartial ||| oldPartial ||| fullBits) == t)
    let fullIff := (fullMask == 15) == (combPadded == 15)
    let fullDichotomy := (fullMask == 0) || (fullMask == 15)
    let oldIff := (oldMask == 15) == (nonYoungOcc != 0)
    let oldDichotomy := (oldMask == 0) || (oldMask == 15)
    partitionOk && fullIff && fullDichotomy && oldIff && oldDichotomy

def checkAllNibblesExhaustive : Bool :=
  (List.range 16).all fun t =>
    (List.range 16).all fun f =>
      (List.range 16).all fun y =>
        (List.range 16).all fun v =>
          checkSingleNibbleSpec t f y v

/-- Exhaustive verification over all `16^4 = 65,536` 4-bit nibble combinations. -/
theorem swar_nibble_partition_exhaustive :
    checkAllNibblesExhaustive = true := by
  decide

/-- Any anchor word masked by `0x1111111111111111` has zero cross-nibble carry
    when multiplied by `0xF`: `0x1111111111111111 * 0xF = 0xFFFFFFFFFFFFFFFF`. -/
theorem swar_u64_max_anchors_no_overflow :
    kNibbleAnchors64 * kNibbleSpreadFactor64 = 0xFFFFFFFFFFFFFFFF := by
  decide

private theorem bool_three_way_partition (a b c : Bool) :
    (((a && !b) && !c) && ((a && !b) && c)) = false ∧
    (((a && !b) && !c) && (a && b)) = false ∧
    (((a && !b) && c) && (a && b)) = false ∧
    ((((a && !b) && !c) || ((a && !b) && c) || (a && b)) = a) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem uint64_not_getLsbD (x : UInt64) (i : Nat) (hi : i < 64) :
    (~~~x).toBitVec.getLsbD i = !(x.toBitVec.getLsbD i) := by
  have hXor : (~~~x).toBitVec = (0xFFFFFFFFFFFFFFFF#64) ^^^ x.toBitVec := rfl
  rw [hXor, BitVec.getLsbD_xor]
  have hOne : (0xFFFFFFFFFFFFFFFF#64).getLsbD i = true := by
    have hc :
        i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
        i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨
        i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨
        i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨
        i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨
        i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨
        i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
    rcases hc with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hOne]
  cases x.toBitVec.getLsbD i <;> rfl

/-- Constructive 64-bit partition identity (`zero Classical.choice`):
    `youngPartial`, `oldPartial`, and `fullQuads` are pairwise disjoint and
    their bitwise OR reconstructs `tierBits` identically across all 64 bits. -/
theorem swar_u64_three_way_partition (tierBits combPadded nonYoungOcc : UInt64) :
    let fullMask := swarFullQuadsMask64 combPadded
    let oldMask := swarOldTaintedMask64 nonYoungOcc
    let partialBits := tierBits &&& (~~~fullMask)
    let youngPartial := partialBits &&& (~~~oldMask)
    let oldPartial := partialBits &&& oldMask
    let fullQuads := tierBits &&& fullMask
    (youngPartial &&& oldPartial = 0) ∧
    (youngPartial &&& fullQuads = 0) ∧
    (oldPartial &&& fullQuads = 0) ∧
    (youngPartial ||| oldPartial ||| fullQuads = tierBits) := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (((tierBits &&& ~~~swarFullQuadsMask64 combPadded &&&
        ~~~swarOldTaintedMask64 nonYoungOcc) &&&
      (tierBits &&& ~~~swarFullQuadsMask64 combPadded &&&
        swarOldTaintedMask64 nonYoungOcc)).toBitVec).getLsbD i = (0#64).getLsbD i
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and,
      uint64_not_getLsbD _ i hi, BitVec.getLsbD_zero]
    exact (bool_three_way_partition _ _ _).1
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (((tierBits &&& ~~~swarFullQuadsMask64 combPadded &&&
        ~~~swarOldTaintedMask64 nonYoungOcc) &&&
      (tierBits &&& swarFullQuadsMask64 combPadded)).toBitVec).getLsbD i = (0#64).getLsbD i
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and,
      uint64_not_getLsbD _ i hi, BitVec.getLsbD_zero]
    exact (bool_three_way_partition _ _ _).2.1
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change (((tierBits &&& ~~~swarFullQuadsMask64 combPadded &&&
        swarOldTaintedMask64 nonYoungOcc) &&&
      (tierBits &&& swarFullQuadsMask64 combPadded)).toBitVec).getLsbD i = (0#64).getLsbD i
    simp only [UInt64.toBitVec_and, BitVec.getLsbD_and,
      uint64_not_getLsbD _ i hi, BitVec.getLsbD_zero]
    exact (bool_three_way_partition _ _ _).2.2.1
  · apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt64.toBitVec_or, UInt64.toBitVec_and,
      BitVec.getLsbD_or, BitVec.getLsbD_and, uint64_not_getLsbD _ i hi]
    exact (bool_three_way_partition _ _ _).2.2.2

/-! ## 2. Unbounded Heap Region & 4-Aligned Quad Model -/

inductive RegState where
  | free
  | young
  | oldSingle
  | super4
  deriving DecidableEq, Repr

inductive AllocKind where
  | ephemeral
  | longLived
  deriving DecidableEq, Repr

abbrev Heap := List RegState

def RegState.isFree : RegState → Bool
  | .free => true
  | _     => false

def RegState.isNonYoungOcc : RegState → Bool
  | .oldSingle | .super4 => true
  | .free | .young       => false

def getReg? (h : Heap) (i : Nat) : Option RegState :=
  h[i]?

def isFreeAt (h : Heap) (i : Nat) : Bool :=
  match getReg? h i with
  | some .free => true
  | _          => false

def isOccAt (h : Heap) (i : Nat) : Bool :=
  match getReg? h i with
  | some .free => false
  | some _     => true
  | none       => false

def isNonYoungOccAt (h : Heap) (i : Nat) : Bool :=
  match getReg? h i with
  | some st => st.isNonYoungOcc
  | none    => false

def isFreeOrUncommittedAt (h : Heap) (i : Nat) : Bool :=
  match getReg? h i with
  | some .free => true
  | some _     => false
  | none       => true

def isQuadPaddedFull (h : Heap) (q : Nat) : Bool :=
  isFreeOrUncommittedAt h (4 * q) &&
  isFreeOrUncommittedAt h (4 * q + 1) &&
  isFreeOrUncommittedAt h (4 * q + 2) &&
  isFreeOrUncommittedAt h (4 * q + 3)

def isCompleteAlignedFreeQuad (h : Heap) (q : Nat) : Bool :=
  isFreeAt h (4 * q) &&
  isFreeAt h (4 * q + 1) &&
  isFreeAt h (4 * q + 2) &&
  isFreeAt h (4 * q + 3)

def isQuadOldTainted (h : Heap) (q : Nat) : Bool :=
  isNonYoungOccAt h (4 * q) ||
  isNonYoungOccAt h (4 * q + 1) ||
  isNonYoungOccAt h (4 * q + 2) ||
  isNonYoungOccAt h (4 * q + 3)

def fullQuadCount (h : Heap) : Nat :=
  (List.range (h.length / 4)).countP (isCompleteAlignedFreeQuad h)

def untaintedQuadCount (h : Heap) : Nat :=
  (List.range (h.length / 4)).countP (fun q => !isQuadOldTainted h q)

def totalFreeRegions (h : Heap) : Nat :=
  (List.range h.length).countP (isFreeAt h)

def isYoungPartialFreeAt (h : Heap) (i : Nat) : Bool :=
  isFreeAt h i && !isQuadPaddedFull h (i / 4) && !isQuadOldTainted h (i / 4)

def isOldPartialFreeAt (h : Heap) (i : Nat) : Bool :=
  isFreeAt h i && !isQuadPaddedFull h (i / 4) && isQuadOldTainted h (i / 4)

def isAnyPartialFreeAt (h : Heap) (i : Nat) : Bool :=
  isFreeAt h i && !isQuadPaddedFull h (i / 4)

def isPaddedFullFreeAt (h : Heap) (i : Nat) : Bool :=
  isFreeAt h i && isQuadPaddedFull h (i / 4)

def findLowest (n : Nat) (pred : Nat → Bool) : Option Nat :=
  (List.range n).find? pred

def selectSingleRegion (h : Heap) (kind : AllocKind) : Option Nat :=
  match kind with
  | .ephemeral =>
      match findLowest h.length (isYoungPartialFreeAt h) with
      | some i => some i
      | none =>
          match findLowest h.length (isOldPartialFreeAt h) with
          | some i => some i
          | none   => findLowest h.length (isPaddedFullFreeAt h)
  | .longLived =>
      match findLowest h.length (isOldPartialFreeAt h) with
      | some i => some i
      | none =>
          match findLowest h.length (isYoungPartialFreeAt h) with
          | some i => some i
          | none   => findLowest h.length (isPaddedFullFreeAt h)

def selectSingleRegionNaiveLaff (h : Heap) : Option Nat :=
  findLowest h.length (isFreeAt h)

def selectSingleRegionUnsegregated (h : Heap) : Option Nat :=
  match findLowest h.length (isAnyPartialFreeAt h) with
  | some i => some i
  | none   => findLowest h.length (isPaddedFullFreeAt h)

def allocAt (h : Heap) (idx : Nat) (newSt : RegState) : Heap :=
  h.set idx newSt

def newStateForKind : AllocKind → RegState
  | .ephemeral => .young
  | .longLived => .oldSingle

def stepSingleAlloc (h : Heap) (kind : AllocKind) : Option (Nat × Heap) :=
  match selectSingleRegion h kind with
  | some idx => some (idx, allocAt h idx (newStateForKind kind))
  | none     => none

/-! ## 3. Core Helper Lemmas on `findLowest` and List Set Updates -/

theorem findLowest_some_spec (n : Nat) (pred : Nat → Bool) (i : Nat)
    (hFind : findLowest n pred = some i) :
    i < n ∧ pred i = true := by
  unfold findLowest at hFind
  have hMem := List.mem_of_find?_eq_some hFind
  have hPred := List.find?_some hFind
  rw [List.mem_range] at hMem
  exact ⟨hMem, hPred⟩

theorem findLowest_eq_none_iff (n : Nat) (pred : Nat → Bool) :
    findLowest n pred = none ↔ ∀ i, i < n → pred i = false := by
  unfold findLowest
  rw [List.find?_eq_none]
  constructor
  · intro h i hi
    have hNot : ¬ (pred i = true) := h i (List.mem_range.mpr hi)
    cases hVal : pred i
    · rfl
    · exact False.elim (hNot hVal)
  · intro h i hi
    rw [List.mem_range] at hi
    rw [h i hi]
    decide

theorem findLowest_is_some_of_exists (n : Nat) (pred : Nat → Bool)
    (i : Nat) (hi : i < n) (hp : pred i = true) :
    ∃ j, findLowest n pred = some j := by
  cases hF : findLowest n pred with
  | some j => exact ⟨j, rfl⟩
  | none =>
      have hAll := (findLowest_eq_none_iff n pred).mp hF
      have hFalse := hAll i hi
      rw [hp] at hFalse
      contradiction

theorem getReg_allocAt_ne (h : Heap) (idx k : Nat) (st : RegState)
    (hNe : k ≠ idx) :
    getReg? (allocAt h idx st) k = getReg? h k := by
  unfold getReg? allocAt
  rw [List.getElem?_set_ne hNe.symm]

theorem isFreeAt_allocAt_ne (h : Heap) (idx k : Nat) (st : RegState)
    (hNe : k ≠ idx) :
    isFreeAt (allocAt h idx st) k = isFreeAt h k := by
  unfold isFreeAt
  rw [getReg_allocAt_ne h idx k st hNe]

theorem isNonYoungOccAt_allocAt_ne (h : Heap) (idx k : Nat) (st : RegState)
    (hNe : k ≠ idx) :
    isNonYoungOccAt (allocAt h idx st) k = isNonYoungOccAt h k := by
  unfold isNonYoungOccAt
  rw [getReg_allocAt_ne h idx k st hNe]

theorem isCompleteAlignedFreeQuad_allocAt_other_quad
    (h : Heap) (idx q : Nat) (st : RegState) (hQ : q ≠ idx / 4) :
    isCompleteAlignedFreeQuad (allocAt h idx st) q =
      isCompleteAlignedFreeQuad h q := by
  unfold isCompleteAlignedFreeQuad
  rw [isFreeAt_allocAt_ne h idx (4 * q) st (by omega)]
  rw [isFreeAt_allocAt_ne h idx (4 * q + 1) st (by omega)]
  rw [isFreeAt_allocAt_ne h idx (4 * q + 2) st (by omega)]
  rw [isFreeAt_allocAt_ne h idx (4 * q + 3) st (by omega)]

theorem completeQuad_implies_paddedFull (h : Heap) (q : Nat)
    (hComp : isCompleteAlignedFreeQuad h q = true) :
    isQuadPaddedFull h q = true := by
  unfold isCompleteAlignedFreeQuad at hComp
  unfold isQuadPaddedFull isFreeAt isFreeOrUncommittedAt at *
  revert hComp
  cases getReg? h (4 * q) with
  | none => intro hc; simp at hc
  | some s0 =>
    cases s0 <;> simp
    cases getReg? h (4 * q + 1) with
    | none => simp
    | some s1 =>
      cases s1 <;> simp
      cases getReg? h (4 * q + 2) with
      | none => simp
      | some s2 =>
        cases s2 <;> simp
        cases getReg? h (4 * q + 3) with
        | none => simp
        | some s3 => cases s3 <;> simp

theorem not_completeQuad_of_not_paddedFull (h : Heap) (q : Nat)
    (hNotFull : isQuadPaddedFull h q = false) :
    isCompleteAlignedFreeQuad h q = false := by
  cases hC : isCompleteAlignedFreeQuad h q with
  | false => rfl
  | true =>
      have hP := completeQuad_implies_paddedFull h q hC
      rw [hP] at hNotFull
      contradiction

theorem not_completeQuad_after_alloc_in_same_quad
    (h : Heap) (idx : Nat) (st : RegState) (hLt : idx < h.length)
    (hNotFree : st.isFree = false) :
    isCompleteAlignedFreeQuad (allocAt h idx st) (idx / 4) = false := by
  unfold isCompleteAlignedFreeQuad
  have hMod : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
  have hAtIdx : isFreeAt (allocAt h idx st) idx = false := by
    unfold isFreeAt getReg? allocAt
    rw [List.getElem?_set_self hLt]
    cases st <;> simp [RegState.isFree] at hNotFree ⊢
  rcases hMod with h0 | h1 | h2 | h3
  · have hEq : 4 * (idx / 4) = idx := by omega
    rw [hEq, hAtIdx]; simp
  · have hEq : 4 * (idx / 4) + 1 = idx := by omega
    rw [hEq, hAtIdx]; simp
  · have hEq : 4 * (idx / 4) + 2 = idx := by omega
    rw [hEq, hAtIdx]; simp
  · have hEq : 4 * (idx / 4) + 3 = idx := by omega
    rw [hEq, hAtIdx]; simp

theorem countP_congr_forall {α : Type} (xs : List α) (p1 p2 : α → Bool)
    (hEq : ∀ x ∈ xs, p1 x = p2 x) :
    xs.countP p1 = xs.countP p2 := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
      simp only [List.countP_cons]
      rw [hEq hd (List.mem_cons_self ..)]
      rw [ih (fun x hx => hEq x (List.mem_cons_of_mem hd hx))]

/-! ## 4. Theorem 1: 4-Region Contiguity Preservation & Naive-LAFF Counterexample -/

theorem selectSingleRegion_picks_partial_when_exists
    (h : Heap) (kind : AllocKind) (w : Nat) (hw : w < h.length)
    (hPart : isAnyPartialFreeAt h w = true) :
    ∃ idx, selectSingleRegion h kind = some idx ∧
           idx < h.length ∧
           isFreeAt h idx = true ∧
           isQuadPaddedFull h (idx / 4) = false := by
  unfold isAnyPartialFreeAt at hPart
  cases hTaint : isQuadOldTainted h (w / 4)
  · have hYP : isYoungPartialFreeAt h w = true := by
      unfold isYoungPartialFreeAt
      simp [hPart, hTaint]
    rcases findLowest_is_some_of_exists h.length (isYoungPartialFreeAt h) w hw hYP with ⟨j, hj⟩
    cases kind
    · unfold selectSingleRegion
      rw [hj]
      have ⟨hjLt, hjP⟩ := findLowest_some_spec _ _ _ hj
      unfold isYoungPartialFreeAt at hjP
      refine ⟨j, rfl, hjLt, ?_, ?_⟩
      · revert hjP; cases isFreeAt h j <;> simp
      · revert hjP; cases isFreeAt h j <;> cases isQuadPaddedFull h (j / 4) <;> simp
    · unfold selectSingleRegion
      cases hOP : findLowest h.length (isOldPartialFreeAt h) with
      | some k =>
          have ⟨hkLt, hkP⟩ := findLowest_some_spec _ _ _ hOP
          unfold isOldPartialFreeAt at hkP
          refine ⟨k, rfl, hkLt, ?_, ?_⟩
          · revert hkP; cases isFreeAt h k <;> simp
          · revert hkP; cases isFreeAt h k <;> cases isQuadPaddedFull h (k / 4) <;> simp
      | none =>
          rw [hj]
          have ⟨hjLt, hjP⟩ := findLowest_some_spec _ _ _ hj
          unfold isYoungPartialFreeAt at hjP
          refine ⟨j, rfl, hjLt, ?_, ?_⟩
          · revert hjP; cases isFreeAt h j <;> simp
          · revert hjP; cases isFreeAt h j <;> cases isQuadPaddedFull h (j / 4) <;> simp
  · have hOPw : isOldPartialFreeAt h w = true := by
      unfold isOldPartialFreeAt
      simp [hPart, hTaint]
    rcases findLowest_is_some_of_exists h.length (isOldPartialFreeAt h) w hw hOPw with ⟨j, hj⟩
    cases kind
    · unfold selectSingleRegion
      cases hYP : findLowest h.length (isYoungPartialFreeAt h) with
      | some k =>
          have ⟨hkLt, hkP⟩ := findLowest_some_spec _ _ _ hYP
          unfold isYoungPartialFreeAt at hkP
          refine ⟨k, rfl, hkLt, ?_, ?_⟩
          · revert hkP; cases isFreeAt h k <;> simp
          · revert hkP; cases isFreeAt h k <;> cases isQuadPaddedFull h (k / 4) <;> simp
      | none =>
          rw [hj]
          have ⟨hjLt, hjP⟩ := findLowest_some_spec _ _ _ hj
          unfold isOldPartialFreeAt at hjP
          refine ⟨j, rfl, hjLt, ?_, ?_⟩
          · revert hjP; cases isFreeAt h j <;> simp
          · revert hjP; cases isFreeAt h j <;> cases isQuadPaddedFull h (j / 4) <;> simp
    · unfold selectSingleRegion
      rw [hj]
      have ⟨hjLt, hjP⟩ := findLowest_some_spec _ _ _ hj
      unfold isOldPartialFreeAt at hjP
      refine ⟨j, rfl, hjLt, ?_, ?_⟩
      · revert hjP; cases isFreeAt h j <;> simp
      · revert hjP; cases isFreeAt h j <;> cases isQuadPaddedFull h (j / 4) <;> simp

/-- **THEOREM 1 (4-Region Contiguity Preservation)**:
    For ANY heap `h` of arbitrary size `C` and ANY allocation class `kind`,
    whenever at least one genuinely partial free slot exists (`isAnyPartialFreeAt h w`),
    executing `stepSingleAlloc h kind` succeeds and **strictly preserves**
    `fullQuadCount h' = fullQuadCount h`! -/
theorem single_alloc_preserves_full_quads_when_partial_exists
    (h : Heap) (kind : AllocKind) (w : Nat) (hw : w < h.length)
    (hPart : isAnyPartialFreeAt h w = true) :
    ∃ idx h', stepSingleAlloc h kind = some (idx, h') ∧
              fullQuadCount h' = fullQuadCount h := by
  rcases selectSingleRegion_picks_partial_when_exists h kind w hw hPart with
    ⟨idx, hSel, hIdxLt, _, hNotPadFull⟩
  refine ⟨idx, allocAt h idx (newStateForKind kind), ?_, ?_⟩
  · unfold stepSingleAlloc
    rw [hSel]
  · unfold fullQuadCount
    have hLen : (allocAt h idx (newStateForKind kind)).length = h.length :=
      List.length_set ..
    rw [hLen]
    apply countP_congr_forall
    intro q _
    if hQ : q = idx / 4 then
      subst hQ
      have hBefore := not_completeQuad_of_not_paddedFull h (idx / 4) hNotPadFull
      have hNotFree : (newStateForKind kind).isFree = false := by
        cases kind <;> rfl
      have hAfter := not_completeQuad_after_alloc_in_same_quad
        h idx (newStateForKind kind) hIdxLt hNotFree
      rw [hAfter, hBefore]
    else
      exact isCompleteAlignedFreeQuad_allocAt_other_quad
        h idx q (newStateForKind kind) hQ

def tightHeapWitness : Heap :=
  [.free, .free, .free, .free,
   .oldSingle, .free, .free, .free,
   .oldSingle, .free, .free, .free,
   .oldSingle, .free, .free, .free,
   .oldSingle, .free, .free, .free]

theorem broken_naive_laff_shatters_quad_despite_12_partial_free_counterexample :
    totalFreeRegions tightHeapWitness = 16 ∧
    fullQuadCount tightHeapWitness = 1 ∧
    (match selectSingleRegionNaiveLaff tightHeapWitness with
     | some idx =>
         let h' := allocAt tightHeapWitness idx .young
         idx == 0 && fullQuadCount h' == 0 && totalFreeRegions h' == 15
     | none => false) = true ∧
    (match stepSingleAlloc tightHeapWitness .ephemeral with
     | some (idx, h') => idx == 5 && fullQuadCount h' == 1
     | none => false) = true := by
  decide

/-! ## 5. Theorem 2: Generational Quad Segregation & Anti-Tainting -/

theorem isQuadOldTainted_allocAt_other_quad
    (h : Heap) (idx q : Nat) (st : RegState) (hQ : q ≠ idx / 4) :
    isQuadOldTainted (allocAt h idx st) q = isQuadOldTainted h q := by
  unfold isQuadOldTainted
  rw [isNonYoungOccAt_allocAt_ne h idx (4 * q) st (by omega)]
  rw [isNonYoungOccAt_allocAt_ne h idx (4 * q + 1) st (by omega)]
  rw [isNonYoungOccAt_allocAt_ne h idx (4 * q + 2) st (by omega)]
  rw [isNonYoungOccAt_allocAt_ne h idx (4 * q + 3) st (by omega)]

/-- **THEOREM 2 (Generational Quad Segregation)**:
    Whenever an `oldPartial` free slot exists (`isOldPartialFreeAt h w = true`),
    a `longLived` 1-region allocation (`OLD` / `RESERVED`) co-locates into an
    already old-tainted quad and **strictly preserves `untaintedQuadCount`**! -/
theorem longLived_alloc_preserves_untainted_quads
    (h : Heap) (w : Nat) (hw : w < h.length)
    (hOldPart : isOldPartialFreeAt h w = true) :
    ∃ idx h', stepSingleAlloc h .longLived = some (idx, h') ∧
              untaintedQuadCount h' = untaintedQuadCount h := by
  rcases findLowest_is_some_of_exists h.length (isOldPartialFreeAt h) w hw hOldPart with
    ⟨idx, hFind⟩
  have ⟨hIdxLt, hIdxSpec⟩ := findLowest_some_spec _ _ _ hFind
  have hAlreadyTainted : isQuadOldTainted h (idx / 4) = true := by
    unfold isOldPartialFreeAt at hIdxSpec
    revert hIdxSpec
    cases isFreeAt h idx <;> cases isQuadPaddedFull h (idx / 4) <;>
      cases isQuadOldTainted h (idx / 4) <;> simp
  refine ⟨idx, allocAt h idx .oldSingle, ?_, ?_⟩
  · unfold stepSingleAlloc selectSingleRegion newStateForKind
    rw [hFind]
  · unfold untaintedQuadCount
    have hLen : (allocAt h idx .oldSingle).length = h.length := List.length_set ..
    rw [hLen]
    apply countP_congr_forall
    intro q _
    if hQ : q = idx / 4 then
      subst hQ
      have hStillTainted :
          isQuadOldTainted (allocAt h idx .oldSingle) (idx / 4) = true := by
        unfold isQuadOldTainted
        have hMod : idx % 4 = 0 ∨ idx % 4 = 1 ∨ idx % 4 = 2 ∨ idx % 4 = 3 := by omega
        have hAt : isNonYoungOccAt (allocAt h idx .oldSingle) idx = true := by
          unfold isNonYoungOccAt getReg? allocAt
          rw [List.getElem?_set_self hIdxLt]
          rfl
        rcases hMod with h0 | h1 | h2 | h3
        · have he : 4 * (idx / 4) = idx := by omega
          rw [he, hAt]; simp
        · have he : 4 * (idx / 4) + 1 = idx := by omega
          rw [he, hAt]; simp
        · have he : 4 * (idx / 4) + 2 = idx := by omega
          rw [he, hAt]; simp
        · have he : 4 * (idx / 4) + 3 = idx := by omega
          rw [he, hAt]; simp
      rw [hStillTainted, hAlreadyTainted]
    else
      rw [isQuadOldTainted_allocAt_other_quad h idx q .oldSingle hQ]

def genSegWitness : Heap :=
  [.young, .free, .free, .free,
   .oldSingle, .free, .free, .free]

theorem broken_unsegregated_old_taints_pure_young_quad_counterexample :
    untaintedQuadCount genSegWitness = 1 ∧
    (match selectSingleRegionUnsegregated genSegWitness with
     | some idx =>
         let h' := allocAt genSegWitness idx .oldSingle
         idx == 1 && untaintedQuadCount h' == 0
     | none => false) = true ∧
    (match stepSingleAlloc genSegWitness .longLived with
     | some (idx, h') => idx == 5 && untaintedQuadCount h' == 1
     | none => false) = true := by
  decide

/-! ## 6. Theorem 3: Zero-Livelock / Work-Conserving Liveness -/

theorem free_slot_covered_by_three_classes (h : Heap) (i : Nat)
    (hFree : isFreeAt h i = true) :
    isYoungPartialFreeAt h i = true ∨
    isOldPartialFreeAt h i = true ∨
    isPaddedFullFreeAt h i = true := by
  unfold isYoungPartialFreeAt isOldPartialFreeAt isPaddedFullFreeAt
  cases isQuadPaddedFull h (i / 4) <;> cases isQuadOldTainted h (i / 4) <;>
    simp [hFree]

theorem selectSingleRegion_some_valid (h : Heap) (kind : AllocKind) (idx : Nat)
    (hSel : selectSingleRegion h kind = some idx) :
    idx < h.length ∧ isFreeAt h idx = true := by
  cases kind <;> unfold selectSingleRegion at hSel
  · cases h1 : findLowest h.length (isYoungPartialFreeAt h) with
    | some i =>
        rw [h1] at hSel; injection hSel with hEq; subst hEq
        have ⟨hLt, hP⟩ := findLowest_some_spec _ _ _ h1
        unfold isYoungPartialFreeAt at hP
        exact ⟨hLt, by revert hP; cases isFreeAt h i <;> simp⟩
    | none =>
        rw [h1] at hSel
        cases h2 : findLowest h.length (isOldPartialFreeAt h) with
        | some i =>
            rw [h2] at hSel; injection hSel with hEq; subst hEq
            have ⟨hLt, hP⟩ := findLowest_some_spec _ _ _ h2
            unfold isOldPartialFreeAt at hP
            exact ⟨hLt, by revert hP; cases isFreeAt h i <;> simp⟩
        | none =>
            rw [h2] at hSel
            have ⟨hLt, hP⟩ := findLowest_some_spec _ _ _ hSel
            unfold isPaddedFullFreeAt at hP
            exact ⟨hLt, by revert hP; cases isFreeAt h idx <;> simp⟩
  · cases h1 : findLowest h.length (isOldPartialFreeAt h) with
    | some i =>
        rw [h1] at hSel; injection hSel with hEq; subst hEq
        have ⟨hLt, hP⟩ := findLowest_some_spec _ _ _ h1
        unfold isOldPartialFreeAt at hP
        exact ⟨hLt, by revert hP; cases isFreeAt h i <;> simp⟩
    | none =>
        rw [h1] at hSel
        cases h2 : findLowest h.length (isYoungPartialFreeAt h) with
        | some i =>
            rw [h2] at hSel; injection hSel with hEq; subst hEq
            have ⟨hLt, hP⟩ := findLowest_some_spec _ _ _ h2
            unfold isYoungPartialFreeAt at hP
            exact ⟨hLt, by revert hP; cases isFreeAt h i <;> simp⟩
        | none =>
            rw [h2] at hSel
            have ⟨hLt, hP⟩ := findLowest_some_spec _ _ _ hSel
            unfold isPaddedFullFreeAt at hP
            exact ⟨hLt, by revert hP; cases isFreeAt h idx <;> simp⟩

/-- **THEOREM 3 (Zero-Livelock & Zero-False-OOM Liveness)**:
    For ALL unbounded heap sizes `C` and BOTH allocation classes,
    `selectSingleRegion` returns `none` iff every region in `h` is occupied. -/
theorem single_alloc_complete_no_false_oom (h : Heap) (kind : AllocKind) :
    selectSingleRegion h kind = none ↔
      (∀ i, i < h.length → isFreeAt h i = false) := by
  constructor
  · intro hNone i hi
    cases hF : isFreeAt h i with
    | false => rfl
    | true =>
        rcases free_slot_covered_by_three_classes h i hF with hYP | hOP | hPF
        · rcases findLowest_is_some_of_exists h.length (isYoungPartialFreeAt h) i hi hYP with ⟨j, hj⟩
          cases kind <;> unfold selectSingleRegion at hNone
          · rw [hj] at hNone; contradiction
          · cases hO : findLowest h.length (isOldPartialFreeAt h) with
            | some _ => rw [hO] at hNone; contradiction
            | none => rw [hO, hj] at hNone; contradiction
        · rcases findLowest_is_some_of_exists h.length (isOldPartialFreeAt h) i hi hOP with ⟨j, hj⟩
          cases kind <;> unfold selectSingleRegion at hNone
          · cases hY : findLowest h.length (isYoungPartialFreeAt h) with
            | some _ => rw [hY] at hNone; contradiction
            | none => rw [hY, hj] at hNone; contradiction
          · rw [hj] at hNone; contradiction
        · rcases findLowest_is_some_of_exists h.length (isPaddedFullFreeAt h) i hi hPF with ⟨j, hj⟩
          cases kind <;> unfold selectSingleRegion at hNone
          · cases hY : findLowest h.length (isYoungPartialFreeAt h) with
            | some _ => rw [hY] at hNone; contradiction
            | none =>
                rw [hY] at hNone
                cases hO : findLowest h.length (isOldPartialFreeAt h) with
                | some _ => rw [hO] at hNone; contradiction
                | none => rw [hO, hj] at hNone; contradiction
          · cases hO : findLowest h.length (isOldPartialFreeAt h) with
            | some _ => rw [hO] at hNone; contradiction
            | none =>
                rw [hO] at hNone
                cases hY : findLowest h.length (isYoungPartialFreeAt h) with
                | some _ => rw [hY] at hNone; contradiction
                | none => rw [hY, hj] at hNone; contradiction
  · intro hNoFree
    cases hSel : selectSingleRegion h kind with
    | none => rfl
    | some idx =>
        have ⟨hLt, hFr⟩ := selectSingleRegion_some_valid h kind idx hSel
        rw [hNoFree idx hLt] at hFr
        contradiction

/-! ## 7. Theorem 4: Tail-Shrink (`TryShrinkTail`) Clean-Tail Quad Invariance -/

theorem not_freeOrUncommitted_implies_occ (h : Heap) (k : Nat)
    (hk : isFreeOrUncommittedAt h k = false) :
    k < h.length ∧ isOccAt h k = true := by
  unfold isFreeOrUncommittedAt isOccAt getReg? at *
  rcases Nat.lt_or_ge k h.length with hLt | hGe
  · refine ⟨hLt, ?_⟩
    cases hElem : h[k]? with
    | none =>
        have hSome := List.getElem?_eq_getElem hLt
        rw [hSome] at hElem
        contradiction
    | some st =>
        rw [hElem] at hk
        cases st <;> simp at hk ⊢
  · have hNone : h[k]? = none := List.getElem?_eq_none hGe
    rw [hNone] at hk
    contradiction

theorem not_paddedFull_has_occupied_member (h : Heap) (q : Nat)
    (hNot : isQuadPaddedFull h q = false) :
    ∃ off, off < 4 ∧ 4 * q + off < h.length ∧ isOccAt h (4 * q + off) = true := by
  unfold isQuadPaddedFull at hNot
  cases h0 : isFreeOrUncommittedAt h (4 * q)
  · have ⟨hlt, hocc⟩ := not_freeOrUncommitted_implies_occ h (4 * q) h0
    exact ⟨0, by omega, by omega, by simpa [Nat.add_zero] using hocc⟩
  · cases h1 : isFreeOrUncommittedAt h (4 * q + 1)
    · have ⟨hlt, hocc⟩ := not_freeOrUncommitted_implies_occ h (4 * q + 1) h1
      exact ⟨1, by omega, hlt, hocc⟩
    · cases h2 : isFreeOrUncommittedAt h (4 * q + 2)
      · have ⟨hlt, hocc⟩ := not_freeOrUncommitted_implies_occ h (4 * q + 2) h2
          |> id
        exact ⟨2, by omega, hlt, hocc⟩
      · cases h3 : isFreeOrUncommittedAt h (4 * q + 3)
        · have ⟨hlt, hocc⟩ := not_freeOrUncommitted_implies_occ h (4 * q + 3) h3
          exact ⟨3, by omega, hlt, hocc⟩
        · rw [h0, h1, h2, h3] at hNot
          contradiction

/-- **THEOREM 4 (`TryShrinkTail` Clean-Tail Quad Non-Degradation)**:
    If every region at or above quad boundary `4 * tailStartQuad` is FREE
    (even when `h.length % 4 ≠ 0`!), NO slot `idx ≥ 4 * tailStartQuad` is ever
    classified as partial (`isAnyPartialFreeAt h idx = false`). -/
theorem partial_alloc_preserves_clean_tail_quads
    (h : Heap) (tailStartQuad idx : Nat)
    (hTailFree : ∀ k, 4 * tailStartQuad ≤ k → k < h.length → isOccAt h k = false)
    (hGe : 4 * tailStartQuad ≤ idx) :
    isAnyPartialFreeAt h idx = false := by
  unfold isAnyPartialFreeAt
  cases hP : isQuadPaddedFull h (idx / 4) with
  | true => simp
  | false =>
      rcases not_paddedFull_has_occupied_member h (idx / 4) hP with
        ⟨off, _, hLt, hOcc⟩
      have hKGe : 4 * tailStartQuad ≤ 4 * (idx / 4) + off := by omega
      have hFalse := hTailFree (4 * (idx / 4) + off) hKGe hLt
      rw [hFalse] at hOcc
      contradiction

def isQuadUnpaddedFullBuggy (h : Heap) (q : Nat) : Bool :=
  isFreeAt h (4 * q) && isFreeAt h (4 * q + 1) &&
  isFreeAt h (4 * q + 2) && isFreeAt h (4 * q + 3)

def selectUnpaddedPartialBuggy (h : Heap) : Option Nat :=
  match findLowest h.length (fun i => isFreeAt h i && !isQuadUnpaddedFullBuggy h (i / 4)) with
  | some i => some i
  | none   => findLowest h.length (isFreeAt h)

def nonAlignedTailHeap : Heap :=
  [.super4, .super4, .super4, .super4,
   .free, .free, .free, .free,
   .free, .free]

theorem broken_unpadded_tail_clobbers_shrink_tail_counterexample :
    selectUnpaddedPartialBuggy nonAlignedTailHeap = some 8 ∧
    selectSingleRegion nonAlignedTailHeap .longLived = some 4 := by
  decide

/-! ## 8. Theorem 5: Atomic 4-Quad Deferred Reclamation & Steal Guard -/

def alignReclaimPrefixToQuad (ids : Array Nat) (want : Nat) : Nat :=
  if want == 0 || want >= ids.size then
    Nat.min want ids.size
  else
    let rec loop (k : Nat) (fuel : Nat) : Nat :=
      match fuel with
      | 0 => k
      | fuel' + 1 =>
          if h : k < ids.size then
            if ids[k] / 4 == ids[k - 1]! / 4 then
              loop (k + 1) fuel'
            else
              k
          else
            k
    loop want (ids.size - want)

def isIntactQueuedQuadAt (ids : List Nat) (pos : Nat) : Bool :=
  match ids.drop pos with
  | r0 :: r1 :: r2 :: r3 :: _ =>
      (r0 % 4 == 0) && (r1 == r0 + 1) && (r2 == r0 + 2) && (r3 == r0 + 3)
  | _ => false

def splitsIntactQuad (ids : List Nat) (splitIdx : Nat) : Bool :=
  (List.range ids.length).any fun pos =>
    isIntactQueuedQuadAt ids pos &&
    decide (pos < splitIdx ∧ splitIdx < pos + 4)

theorem alignLoop_stops_at_quad_boundary (ids : Array Nat) (k fuel : Nat)
    (hkPos : 0 < k) (hkLe : k ≤ ids.size) (hFuel : ids.size - k ≤ fuel) :
    k ≤ alignReclaimPrefixToQuad.loop ids k fuel ∧
    alignReclaimPrefixToQuad.loop ids k fuel ≤ ids.size ∧
    (alignReclaimPrefixToQuad.loop ids k fuel < ids.size →
      ids[alignReclaimPrefixToQuad.loop ids k fuel]! / 4 ≠
      ids[alignReclaimPrefixToQuad.loop ids k fuel - 1]! / 4) := by
  induction fuel generalizing k with
  | zero =>
      have hEq : k = ids.size := by omega
      subst hEq
      unfold alignReclaimPrefixToQuad.loop
      refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
      intro hLt
      exact False.elim (Nat.lt_irrefl _ hLt)
  | succ fuel' ih =>
      unfold alignReclaimPrefixToQuad.loop
      if hLt : k < ids.size then
        simp only [dif_pos hLt]
        have hPrevLt : k - 1 < ids.size := by omega
        have hBangCur : ids[k]! = ids[k]'hLt := getElem!_pos ids k hLt
        have hBangPrev : ids[k - 1]! = ids[k - 1]'hPrevLt :=
          getElem!_pos ids (k - 1) hPrevLt
        if hSame : (ids[k]'hLt / 4 == ids[k - 1]! / 4) = true then
          simp only [hSame, ↓reduceIte]
          have ⟨h1, h2, h3⟩ := ih (k + 1) (by omega) (by omega) (by omega)
          exact ⟨by omega, h2, h3⟩
        else
          have hSameF : (ids[k]'hLt / 4 == ids[k - 1]! / 4) = false :=
            Bool.eq_false_iff.mpr hSame
          simp only [hSameF, Bool.false_eq_true, ↓reduceIte]
          refine ⟨Nat.le_refl _, Nat.le_of_lt hLt, ?_⟩
          intro _ hEqDiv
          rw [hBangCur] at hEqDiv
          have hBeq : (ids[k]'hLt / 4 == ids[k - 1]! / 4) = true :=
            beq_iff_eq.mpr hEqDiv
          exact hSame hBeq
      else
        simp only [dif_neg hLt]
        have hEq : k = ids.size := by omega
        subst hEq
        refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
        intro hBad
        exact False.elim (Nat.lt_irrefl _ hBad)

/-- **THEOREM 5 (Atomic 4-Quad Reclamation Prefix Soundness)**:
    `res = alignReclaimPrefixToQuad ids want` satisfies `min want ids.size ≤ res ≤ ids.size`,
    and whenever `0 < res < ids.size`, `ids[res]` and `ids[res - 1]` lie in
    strictly distinct 4-aligned quads! -/
theorem aligned_reclaim_prefix_never_splits_super_quad
    (ids : Array Nat) (want : Nat) :
    let res := alignReclaimPrefixToQuad ids want
    Nat.min want ids.size ≤ res ∧
    res ≤ ids.size ∧
    (0 < res → res < ids.size → ids[res]! / 4 ≠ ids[res - 1]! / 4) := by
  dsimp
  unfold alignReclaimPrefixToQuad
  if hEdge : (want == 0 || want >= ids.size) = true then
    simp only [hEdge, ↓reduceIte]
    refine ⟨Nat.le_refl _, Nat.min_le_right _ _, ?_⟩
    intro hPos hLt
    rcases Bool.or_eq_true_iff.mp hEdge with hZ | hGe
    · have hw : want = 0 := beq_iff_eq.mp hZ
      subst hw; simp at hPos
    · have hw : ids.size ≤ want := of_decide_eq_true hGe
      have hMin : Nat.min want ids.size = ids.size := Nat.min_eq_right hw
      rw [hMin] at hLt
      exact False.elim (Nat.lt_irrefl _ hLt)
  else
    have hEdgeF : (want == 0 || want >= ids.size) = false :=
      Bool.eq_false_iff.mpr hEdge
    simp only [hEdgeF, Bool.false_eq_true, ↓reduceIte]
    have hPosW : 0 < want := by
      cases want with
      | zero => simp at hEdge
      | succ _ => omega
    have hLtW : want < ids.size := by
      rcases Nat.lt_or_ge want ids.size with hlt | hge
      · exact hlt
      · simp [hge] at hEdge
    have ⟨h1, h2, h3⟩ :=
      alignLoop_stops_at_quad_boundary ids want (ids.size - want)
        hPosW (Nat.le_of_lt hLtW) (Nat.le_refl _)
    have hMin : Nat.min want ids.size = want := Nat.min_eq_left (Nat.le_of_lt hLtW)
    refine ⟨by omega, h2, ?_⟩
    intro _ hResLt
    exact h3 hResLt

theorem broken_unaligned_reclaim_prefix_splits_super_quad_counterexample :
    let idsList := [17, 100, 101, 102, 103]
    let aligned := alignReclaimPrefixToQuad idsList.toArray 4
    splitsIntactQuad idsList 4 = true ∧
    aligned = 5 ∧
    splitsIntactQuad idsList aligned = false := by
  decide

/-! ## 9. Theorem 6: STW Zero-Active-Mutator `mprotect` Trap-Arm Elision -/

inductive MutatorSpState where
  | atSafepointUnmanaged
  | runningManaged
  deriving DecidableEq, Repr

structure StwHandshakeState (N : Nat) where
  stopThreads : Bool
  heavyBarrierDone : Bool
  trapArmed : Bool
  mutators : Fin N → MutatorSpState

def stepMutatorDuringStw {N : Nat} (s : StwHandshakeState N) (m : Fin N) :
    StwHandshakeState N :=
  match s.mutators m with
  | .atSafepointUnmanaged =>
      if s.stopThreads && s.heavyBarrierDone then
        s
      else
        { s with mutators := fun k => if k = m then .runningManaged else s.mutators k }
  | .runningManaged =>
      if s.trapArmed then
        { s with mutators := fun k => if k = m then .atSafepointUnmanaged else s.mutators k }
      else
        s

def allAtSafepoint {N : Nat} (s : StwHandshakeState N) : Prop :=
  ∀ m : Fin N, s.mutators m = .atSafepointUnmanaged

theorem dekker_skip_trap_arm_preserves_stw_exclusion
    {N : Nat} (s : StwHandshakeState N)
    (hStop : s.stopThreads = true)
    (hHeavy : s.heavyBarrierDone = true)
    (hAllSp : allAtSafepoint s) (m : Fin N) :
    allAtSafepoint (stepMutatorDuringStw s m) := by
  intro k
  unfold stepMutatorDuringStw
  rw [hAllSp m]
  simp [hStop, hHeavy, hAllSp k]


/-! ## 10. Theorem 7: `trySuper` 4-Region Escalation & Pre-Full-STW Fallback (`HelixAlloc.c`) -/

inductive TrySuperAction where
  | allocSuper4
  | stallConcGc (waitSpan : Nat)
  | fallbackNonMovingHumongous (span : Nat)
  | escalateFullStw
  deriving DecidableEq, Repr

structure TrySuperEnv where
  span : Nat               -- Underlying object span in {1, 2}
  hasSuper4 : Bool         -- 4-aligned Super-Region slot or 4-run available
  hasSpanRun : Bool        -- `span`-region (1 or 2) non-moving run available
  gcRunning : Bool
  activeGcStalls : Nat
  maxActiveStalls : Nat
  idleStalls : Nat
  humForcedOld : Bool
  oldBelowEntryTarget : Bool
  repeatedZeroReclaimOld : Bool
  oldRegionsPos : Bool

def chooseTrySuperStep (e : TrySuperEnv) : TrySuperAction :=
  if e.hasSuper4 then
    .allocSuper4
  else if e.gcRunning && decide (e.activeGcStalls < e.maxActiveStalls) then
    .stallConcGc 4
  else if !e.gcRunning && decide (e.idleStalls < 2) then
    .stallConcGc 4
  else if !e.humForcedOld && e.oldBelowEntryTarget && !e.repeatedZeroReclaimOld && e.oldRegionsPos then
    .stallConcGc 4
  else if e.hasSpanRun then
    .fallbackNonMovingHumongous e.span
  else
    .escalateFullStw

/-- Every concurrent-GC stall step for `trySuper` waits on `waitSpan = 4`
    (never `waitSpan = 1` or `2`, which would return in 0 ns when `1 <= free - reserve < 4`)
    and never pins a non-moving Humongous island while concurrent GC budget remains. -/
theorem trySuper_conc_gc_stalls_always_wait_for_span4
    (e : TrySuperEnv) :
    (∀ w, chooseTrySuperStep e = .stallConcGc w → w = 4) ∧
    ((e.hasSuper4 = false ∧
      ((e.gcRunning = true ∧ e.activeGcStalls < e.maxActiveStalls) ∨
       (e.gcRunning = false ∧ e.idleStalls < 2) ∨
       (e.humForcedOld = false ∧ e.oldBelowEntryTarget = true ∧
        e.repeatedZeroReclaimOld = false ∧ e.oldRegionsPos = true))) →
      chooseTrySuperStep e = .stallConcGc 4) := by
  unfold chooseTrySuperStep
  constructor
  · intro w hStep
    split at hStep
    · contradiction
    · split at hStep
      · cases hStep; rfl
      · split at hStep
        · cases hStep; rfl
        · split at hStep
          · cases hStep; rfl
          · split at hStep <;> contradiction
  · rintro ⟨hNo4, hStall⟩
    simp only [hNo4, Bool.false_eq_true, ↓reduceIte]
    rcases hStall with ⟨hGc, hAct⟩ | ⟨hNoGc, hIdle⟩ | ⟨hNf, hBt, hNz, hOp⟩
    · simp [hGc, hAct]
    · have hCond1 : (e.gcRunning && decide (e.activeGcStalls < e.maxActiveStalls)) = false := by
        simp [hNoGc]
      simp [hCond1, hNoGc, hIdle]
    · by_cases h1 : (e.gcRunning && decide (e.activeGcStalls < e.maxActiveStalls)) = true
      · simp [h1]
      · have h1f : (e.gcRunning && decide (e.activeGcStalls < e.maxActiveStalls)) = false :=
          Bool.eq_false_iff.mpr h1
        by_cases h2 : (!e.gcRunning && decide (e.idleStalls < 2)) = true
        · simp [h1f, h2]
        · have h2f : (!e.gcRunning && decide (e.idleStalls < 2)) = false :=
            Bool.eq_false_iff.mpr h2
          simp [h1f, h2f, hNf, hBt, hNz, hOp]

/-- Zero spurious Full-STW / zero false OOM on fragmented tight heaps:
    `chooseTrySuperStep` NEVER escalates to `Full STW` while either a 4-region
    Super-Region (`hasSuper4`) OR a `span`-region (`1` or `2`) fallback run
    (`hasSpanRun`) is available! -/
theorem trySuper_humongous_fallback_strictly_precedes_full_stw
    (e : TrySuperEnv)
    (hAvail : e.hasSuper4 = true ∨ e.hasSpanRun = true) :
    chooseTrySuperStep e ≠ .escalateFullStw := by
  unfold chooseTrySuperStep
  rcases hAvail with h4 | hSpan
  · simp [h4]
  · by_cases h4 : e.hasSuper4 = true
    · simp [h4]
    · have h4f : e.hasSuper4 = false := Bool.eq_false_iff.mpr h4
      simp only [h4f, Bool.false_eq_true, ↓reduceIte]
      split
      · decide
      · split
        · decide
        · split
          · decide
          · simp [hSpan]


/-! ## 9. Multi-Socket NUMA Block-Cyclic Affinity, Socket-Stripe Disjointness
         & 64-Card Delta Bundle Soundness (`HelixPolicy.c`, `HelixOldEvac.c`) -/

/-- Block-cyclic NUMA home-slot mapping (`HelixPolicy_NumaSlotForRegion`). -/
def numaSlotForRegion (rId blockShift nodeCount : Nat) : Nat :=
  if nodeCount <= 1 then 0 else (rId >>> blockShift) % nodeCount

/-- Every 4-aligned 4x Medium Super-Region `[4*q .. 4*q+3]` resides completely
    inside a single NUMA block whenever `blockShift >= 2` (`B >= 4`). -/
def checkNumaSuperQuadCoherence : Bool :=
  (List.range 16).all fun nRaw =>
    let n := nRaw + 1
    [2, 3, 4, 5, 6].all fun bShift =>
      (List.range 128).all fun q =>
        let s0 := numaSlotForRegion (4 * q) bShift n
        (numaSlotForRegion (4 * q + 1) bShift n == s0) &&
        (numaSlotForRegion (4 * q + 2) bShift n == s0) &&
        (numaSlotForRegion (4 * q + 3) bShift n == s0)

theorem numa_super_quad_single_home_node :
    checkNumaSuperQuadCoherence = true := by
  decide

/-- Unbounded word-periodicity theorem across ALL `w b n : Nat` and every
    production `blockShift in {2, 3, 4, 5, 6}` (including non-power-of-two
    3/5/6/7-node NUMA topologies): because `2^blockShift` divides `64`,
    `numaWordMasks[(w + n) % n]` equals `numaWordMasks[w % n]` for every bit
    `b` and every bitmap word index `w`. -/
theorem numa_word_masks_periodic_all_topologies
    (w b n bShift : Nat)
    (hShift : bShift = 2 ∨ bShift = 3 ∨ bShift = 4 ∨ bShift = 5 ∨ bShift = 6) :
    numaSlotForRegion (64 * (w + n) + b) bShift n =
      numaSlotForRegion (64 * w + b) bShift n := by
  unfold numaSlotForRegion
  split
  · rfl
  · rcases hShift with rfl | rfl | rfl | rfl | rfl
    · have hEq : 64 * (w + n) + b = (64 * w + b) + (n * 16) * 4 := by omega
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hEq]
      change ((64 * w + b) + (n * 16) * 4) / 4 % n = (64 * w + b) / 4 % n
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < 4), Nat.add_mul_mod_self_left]
    · have hEq : 64 * (w + n) + b = (64 * w + b) + (n * 8) * 8 := by omega
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hEq]
      change ((64 * w + b) + (n * 8) * 8) / 8 % n = (64 * w + b) / 8 % n
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < 8), Nat.add_mul_mod_self_left]
    · have hEq : 64 * (w + n) + b = (64 * w + b) + (n * 4) * 16 := by omega
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hEq]
      change ((64 * w + b) + (n * 4) * 16) / 16 % n = (64 * w + b) / 16 % n
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < 16), Nat.add_mul_mod_self_left]
    · have hEq : 64 * (w + n) + b = (64 * w + b) + (n * 2) * 32 := by omega
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hEq]
      change ((64 * w + b) + (n * 2) * 32) / 32 % n = (64 * w + b) / 32 % n
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < 32), Nat.add_mul_mod_self_left]
    · have hEq : 64 * (w + n) + b = (64 * w + b) + (n * 1) * 64 := by omega
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hEq]
      change ((64 * w + b) + (n * 1) * 64) / 64 % n = (64 * w + b) / 64 % n
      rw [Nat.add_mul_div_right _ _ (by decide : 0 < 64), Nat.add_mul_mod_self_left]

/-- Exact 64-bit SWAR commutativity with NUMA word masks (`UInt64`):
    because `fullMask = swarFullQuadsMask64 (freeComb ||| ~~~validMask)` and
    `oldMask = swarOldTaintedMask64 (~~~freeComb &&& ~~~youngWord &&& validMask)`
    depend solely on global quad occupancy (not `tierWord`), pre-filtering
    `tierWord &&& numaMask` before 3-way SWAR classification yields the exact
    same 64-bit `(youngPartial, oldPartial, fullBits)` words as intersecting
    each classified output class with `numaMask`. -/
theorem numa_mask_commutes_with_swar_quad_partition
    (tierWord freeComb youngWord validMask numaMask : UInt64) :
    let fullMask := swarFullQuadsMask64 (freeComb ||| (~~~validMask))
    let oldMask := swarOldTaintedMask64 ((~~~freeComb) &&& (~~~youngWord) &&& validMask)
    let tValid := tierWord &&& validMask
    let tMaskedValid := (tierWord &&& numaMask) &&& validMask
    ((tMaskedValid &&& (~~~fullMask) &&& (~~~oldMask)) =
       ((tValid &&& (~~~fullMask) &&& (~~~oldMask)) &&& numaMask)) ∧
    ((tMaskedValid &&& (~~~fullMask) &&& oldMask) =
       ((tValid &&& (~~~fullMask) &&& oldMask) &&& numaMask)) ∧
    ((tMaskedValid &&& fullMask) =
       ((tValid &&& fullMask) &&& numaMask)) := by
  have hAndSwap : ∀ (a b c : BitVec 64), (a &&& b) &&& c = (a &&& c) &&& b := by
    intro a b c
    rw [BitVec.and_assoc, BitVec.and_comm b c, ← BitVec.and_assoc]
  refine ⟨?_, ?_, ?_⟩
  · apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_and]
    rw [hAndSwap tierWord.toBitVec numaMask.toBitVec validMask.toBitVec]
    rw [hAndSwap (tierWord.toBitVec &&& validMask.toBitVec) numaMask.toBitVec]
    rw [hAndSwap ((tierWord.toBitVec &&& validMask.toBitVec) &&& _) numaMask.toBitVec]
  · apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_and]
    rw [hAndSwap tierWord.toBitVec numaMask.toBitVec validMask.toBitVec]
    rw [hAndSwap (tierWord.toBitVec &&& validMask.toBitVec) numaMask.toBitVec]
    rw [hAndSwap ((tierWord.toBitVec &&& validMask.toBitVec) &&& _) numaMask.toBitVec]
  · apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_and]
    rw [hAndSwap tierWord.toBitVec numaMask.toBitVec validMask.toBitVec]
    rw [hAndSwap (tierWord.toBitVec &&& validMask.toBitVec) numaMask.toBitVec]

/-- Socket-stripe partition & closed-form O(1) inverse
    (`HelixPolicy_SelectNumaStripe` & `HelixPolicy_NumaSlotForStripe`):
    For all `1 <= N <= S <= 16`:
    1. Every socket `slot in [0, N)` owns a non-empty stripe range `[lo, hi)`;
    2. Distinct sockets own strictly disjoint stripe ranges (Socket 0 CPU 0 and
       Socket 1 CPU 32 NEVER alias onto the same active-pool stripe);
    3. `((s + 1) * N - 1) / S == slot` for every `s in [lo, hi)`. -/
def checkSocketStripeDisjointnessAndInverse : Bool :=
  (List.range 16).all fun nRaw =>
    let n := nRaw + 1
    (List.range 16).all fun sRaw =>
      let sCnt := sRaw + 1
      if sCnt < n then
        true
      else
        let nonEmptyAndInverse :=
          (List.range n).all fun slot =>
            let lo := (slot * sCnt) / n
            let hi := ((slot + 1) * sCnt) / n
            (lo < hi) && (hi <= sCnt) &&
            (List.range (hi - lo)).all fun off =>
              let s := lo + off
              (((s + 1) * n - 1) / sCnt) == slot
        let disjoint :=
          (List.range n).all fun s1 =>
            (List.range n).all fun s2 =>
              if s1 == s2 then
                true
              else
                let lo1 := (s1 * sCnt) / n
                let hi1 := ((s1 + 1) * sCnt) / n
                let lo2 := (s2 * sCnt) / n
                let hi2 := ((s2 + 1) * sCnt) / n
                (hi1 <= lo2) || (hi2 <= lo1)
        nonEmptyAndInverse && disjoint

theorem numa_socket_stripes_disjoint_and_exact_inverse :
    checkSocketStripeDisjointnessAndInverse = true := by
  decide

/-- Soundness of the 2-level 64-card `oldDeltaBundle` / `oldGroupDeltaBundleSnap`
    skip optimization (`196 GiB+` large-heap Phase 4.3 & OldMergeCards):
    Under the conservative superset invariant
    `∀ c, deltaDirty c = true → bundleBit (c / 64) = true`, skipping any 64-card
    bundle where `bundleBit (c / 64) = false` never misses a dirty delta card
    (zero false negatives). -/
theorem delta_bundle_skip_zero_missed_cards
    (deltaDirty : Nat → Bool)
    (bundleBit : Nat → Bool)
    (hSuperset : ∀ c, deltaDirty c = true → bundleBit (c / 64) = true)
    (c : Nat) :
    (bundleBit (c / 64) && deltaDirty c) = deltaDirty c := by
  cases hD : deltaDirty c with
  | false =>
      cases bundleBit (c / 64) <;> rfl
  | true =>
      have hB : bundleBit (c / 64) = true := hSuperset c hD
      simp [hB]

end HelixSuperRegionQuads
