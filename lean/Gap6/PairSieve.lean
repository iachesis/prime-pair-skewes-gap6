import Gap6.Definitions
import Gap6.Execution.Sieve
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.NormNum

namespace Gap6

def represented (n : Nat) : Prop :=
  7 < n ∧ isWheelResidue (n % wheelModulus) = true

instance (n : Nat) : Decidable (represented n) := by
  unfold represented
  infer_instance

set_option maxRecDepth 100000 in
theorem wheelResidues_length : wheelResidues.size = 48 := by decide

set_option maxRecDepth 100000 in
theorem wheelResidues_rank_spec :
    ∀ r < wheelModulus,
      (residueRank r < 48) ↔ r ∈ (wheelResidues.toList : List Nat) := by
  decide

set_option maxRecDepth 100000 in
theorem wheel_residue_characterization :
    ∀ r < wheelModulus,
      (residueRank r < 48) ↔ Nat.Coprime r wheelModulus := by
  decide

noncomputable def basePrimes : Finset Nat := Nat.primesBelow basePrimeLimit

def executableBasePrimesBelow (limit : Nat) : List Nat :=
  (List.range limit).filter (fun q => decide (Nat.Prime q))

def strikeStateFor (limit : Nat) : StrikeState :=
  strikeStateFromPrimes (executableBasePrimesBelow limit)

def initialStrikeState : Unit → StrikeState := fun _ => strikeStateFor basePrimeLimit

def flaggedPrime (lo n : Nat) (flags : ByteArray) : Prop :=
  if isWheelResidue (n % wheelModulus) then
    flagValue flags (localSlot lo n) = 1
  else False

instance (lo n : Nat) (flags : ByteArray) : Decidable (flaggedPrime lo n flags) := by
  unfold flaggedPrime
  split <;> infer_instance

def PrimeFlagsCorrect (lo hi : Nat) (flags : ByteArray) : Prop :=
  ∀ n, lo ≤ n → n < hi → represented n →
    (flaggedPrime lo n flags ↔ Nat.Prime n)

def StrikeStateValid (lo : Nat) (state : StrikeState) : Prop :=
  ∀ cursor ∈ state.cursors.toList,
    cursor.q ∈ basePrimes ∧ cursor.residue < wheelModulus

def pushPrimeWithEvent (state : PairScanState) (p : Nat) : PairScanState × Option Nat :=
  match state.previousPrimes.find? (fun q => q + 6 = p) with
  | some q =>
      ( { previousPrimes := (state.previousPrimes.push p).filter (fun r => p ≤ r + 6)
          eventCount := state.eventCount + 1
          previousEvent := state.lastEvent
          lastEvent := some q },
        some q )
  | none =>
      ( { previousPrimes := (state.previousPrimes.push p).filter (fun r => p ≤ r + 6)
          eventCount := state.eventCount
          previousEvent := state.previousEvent
          lastEvent := state.lastEvent },
        none )

def pushPrime (state : PairScanState) (p : Nat) : PairScanState :=
  (pushPrimeWithEvent state p).1

def scanResidues (lo hi : Nat) (flags : ByteArray) (block residue : Nat)
    (state : PairScanState) : PairScanState :=
  if h : residue < 48 then
    let n := block * wheelModulus + wheelResidues[residue]!
    let state :=
      if lo ≤ n ∧ n < hi ∧ 7 < n ∧ flagValue flags (localSlot lo n) = 1 then
        pushPrime state n
      else state
    scanResidues lo hi flags block (residue + 1) state
  else state
termination_by 48 - residue
decreasing_by omega

def scanWheelBlocks (lo hi : Nat) (flags : ByteArray) (block : Nat)
    (state : PairScanState) : PairScanState :=
  let lastBlock := (hi + wheelModulus - 1) / wheelModulus
  if h : block < lastBlock then
    scanWheelBlocks lo hi flags (block + 1) (scanResidues lo hi flags block 0 state)
  else state
termination_by ((hi + wheelModulus - 1) / wheelModulus) - block
decreasing_by omega

def scanSmallPrimes (lo hi : Nat) (state : PairScanState) : PairScanState :=
  [2, 3, 5, 7].foldl
    (fun state p => if lo ≤ p ∧ p < hi then pushPrime state p else state) state

def scanSegmentPrimes (lo hi : Nat) (flags : ByteArray) (state : PairScanState) :
    PairScanState :=
  scanWheelBlocks lo hi flags (lo / wheelModulus) (scanSmallPrimes lo hi state)

structure SegmentScanResult where
  sieve : SieveOutput
  pairs : PairScanState

def scanSupersegment (lo hi : Nat) (state : StrikeState) (pairs : PairScanState) :
    SegmentScanResult :=
  let sieve := sieveSupersegment lo hi state
  { sieve := sieve
    pairs := scanSegmentPrimes lo hi sieve.flags pairs }

structure PrefixRun where
  finalState : StrikeState
  pairs : PairScanState
  segments : Nat
  deriving Repr

def runSegments (lo hi : Nat) (state : StrikeState) (pairs : PairScanState)
    (segments : Nat) : PrefixRun :=
  if h : lo < hi then
    let segmentHi := min hi (lo + sieveSpan)
    let out := scanSupersegment lo segmentHi state pairs
    runSegments segmentHi hi out.sieve.nextState out.pairs (segments + 1)
  else { finalState := state, pairs := pairs, segments := segments }
termination_by hi - lo
decreasing_by
  have hsegment : lo < min hi (lo + sieveSpan) := by
    rw [Nat.lt_min]
    exact ⟨h, by norm_num [sieveSpan]⟩
  omega

def runPrefix : Unit → PrefixRun := fun _ =>
  runSegments prefixLower (candidateUpper + 1) (initialStrikeState ()) emptyPairScanState 0

def lateSpanLower : Nat := candidateUpper - 4 * sieveSpan
def lateSpanUpper : Nat := candidateUpper

def lateSingleSpanLower : Nat := lateSpanLower
def lateSingleSpanUpper : Nat := lateSingleSpanLower + sieveSpan

def runLateSingle : Unit → PrefixRun := fun _ =>
  runSegments lateSingleSpanLower lateSingleSpanUpper
    (initialStrikeState ()) emptyPairScanState 0

def runLateSpan : Unit → PrefixRun := fun _ =>
  runSegments lateSpanLower lateSpanUpper (initialStrikeState ()) emptyPairScanState 0

end Gap6
