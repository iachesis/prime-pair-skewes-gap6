import Gap6.Execution.Sieve
import Gap6.Execution.ChunkData

namespace Gap6.Chunked

open Gap6

/-! Runtime for one independently owned prefix chunk.

    The scan starts with an empty local reducer and a separately sought sieve
    state.  The six-value right halo is scanned so that an event owned by the
    final leaf can still be observed when its right-hand prime is outside the
    owned interval.  Events whose lower member is outside `ownedHi` are not
    counted. -/

def intEnvelope (m a j p : Nat) : Int :=
  (envelopeScale : Int) * (j : Int) - (m : Int) * ((p - a : Nat) : Int)

def maxEnvelope (old : Option Int) (value : Int) : Option Int :=
  match old with
  | none => some value
  | some old => some (max old value)

structure ChunkScanState where
  pairs : PairScanState
  leafIndex : Nat
  analyticIndex : Nat
  current : PrefixLeafResult
  currentSlope : Nat
  results : Array PrefixLeafResult
  deriving DecidableEq, Repr

def emptyLeafResult (node : BlockNode) (prefixBefore : Nat) : PrefixLeafResult :=
  { lo := node.lo
    hi := node.hi
    prefixBefore := prefixBefore
    eventCount := 0
    firstEvent := none
    lastEvent := none
    emax := none }

def startChunkLeafWithPairs (data : ChunkData) (pairs : PairScanState)
    (leafIndex analyticIndex prefixBefore : Nat)
    (results : Array PrefixLeafResult) : ChunkScanState :=
  let node := data.leaves[leafIndex]!
  match node.mode with
  | some LeafMode.analytic =>
      let analytic := data.analytic[analyticIndex]!
      { pairs := pairs
        leafIndex := leafIndex
        analyticIndex := analyticIndex + 1
        current := emptyLeafResult node prefixBefore
        currentSlope := analytic.M
        results := results }
  | some (LeafMode.direct _) =>
      { pairs := pairs
        leafIndex := leafIndex
        analyticIndex := analyticIndex
        current := emptyLeafResult node prefixBefore
        currentSlope := 0
        results := results }
  | none =>
      { pairs := pairs
        leafIndex := leafIndex
        analyticIndex := analyticIndex
        current := emptyLeafResult node prefixBefore
        currentSlope := 0
        results := results }

def pushPrimeWithEventBefore (upper : Nat) (state : PairScanState) (p : Nat) :
    PairScanState × Option Nat :=
  let previousPrimes := (state.previousPrimes.push p).filter
    (fun r => p ≤ r + 6)
  match state.previousPrimes.find? (fun q => q + 6 = p) with
  | some q =>
      if h : q < upper then
        ( { previousPrimes := previousPrimes
            eventCount := state.eventCount + 1
            previousEvent := state.lastEvent
            lastEvent := some q },
          some q )
      else
        ( { state with previousPrimes := previousPrimes }, none )
  | none =>
      ( { state with previousPrimes := previousPrimes }, none )

def recordEvent (data : ChunkData) (state : ChunkScanState)
    (event prefixBefore fuel : Nat) : ChunkScanState :=
  if hfuel : fuel = 0 then state
  else if h : state.leafIndex + 1 < data.leaves.size ∧ state.current.hi ≤ event then
    let state :=
      startChunkLeafWithPairs data state.pairs
        (state.leafIndex + 1) state.analyticIndex prefixBefore
        (state.results.push state.current)
    recordEvent data state event prefixBefore (fuel - 1)
  else if state.current.hi ≤ event then
    state
  else
    let ordinal := state.current.eventCount + 1
    let value := intEnvelope state.currentSlope state.current.lo ordinal event
    let current :=
      { state.current with
        eventCount := ordinal
        firstEvent := match data.leaves[state.leafIndex]!.mode with
          | some (LeafMode.direct _) => state.current.firstEvent.orElse (fun _ => some event)
          | _ => state.current.firstEvent
        lastEvent := match data.leaves[state.leafIndex]!.mode with
          | some (LeafMode.direct _) => some event
          | _ => state.current.lastEvent
        emax := match data.leaves[state.leafIndex]!.mode with
          | some LeafMode.analytic => maxEnvelope state.current.emax value
          | _ => state.current.emax }
    { state with current := current }
termination_by fuel
decreasing_by
  omega

def consumePrime (data : ChunkData) (state : ChunkScanState) (p : Nat) :
    ChunkScanState :=
  let before := state.pairs
  let (pairs, event?) := pushPrimeWithEventBefore data.ownedHi before p
  let state := { state with pairs := pairs }
  match event? with
  | none => state
  | some event => recordEvent data state event before.eventCount data.leaves.size

def scanResidues (data : ChunkData) (lo hi : Nat) (flags : ByteArray)
    (block residue : Nat) (state : ChunkScanState) : ChunkScanState :=
  if h : residue < 48 then
    let n := block * wheelModulus + wheelResidues[residue]!
    let state :=
      if lo ≤ n ∧ n < hi ∧ 7 < n ∧ flagValue flags (localSlot lo n) = 1 then
        consumePrime data state n
      else state
    scanResidues data lo hi flags block (residue + 1) state
  else state
termination_by 48 - residue
decreasing_by
  omega

def scanWheelBlocks (data : ChunkData) (lo hi : Nat) (flags : ByteArray)
    (block : Nat) (state : ChunkScanState) : ChunkScanState :=
  let lastBlock := (hi + wheelModulus - 1) / wheelModulus
  if h : block < lastBlock then
    scanWheelBlocks data lo hi flags (block + 1)
      (scanResidues data lo hi flags block 0 state)
  else state
termination_by ((hi + wheelModulus - 1) / wheelModulus) - block
decreasing_by
  omega

def scanSmallPrimes (data : ChunkData) (lo hi : Nat)
    (state : ChunkScanState) : ChunkScanState :=
  [2, 3, 5, 7].foldl
    (fun state p => if lo ≤ p ∧ p < hi then consumePrime data state p else state) state

def scanSegment (data : ChunkData) (lo hi : Nat) (flags : ByteArray)
    (state : ChunkScanState) : ChunkScanState :=
  scanWheelBlocks data lo hi flags (lo / wheelModulus)
    (scanSmallPrimes data lo hi state)

def finishAux (data : ChunkData) (state : ChunkScanState)
    (fuel : Nat) : ChunkScanState :=
  if hfuel : fuel = 0 then state
  else if h : state.leafIndex + 1 < data.leaves.size then
    let state := startChunkLeafWithPairs data state.pairs
      (state.leafIndex + 1) state.analyticIndex state.pairs.eventCount
      (state.results.push state.current)
    finishAux data state (fuel - 1)
  else { state with results := state.results.push state.current }
termination_by fuel
decreasing_by
  omega

def finish (data : ChunkData) (state : ChunkScanState) : ChunkScanState :=
  finishAux data state data.leaves.size

def initialScanState (data : ChunkData) : ChunkScanState :=
  startChunkLeafWithPairs data emptyPairScanState 0 0 0 #[]

def seekCursorAt (lo : Nat) (cursor : StrikeCursor) : StrikeCursor :=
  let lower := max (cursor.q * cursor.q) lo
  { cursor with next := firstAtLeast cursor.next (wheelModulus * cursor.q) lower }

def seekStrikeStateAt (lo : Nat) (state : StrikeState) : StrikeState :=
  { cursors := state.cursors.map (seekCursorAt lo) }

structure ChunkRun where
  finalState : StrikeState
  scan : ChunkScanState
  segments : Nat
  deriving Repr

def runSegments (data : ChunkData) (lo hi : Nat)
    (state : StrikeState) (scan : ChunkScanState) (segments : Nat) : ChunkRun :=
  if h : lo < hi then
    let segmentHi := min hi (lo + sieveSpan)
    let sieve := sieveSupersegment lo segmentHi state
    let scan := scanSegment data lo segmentHi sieve.flags scan
    runSegments data segmentHi hi sieve.nextState scan (segments + 1)
  else
    { finalState := state
      scan := finish data scan
      segments := segments }
termination_by hi - lo
decreasing_by
  have hsegment : lo < min hi (lo + sieveSpan) := by
    rw [Nat.lt_min]
    have hs : 0 < sieveSpan := by decide
    exact ⟨h, by omega⟩
  omega


def initialChunkStrikeStateWithPrimes (primes : List Nat) (lo : Nat) : StrikeState :=
  seekStrikeStateAt lo (strikeStateFromPrimes primes)

def runChunkWithPrimes (primes : List Nat) (data : ChunkData) : ChunkRun :=
  runSegments data data.ownedLo data.scanHi
    (initialChunkStrikeStateWithPrimes primes data.ownedLo) (initialScanState data) 0

end Gap6.Chunked
