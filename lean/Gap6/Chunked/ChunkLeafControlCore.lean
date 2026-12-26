import Gap6.Chunked.ChunkPairSummary

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Proof-only projection and event-fold definitions for leaf control. -/

structure LeafControlState where
  eventCount : ℕ
  leafIndex : ℕ
  analyticIndex : ℕ
  current : PrefixLeafResult
  currentSlope : ℕ
  results : Array PrefixLeafResult
  deriving DecidableEq, Repr

@[ext] theorem LeafControlState.ext (a b : LeafControlState)
    (heventCount : a.eventCount = b.eventCount)
    (hleafIndex : a.leafIndex = b.leafIndex)
    (hanalyticIndex : a.analyticIndex = b.analyticIndex)
    (hcurrent : a.current = b.current)
    (hcurrentSlope : a.currentSlope = b.currentSlope)
    (hresults : a.results = b.results) : a = b := by
  cases a
  cases b
  simp_all

def leafControl (state : ChunkScanState) : LeafControlState :=
  { eventCount := state.pairs.eventCount
    leafIndex := state.leafIndex
    analyticIndex := state.analyticIndex
    current := state.current
    currentSlope := state.currentSlope
    results := state.results }

def controlPairs (eventCount : ℕ) : PairScanState :=
  { emptyPairScanState with eventCount := eventCount }

def startLeafControl (data : ChunkData) (eventCount leafIndex analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) : LeafControlState :=
  leafControl (startChunkLeafWithPairs data (controlPairs eventCount)
    leafIndex analyticIndex prefixBefore results)

theorem leafControl_startChunkLeafWithPairs (data : ChunkData)
    (pairs : PairScanState) (leafIndex analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) :
    leafControl (startChunkLeafWithPairs data pairs leafIndex analyticIndex prefixBefore results) =
      startLeafControl data pairs.eventCount leafIndex analyticIndex prefixBefore results := by
  simp only [startLeafControl, leafControl, startChunkLeafWithPairs, controlPairs]
  split <;> rfl

def recordLeafEvent (data : ChunkData) (state : LeafControlState)
    (event prefixBefore fuel : ℕ) : LeafControlState :=
  if fuel = 0 then state
  else if state.leafIndex + 1 < data.leaves.size ∧ state.current.hi ≤ event then
    recordLeafEvent data
      (startLeafControl data state.eventCount (state.leafIndex + 1)
        state.analyticIndex prefixBefore (state.results.push state.current))
      event prefixBefore (fuel - 1)
  else if state.current.hi ≤ event then state
  else
    { state with current :=
        (leafEventStep (data.leaves[state.leafIndex]!) state.currentSlope
          state.current event) }
termination_by fuel
decreasing_by omega

def finishLeafAux (data : ChunkData) (state : LeafControlState)
    (fuel : ℕ) : LeafControlState :=
  if fuel = 0 then state
  else if state.leafIndex + 1 < data.leaves.size then
    finishLeafAux data
      (startLeafControl data state.eventCount (state.leafIndex + 1)
        state.analyticIndex state.eventCount (state.results.push state.current))
      (fuel - 1)
  else { state with results := state.results.push state.current }
termination_by fuel
decreasing_by omega

def finishLeafControl (data : ChunkData) (state : LeafControlState) : LeafControlState :=
  finishLeafAux data state data.leaves.size

def consumeLeafEvent (data : ChunkData) (state : LeafControlState) (event : ℕ) :
    LeafControlState :=
  recordLeafEvent data { state with eventCount := state.eventCount + 1 }
    event state.eventCount data.leaves.size

def consumeLeafEvents (data : ChunkData) (state : LeafControlState) :
    List ℕ → LeafControlState
  | [] => state
  | event :: events => consumeLeafEvents data (consumeLeafEvent data state event) events

def consumeSemanticLeafPrimes (data : ChunkData) (state : LeafControlState) :
    List ℕ → LeafControlState
  | [] => state
  | p :: ps =>
      let next := if isOwnedUpperPair data.ownedLo data.ownedHi p then
        consumeLeafEvent data state (p - 6)
      else state
      consumeSemanticLeafPrimes data next ps

end Gap6.Chunked
