import Gap6.Chunked.ChunkRuntime

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Pure ordinary semantics for the result accumulated by one leaf.

    The event list is a specification only.  It is not generated data and is
    not evaluated at the production cursor size.  The step below mirrors the
    three result fields maintained by `recordEvent`: one-based event ordinal,
    direct-leaf first/last events, and analytic-leaf envelope maximum. -/

def LeafEventsFor (node : BlockNode) (events : List ℕ) : Prop :=
  (∀ p ∈ events, node.lo ≤ p ∧ p < node.hi ∧ Pair 6 p) ∧
    (∀ p, node.lo ≤ p → p < node.hi → Pair 6 p → p ∈ events) ∧
    List.Pairwise (· < ·) events

def leafEventStep (node : BlockNode) (slope : ℕ)
    (state : PrefixLeafResult) (event : ℕ) : PrefixLeafResult :=
  let ordinal := state.eventCount + 1
  let value := intEnvelope slope state.lo ordinal event
  { state with
    eventCount := ordinal
    firstEvent := match node.mode with
      | some (LeafMode.direct _) => state.firstEvent.orElse (fun _ => some event)
      | _ => state.firstEvent
    lastEvent := match node.mode with
      | some (LeafMode.direct _) => some event
      | _ => state.lastEvent
    emax := match node.mode with
      | some LeafMode.analytic => maxEnvelope state.emax value
      | _ => state.emax }

def pushLeafEvents (node : BlockNode) (slope : ℕ)
    (state : PrefixLeafResult) : List ℕ → PrefixLeafResult
  | [] => state
  | event :: events =>
      pushLeafEvents node slope (leafEventStep node slope state event) events

def leafResultFromEvents (node : BlockNode) (slope prefixBefore : ℕ)
    (events : List ℕ) : PrefixLeafResult :=
  events.foldl (leafEventStep node slope) (emptyLeafResult node prefixBefore)

def LeafResultSemantic (node : BlockNode) (slope prefixBefore : ℕ)
    (events : List ℕ) (result : PrefixLeafResult) : Prop :=
  LeafEventsFor node events ∧ result = leafResultFromEvents node slope prefixBefore events

theorem leafEventStep_eventCount (node : BlockNode) (slope : ℕ)
    (state : PrefixLeafResult) (event : ℕ) :
    (leafEventStep node slope state event).eventCount = state.eventCount + 1 := by
  simp [leafEventStep]

theorem leafEventStep_shape (node : BlockNode) (slope : ℕ)
    (state : PrefixLeafResult) (event : ℕ) :
    let result := leafEventStep node slope state event
    result.lo = state.lo ∧ result.hi = state.hi ∧
      result.prefixBefore = state.prefixBefore := by
  simp [leafEventStep]

theorem leafEventStep_direct_fields (node : BlockNode) (slope : ℕ)
    (state : PrefixLeafResult) (event : ℕ) (hdirect :
      ∃ p, node.mode = some (LeafMode.direct p)) :
    (leafEventStep node slope state event).lastEvent = some event ∧
      (leafEventStep node slope state event).firstEvent =
        state.firstEvent.orElse (fun _ => some event) := by
  rcases hdirect with ⟨p, hmode⟩
  simp [leafEventStep, hmode]

theorem leafEventStep_analytic_emax (node : BlockNode) (slope : ℕ)
    (state : PrefixLeafResult) (event : ℕ) (hanalytic :
      node.mode = some LeafMode.analytic) :
    (leafEventStep node slope state event).emax =
      maxEnvelope state.emax
        (intEnvelope slope state.lo (state.eventCount + 1) event) := by
  simp [leafEventStep, hanalytic]

theorem pushLeafEvents_eq_fold (node : BlockNode) (slope : ℕ)
    (state : PrefixLeafResult) (events : List ℕ) :
    pushLeafEvents node slope state events =
      events.foldl (leafEventStep node slope) state := by
  induction events generalizing state with
  | nil => rfl
  | cons event events ih =>
      simp only [pushLeafEvents, List.foldl]
      exact ih (leafEventStep node slope state event)

theorem pushLeafEvents_semantic (node : BlockNode) (slope prefixBefore : ℕ)
    (events : List ℕ) (hevents : LeafEventsFor node events) :
    LeafResultSemantic node slope prefixBefore events
      (pushLeafEvents node slope (emptyLeafResult node prefixBefore) events) := by
  refine ⟨hevents, ?_⟩
  rw [pushLeafEvents_eq_fold]
  rfl

/-! The next two lemmas are the runtime transition boundary for the leaf
    accumulator.  They expose the same transition used by `recordEvent` while
    keeping all leaf data abstract. -/

theorem recordEvent_current_leaf_step (data : ChunkData) (state : ChunkScanState)
    (event prefixBefore fuel : ℕ)
    (hfuel : fuel ≠ 0)
    (hroll : ¬ (state.leafIndex + 1 < data.leaves.size ∧
      state.current.hi ≤ event))
    (houtside : ¬ state.current.hi ≤ event) :
    recordEvent data state event prefixBefore fuel =
      { state with current :=
          (leafEventStep (data.leaves[state.leafIndex]!) state.currentSlope
            state.current event) } := by
  rw [recordEvent, dif_neg hfuel, dif_neg hroll, if_neg houtside]
  rfl

theorem recordEvent_rolls_to_next_leaf (data : ChunkData) (state : ChunkScanState)
    (event prefixBefore fuel : ℕ)
    (hfuel : fuel ≠ 0)
    (hroll : state.leafIndex + 1 < data.leaves.size ∧
      state.current.hi ≤ event) :
    recordEvent data state event prefixBefore fuel =
    recordEvent data
        (startChunkLeafWithPairs data state.pairs
          (state.leafIndex + 1) state.analyticIndex prefixBefore
          (state.results.push state.current))
        event prefixBefore (fuel - 1) := by
  rw [recordEvent]
  rw [dif_neg hfuel, dif_pos hroll]

theorem pushLeafEvents_eventCount_aux (node : BlockNode) (slope : ℕ)
    (state : PrefixLeafResult) (events : List ℕ) :
    (pushLeafEvents node slope state events).eventCount =
      state.eventCount + events.length := by
  induction events generalizing state with
  | nil => simp [pushLeafEvents]
  | cons event events ih =>
      simp only [pushLeafEvents]
      simpa [leafEventStep, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        ih (leafEventStep node slope state event)

theorem pushLeafEvents_eventCount (node : BlockNode) (slope prefixBefore : ℕ)
    (events : List ℕ) :
    (pushLeafEvents node slope (emptyLeafResult node prefixBefore) events).eventCount =
      events.length := by
  simpa [emptyLeafResult] using
    pushLeafEvents_eventCount_aux node slope
      (emptyLeafResult node prefixBefore) events

theorem pushLeafEvents_shape_aux (node : BlockNode) (slope : ℕ)
    (state : PrefixLeafResult) (events : List ℕ) :
    let result := pushLeafEvents node slope state events
    result.lo = state.lo ∧ result.hi = state.hi ∧
      result.prefixBefore = state.prefixBefore := by
  induction events generalizing state with
  | nil => simp [pushLeafEvents]
  | cons event events ih =>
      simp only [pushLeafEvents]
      simpa [leafEventStep] using ih (leafEventStep node slope state event)

theorem pushLeafEvents_shape (node : BlockNode) (slope prefixBefore : ℕ)
    (events : List ℕ) :
    let result := pushLeafEvents node slope (emptyLeafResult node prefixBefore) events
    result.lo = node.lo ∧ result.hi = node.hi ∧
      result.prefixBefore = prefixBefore := by
  simpa [emptyLeafResult] using
    pushLeafEvents_shape_aux node slope
      (emptyLeafResult node prefixBefore) events

theorem startChunkLeafWithPairs_leafIndex (data : ChunkData)
    (pairs : PairScanState) (leafIndex analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) :
    (startChunkLeafWithPairs data pairs leafIndex analyticIndex prefixBefore results).leafIndex =
      leafIndex := by
  simp only [startChunkLeafWithPairs]
  split <;> rfl

theorem startChunkLeafWithPairs_results_size (data : ChunkData)
    (pairs : PairScanState) (leafIndex analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) :
    (startChunkLeafWithPairs data pairs leafIndex analyticIndex prefixBefore results).results.size =
      results.size := by
  simp only [startChunkLeafWithPairs]
  split <;> rfl

theorem finishAux_results_size
    (data : ChunkData) (state : ChunkScanState) (fuel : ℕ)
    (hindex : state.leafIndex < data.leaves.size)
    (hfuel : data.leaves.size - state.leafIndex ≤ fuel) :
    (finishAux data state fuel).results.size =
      state.results.size + (data.leaves.size - state.leafIndex) := by
  induction fuel generalizing state with
  | zero => omega
  | succ fuel ih =>
      rw [finishAux]
      split
      · rename_i hzero
        omega
      · split
        · rename_i hnext
          let next := startChunkLeafWithPairs data state.pairs
            (state.leafIndex + 1) state.analyticIndex state.pairs.eventCount
            (state.results.push state.current)
          have hnextLeaf : next.leafIndex = state.leafIndex + 1 := by
            dsimp [next]
            exact startChunkLeafWithPairs_leafIndex data state.pairs
              (state.leafIndex + 1) state.analyticIndex state.pairs.eventCount
              (state.results.push state.current)
          have hnextSize : next.results.size = state.results.size + 1 := by
            dsimp [next]
            rw [startChunkLeafWithPairs_results_size]
            simp [Array.size_push]
          have hnextIndex : (next : ChunkScanState).leafIndex < data.leaves.size := by
            rw [hnextLeaf]
            exact hnext
          have hnextFuel : data.leaves.size - next.leafIndex ≤ fuel := by
            rw [hnextLeaf]
            omega
          have hrec := ih next hnextIndex hnextFuel
          change (finishAux data next fuel).results.size =
            state.results.size + (data.leaves.size - state.leafIndex)
          calc
            (finishAux data next fuel).results.size =
                next.results.size + (data.leaves.size - next.leafIndex) := hrec
            _ = state.results.size + (data.leaves.size - state.leafIndex) := by
              rw [hnextSize, hnextLeaf]
              omega
        · rename_i hnotnext
          have hlast : state.leafIndex + 1 = data.leaves.size := by omega
          have hdiff : data.leaves.size - state.leafIndex = 1 := by omega
          simp [Array.size_push, hdiff]

theorem finish_results_size (data : ChunkData) (state : ChunkScanState)
    (hindex : state.leafIndex < data.leaves.size) :
    (finish data state).results.size =
      state.results.size + (data.leaves.size - state.leafIndex) := by
  unfold finish
  apply finishAux_results_size data state data.leaves.size hindex
  omega

theorem leafResultSemantic_eventCount
    {node : BlockNode} {slope prefixBefore : ℕ} {events : List ℕ}
    {result : PrefixLeafResult}
    (hresult : LeafResultSemantic node slope prefixBefore events result) :
    result.eventCount = events.length := by
  rw [hresult.2]
  simpa [leafResultFromEvents, pushLeafEvents_eq_fold] using
    pushLeafEvents_eventCount node slope prefixBefore events

theorem leafResultSemantic_shape
    {node : BlockNode} {slope prefixBefore : ℕ} {events : List ℕ}
    {result : PrefixLeafResult}
    (hresult : LeafResultSemantic node slope prefixBefore events result) :
    result.lo = node.lo ∧ result.hi = node.hi ∧
      result.prefixBefore = prefixBefore := by
  rw [hresult.2]
  simpa [leafResultFromEvents, pushLeafEvents_eq_fold] using
    pushLeafEvents_shape node slope prefixBefore events

end Gap6.Chunked
