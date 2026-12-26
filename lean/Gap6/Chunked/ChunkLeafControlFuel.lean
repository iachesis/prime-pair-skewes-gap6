import Gap6.Chunked.ChunkLeafControlCore
import Gap6.Chunked.ChunkStructureSoundness

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Fuel stability and within-leaf execution for the proof-only leaf machine. -/

def referenceLeafSlope (data : ChunkData) (node : BlockNode)
    (analyticIndex : ℕ) : ℕ :=
  match node.mode with
  | some LeafMode.analytic => data.analytic[analyticIndex]!.M
  | _ => 0

@[simp] theorem startLeafControl_eventCount
    (data : ChunkData) (eventCount leafIndex analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) :
    (startLeafControl data eventCount leafIndex analyticIndex prefixBefore results).eventCount =
      eventCount := by
  simp only [startLeafControl, leafControl, startChunkLeafWithPairs, controlPairs]
  split <;> rfl

@[simp] theorem startLeafControl_leafIndex
    (data : ChunkData) (eventCount leafIndex analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) :
    (startLeafControl data eventCount leafIndex analyticIndex prefixBefore results).leafIndex =
      leafIndex := by
  simp only [startLeafControl, leafControl, startChunkLeafWithPairs, controlPairs]
  split <;> rfl

@[simp] theorem startLeafControl_analyticIndex
    (data : ChunkData) (eventCount leafIndex analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) :
    (startLeafControl data eventCount leafIndex analyticIndex prefixBefore results).analyticIndex =
      nextAnalyticIndex data.leaves[leafIndex]! analyticIndex := by
  simp only [startLeafControl, leafControl, startChunkLeafWithPairs, controlPairs,
    nextAnalyticIndex]
  split <;> simp_all [nextAnalyticIndex]

@[simp] theorem startLeafControl_current
    (data : ChunkData) (eventCount leafIndex analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) :
    (startLeafControl data eventCount leafIndex analyticIndex prefixBefore results).current =
      emptyLeafResult data.leaves[leafIndex]! prefixBefore := by
  simp only [startLeafControl, leafControl, startChunkLeafWithPairs, controlPairs]
  split <;> rfl

@[simp] theorem startLeafControl_currentSlope
    (data : ChunkData) (eventCount leafIndex analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) :
    (startLeafControl data eventCount leafIndex analyticIndex prefixBefore results).currentSlope =
      referenceLeafSlope data data.leaves[leafIndex]! analyticIndex := by
  simp only [startLeafControl, leafControl, startChunkLeafWithPairs, controlPairs,
    referenceLeafSlope]
  split <;> simp_all [referenceLeafSlope]

@[simp] theorem startLeafControl_results
    (data : ChunkData) (eventCount leafIndex analyticIndex prefixBefore : ℕ)
    (results : Array PrefixLeafResult) :
    (startLeafControl data eventCount leafIndex analyticIndex prefixBefore results).results =
      results := by
  simp only [startLeafControl, leafControl, startChunkLeafWithPairs, controlPairs]
  split <;> rfl

theorem consumeLeafEvent_current
    (data : ChunkData) (state : LeafControlState) (node : BlockNode) (event : ℕ)
    (hindex : state.leafIndex < data.leaves.size)
    (hnode : data.leaves[state.leafIndex]! = node)
    (hcurrentHi : state.current.hi = node.hi)
    (hevent : event < node.hi) :
    consumeLeafEvent data state event =
      { state with
        eventCount := state.eventCount + 1
        current := leafEventStep node state.currentSlope state.current event } := by
  have hsize : data.leaves.size ≠ 0 := by omega
  have hroll : ¬ (state.leafIndex + 1 < data.leaves.size ∧
      state.current.hi ≤ event) := by omega
  have houtside : ¬ state.current.hi ≤ event := by omega
  rw [consumeLeafEvent, recordLeafEvent, if_neg hsize, if_neg hroll,
    if_neg houtside]
  rw [hnode]

theorem consumeLeafEvents_current
    (data : ChunkData) (state : LeafControlState) (node : BlockNode)
    (events : List ℕ)
    (hindex : state.leafIndex < data.leaves.size)
    (hnode : data.leaves[state.leafIndex]! = node)
    (hcurrentHi : state.current.hi = node.hi)
    (hevents : ∀ event, event ∈ events → event < node.hi) :
    consumeLeafEvents data state events =
      { state with
        eventCount := state.eventCount + events.length
        current := pushLeafEvents node state.currentSlope state.current events } := by
  induction events generalizing state with
  | nil => simp [consumeLeafEvents, pushLeafEvents]
  | cons event events ih =>
      have hevent : event < node.hi := hevents event (by simp)
      have hstep := consumeLeafEvent_current data state node event hindex hnode
        hcurrentHi hevent
      rw [consumeLeafEvents, hstep]
      have htail := ih
        ({ state with
          eventCount := state.eventCount + 1
          current := leafEventStep node state.currentSlope state.current event })
        (by simpa) (by simpa using hnode)
        (by simp [leafEventStep, hcurrentHi])
        (by
          intro candidate hcandidate
          exact hevents candidate (by simp [hcandidate]))
      rw [htail]
      apply LeafControlState.ext <;>
        simp [pushLeafEvents, leafEventStep, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm]

theorem recordLeafEvent_start_fuel_eq
    (data : ChunkData) (i cursor analyticIndex eventCount prefixBefore event : ℕ)
    (results : Array PrefixLeafResult) (fuel₁ fuel₂ : ℕ)
    (hstructure : LeavesStructureFrom data i cursor analyticIndex)
    (hcursor : cursor ≤ event)
    (hevent : event < data.ownedHi)
    (hfuel₁ : data.leaves.size - i ≤ fuel₁)
    (hfuel₂ : data.leaves.size - i ≤ fuel₂) :
    recordLeafEvent data
        (startLeafControl data eventCount i analyticIndex prefixBefore results)
        event prefixBefore fuel₁ =
      recordLeafEvent data
        (startLeafControl data eventCount i analyticIndex prefixBefore results)
        event prefixBefore fuel₂ := by
  by_cases hindex : i < data.leaves.size
  · rw [LeavesStructureFrom, dif_pos hindex] at hstructure
    have hfuel₁ne : fuel₁ ≠ 0 := by omega
    have hfuel₂ne : fuel₂ ≠ 0 := by omega
    let state := startLeafControl data eventCount i analyticIndex prefixBefore results
    have hstateIndex : state.leafIndex = i := by simp [state]
    have hstateHi : state.current.hi = data.leaves[i]!.hi := by
      simp [state, emptyLeafResult]
    by_cases hwithin : event < data.leaves[i]!.hi
    · have hroll : ¬ (state.leafIndex + 1 < data.leaves.size ∧
          state.current.hi ≤ event) := by omega
      have houtside : ¬ state.current.hi ≤ event := by omega
      have hleft : recordLeafEvent data state event prefixBefore fuel₁ =
          { state with current := (leafEventStep (data.leaves[i]!)
            state.currentSlope state.current event) } := by
        rw [recordLeafEvent, if_neg hfuel₁ne, if_neg hroll, if_neg houtside]
        rw [hstateIndex]
      have hright : recordLeafEvent data state event prefixBefore fuel₂ =
          { state with current := (leafEventStep (data.leaves[i]!)
            state.currentSlope state.current event) } := by
        rw [recordLeafEvent, if_neg hfuel₂ne, if_neg hroll, if_neg houtside]
        rw [hstateIndex]
      exact hleft.trans hright.symm
    · have hnext : i + 1 < data.leaves.size := by
        by_contra hlast
        have hend := hstructure.2.2.2.2.2
        rw [LeavesStructureFrom, dif_neg (by omega)] at hend
        omega
      have hroll : state.leafIndex + 1 < data.leaves.size ∧
          state.current.hi ≤ event := by omega
      let nextResults := results.push state.current
      let next := startLeafControl data eventCount (i + 1)
        (nextAnalyticIndex data.leaves[i]! analyticIndex) prefixBefore nextResults
      have hnextEq : startLeafControl data state.eventCount (state.leafIndex + 1)
          state.analyticIndex prefixBefore (state.results.push state.current) = next := by
        apply LeafControlState.ext <;> simp [state, next, nextResults]
      have hleft : recordLeafEvent data state event prefixBefore fuel₁ =
          recordLeafEvent data next event prefixBefore (fuel₁ - 1) := by
        rw [recordLeafEvent, if_neg hfuel₁ne, if_pos hroll]
        rw [hnextEq]
      have hright : recordLeafEvent data state event prefixBefore fuel₂ =
          recordLeafEvent data next event prefixBefore (fuel₂ - 1) := by
        rw [recordLeafEvent, if_neg hfuel₂ne, if_pos hroll]
        rw [hnextEq]
      rw [hleft, hright]
      apply recordLeafEvent_start_fuel_eq data (i + 1) data.leaves[i]!.hi
        (nextAnalyticIndex data.leaves[i]! analyticIndex) eventCount prefixBefore
        event nextResults (fuel₁ - 1) (fuel₂ - 1)
        hstructure.2.2.2.2.2 (by omega) hevent <;> omega
  · rw [LeavesStructureFrom] at hstructure
    split at hstructure <;> omega
termination_by data.leaves.size - i
decreasing_by omega

theorem finishLeafAux_start_fuel_eq
    (data : ChunkData) (i cursor analyticIndex eventCount prefixBefore : ℕ)
    (results : Array PrefixLeafResult) (fuel₁ fuel₂ : ℕ)
    (hindex : i < data.leaves.size)
    (hstructure : LeavesStructureFrom data i cursor analyticIndex)
    (hfuel₁ : data.leaves.size - i ≤ fuel₁)
    (hfuel₂ : data.leaves.size - i ≤ fuel₂) :
    finishLeafAux data
        (startLeafControl data eventCount i analyticIndex prefixBefore results) fuel₁ =
      finishLeafAux data
        (startLeafControl data eventCount i analyticIndex prefixBefore results) fuel₂ := by
  rw [LeavesStructureFrom, dif_pos hindex] at hstructure
  have hfuel₁ne : fuel₁ ≠ 0 := by omega
  have hfuel₂ne : fuel₂ ≠ 0 := by omega
  let state := startLeafControl data eventCount i analyticIndex prefixBefore results
  have hstateIndex : state.leafIndex = i := by simp [state]
  by_cases hnext : i + 1 < data.leaves.size
  · have hnextState : state.leafIndex + 1 < data.leaves.size := by omega
    let nextResults := results.push state.current
    let next := startLeafControl data eventCount (i + 1)
      (nextAnalyticIndex data.leaves[i]! analyticIndex) eventCount nextResults
    have hnextEq : startLeafControl data state.eventCount (state.leafIndex + 1)
        state.analyticIndex state.eventCount (state.results.push state.current) = next := by
      apply LeafControlState.ext <;> simp [state, next, nextResults]
    have hleft : finishLeafAux data state fuel₁ =
        finishLeafAux data next (fuel₁ - 1) := by
      rw [finishLeafAux, if_neg hfuel₁ne, if_pos hnextState]
      rw [hnextEq]
    have hright : finishLeafAux data state fuel₂ =
        finishLeafAux data next (fuel₂ - 1) := by
      rw [finishLeafAux, if_neg hfuel₂ne, if_pos hnextState]
      rw [hnextEq]
    rw [hleft, hright]
    apply finishLeafAux_start_fuel_eq data (i + 1) data.leaves[i]!.hi
      (nextAnalyticIndex data.leaves[i]! analyticIndex) eventCount eventCount
      nextResults (fuel₁ - 1) (fuel₂ - 1) hnext hstructure.2.2.2.2.2 <;> omega
  · have hlast : ¬ state.leafIndex + 1 < data.leaves.size := by omega
    rw [finishLeafAux, if_neg hfuel₁ne, if_neg hlast,
      finishLeafAux, if_neg hfuel₂ne, if_neg hlast]
termination_by data.leaves.size - i
decreasing_by omega

end Gap6.Chunked
