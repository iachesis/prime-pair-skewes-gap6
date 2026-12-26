import Gap6.Chunked.ChunkLeafControlCore

namespace Gap6.Chunked

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Projection of one possibly rolling runtime `recordEvent` call. -/

theorem leafControl_recordEvent (data : ChunkData) (state : ChunkScanState)
    (event prefixBefore fuel : ℕ) :
    leafControl (recordEvent data state event prefixBefore fuel) =
      recordLeafEvent data (leafControl state) event prefixBefore fuel := by
  induction fuel generalizing state with
  | zero =>
      rw [recordEvent, recordLeafEvent]
      simp
  | succ fuel ih =>
      rw [recordEvent, recordLeafEvent]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, ↓reduceIte, Nat.succ_sub_one]
      by_cases hroll : state.leafIndex + 1 < data.leaves.size ∧ state.current.hi ≤ event
      · rw [dif_pos hroll]
        have hroll' :
            (leafControl state).leafIndex + 1 < data.leaves.size ∧
              (leafControl state).current.hi ≤ event := hroll
        rw [if_pos hroll']
        calc
          leafControl
              (recordEvent data
                (startChunkLeafWithPairs data state.pairs
                  (state.leafIndex + 1) state.analyticIndex prefixBefore
                  (state.results.push state.current))
                event prefixBefore fuel) =
              recordLeafEvent data
                (leafControl
                  (startChunkLeafWithPairs data state.pairs
                    (state.leafIndex + 1) state.analyticIndex prefixBefore
                    (state.results.push state.current)))
                event prefixBefore fuel := ih _
          _ = recordLeafEvent data
                (startLeafControl data (leafControl state).eventCount
                  ((leafControl state).leafIndex + 1)
                  (leafControl state).analyticIndex prefixBefore
                  ((leafControl state).results.push (leafControl state).current))
                event prefixBefore fuel := by
              rw [leafControl_startChunkLeafWithPairs]
              rfl
      · rw [dif_neg hroll]
        have hroll' : ¬ ((leafControl state).leafIndex + 1 < data.leaves.size ∧
            (leafControl state).current.hi ≤ event) := hroll
        rw [if_neg hroll']
        by_cases houtside : state.current.hi ≤ event
        · have houtside' : (leafControl state).current.hi ≤ event := houtside
          rw [if_pos houtside, if_pos houtside']
        · have houtside' : ¬ (leafControl state).current.hi ≤ event := houtside
          rw [if_neg houtside, if_neg houtside']
          rfl

end Gap6.Chunked
