import Gap6.Chunked.ChunkLeafControlCore

namespace Gap6.Chunked

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Projection of runtime finishing into the proof-only leaf-control state. -/

theorem leafControl_finishAux (data : ChunkData) (state : ChunkScanState)
    (fuel : ℕ) :
    leafControl (finishAux data state fuel) = finishLeafAux data (leafControl state) fuel := by
  induction fuel generalizing state with
  | zero =>
      rw [finishAux, finishLeafAux]
      simp
  | succ fuel ih =>
      rw [finishAux, finishLeafAux]
      simp only [Nat.succ_ne_zero, ↓reduceDIte, ↓reduceIte, Nat.succ_sub_one]
      by_cases hnext : state.leafIndex + 1 < data.leaves.size
      · rw [dif_pos hnext]
        have hnext' : (leafControl state).leafIndex + 1 < data.leaves.size := hnext
        rw [if_pos hnext']
        calc
          leafControl
              (finishAux data
                (startChunkLeafWithPairs data state.pairs
                  (state.leafIndex + 1) state.analyticIndex state.pairs.eventCount
                  (state.results.push state.current)) fuel) =
              finishLeafAux data
                (leafControl
                  (startChunkLeafWithPairs data state.pairs
                    (state.leafIndex + 1) state.analyticIndex state.pairs.eventCount
                    (state.results.push state.current))) fuel := ih _
          _ = finishLeafAux data
                (startLeafControl data (leafControl state).eventCount
                  ((leafControl state).leafIndex + 1)
                  (leafControl state).analyticIndex (leafControl state).eventCount
                  ((leafControl state).results.push (leafControl state).current)) fuel := by
              rw [leafControl_startChunkLeafWithPairs]
              rfl
      · rw [dif_neg hnext]
        have hnext' : ¬ ((leafControl state).leafIndex + 1 < data.leaves.size) := hnext
        rw [if_neg hnext']
        rfl

theorem leafControl_finish (data : ChunkData) (state : ChunkScanState) :
    leafControl (finish data state) = finishLeafControl data (leafControl state) := by
  exact leafControl_finishAux data state data.leaves.size

end Gap6.Chunked
