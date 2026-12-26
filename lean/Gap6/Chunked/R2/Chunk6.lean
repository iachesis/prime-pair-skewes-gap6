import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk6Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk6_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk6 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk6_production_check

theorem chunk6_count :
    pairCountLT 6 120259084290 = pairCountLT 6 103079215106 + 70099120 := by
  have h := checked_count_add chunk6_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk6.ownedLo = 103079215106 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk6.ownedHi = 120259084290 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk6.expectedEventCount = 70099120 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
