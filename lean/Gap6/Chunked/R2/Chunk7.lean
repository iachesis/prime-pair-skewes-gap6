import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk7Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk7_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk7 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk7_production_check

theorem chunk7_count :
    pairCountLT 6 137438953474 = pairCountLT 6 120259084290 + 69326199 := by
  have h := checked_count_add chunk7_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk7.ownedLo = 120259084290 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk7.ownedHi = 137438953474 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk7.expectedEventCount = 69326199 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
