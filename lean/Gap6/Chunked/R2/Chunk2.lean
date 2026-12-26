import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk2Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk2_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk2 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk2_production_check

theorem chunk2_count :
    pairCountLT 6 51539607554 = pairCountLT 6 34359738370 + 75720225 := by
  have h := checked_count_add chunk2_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk2.ownedLo = 34359738370 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk2.ownedHi = 51539607554 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk2.expectedEventCount = 75720225 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
