import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk3Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk3_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk3 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk3_production_check

theorem chunk3_count :
    pairCountLT 6 68719476738 = pairCountLT 6 51539607554 + 73664426 := by
  have h := checked_count_add chunk3_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk3.ownedLo = 51539607554 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk3.ownedHi = 68719476738 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk3.expectedEventCount = 73664426 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
