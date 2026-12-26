import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk9Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk9_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk9 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk9_production_check

theorem chunk9_count :
    pairCountLT 6 171798691842 = pairCountLT 6 154618822658 + 68051293 := by
  have h := checked_count_add chunk9_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk9.ownedLo = 154618822658 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk9.ownedHi = 171798691842 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk9.expectedEventCount = 68051293 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
