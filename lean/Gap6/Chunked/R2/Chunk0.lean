import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk0Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk0_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk0 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk0_production_check

theorem chunk0_count :
    pairCountLT 6 17179869186 = pairCountLT 6 2 + 89681189 := by
  have h := checked_count_add chunk0_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk0.ownedLo = 2 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk0.ownedHi = 17179869186 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk0.expectedEventCount = 89681189 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
