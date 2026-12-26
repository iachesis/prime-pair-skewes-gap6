import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk8Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk8_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk8 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk8_production_check

theorem chunk8_count :
    pairCountLT 6 154618822658 = pairCountLT 6 137438953474 + 68653810 := by
  have h := checked_count_add chunk8_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk8.ownedLo = 137438953474 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk8.ownedHi = 154618822658 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk8.expectedEventCount = 68653810 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
