import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk1Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk1_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk1 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk1_production_check

theorem chunk1_count :
    pairCountLT 6 34359738370 = pairCountLT 6 17179869186 + 79077648 := by
  have h := checked_count_add chunk1_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk1.ownedLo = 17179869186 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk1.ownedHi = 34359738370 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk1.expectedEventCount = 79077648 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
