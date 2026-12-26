import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk16Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk16_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk16 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk16_production_check

theorem chunk16_count :
    pairCountLT 6 292057776130 = pairCountLT 6 274877906946 + 65241667 := by
  have h := checked_count_add chunk16_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk16.ownedLo = 274877906946 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk16.ownedHi = 292057776130 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk16.expectedEventCount = 65241667 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
