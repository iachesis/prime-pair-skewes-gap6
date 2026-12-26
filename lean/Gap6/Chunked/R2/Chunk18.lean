import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk18Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk18_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk18 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk18_production_check

theorem chunk18_count :
    pairCountLT 6 326417514498 = pairCountLT 6 309237645314 + 64677385 := by
  have h := checked_count_add chunk18_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk18.ownedLo = 309237645314 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk18.ownedHi = 326417514498 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk18.expectedEventCount = 64677385 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
