import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk17Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk17_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk17 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk17_production_check

theorem chunk17_count :
    pairCountLT 6 309237645314 = pairCountLT 6 292057776130 + 64950303 := by
  have h := checked_count_add chunk17_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk17.ownedLo = 292057776130 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk17.ownedHi = 309237645314 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk17.expectedEventCount = 64950303 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
