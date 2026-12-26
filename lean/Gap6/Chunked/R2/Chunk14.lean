import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk14Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk14_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk14 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk14_production_check

theorem chunk14_count :
    pairCountLT 6 257698037762 = pairCountLT 6 240518168578 + 65881470 := by
  have h := checked_count_add chunk14_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk14.ownedLo = 240518168578 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk14.ownedHi = 257698037762 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk14.expectedEventCount = 65881470 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
