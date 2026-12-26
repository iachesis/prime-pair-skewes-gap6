import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk13Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk13_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk13 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk13_production_check

theorem chunk13_count :
    pairCountLT 6 240518168578 = pairCountLT 6 223338299394 + 66240910 := by
  have h := checked_count_add chunk13_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk13.ownedLo = 223338299394 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk13.ownedHi = 240518168578 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk13.expectedEventCount = 66240910 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
