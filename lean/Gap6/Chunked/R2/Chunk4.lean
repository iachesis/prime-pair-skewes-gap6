import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk4Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk4_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk4 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk4_production_check

theorem chunk4_count :
    pairCountLT 6 85899345922 = pairCountLT 6 68719476738 + 72201958 := by
  have h := checked_count_add chunk4_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk4.ownedLo = 68719476738 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk4.ownedHi = 85899345922 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk4.expectedEventCount = 72201958 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
