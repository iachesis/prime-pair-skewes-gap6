import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk10Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk10_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk10 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk10_production_check

theorem chunk10_count :
    pairCountLT 6 188978561026 = pairCountLT 6 171798691842 + 67526080 := by
  have h := checked_count_add chunk10_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk10.ownedLo = 171798691842 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk10.ownedHi = 188978561026 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk10.expectedEventCount = 67526080 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
