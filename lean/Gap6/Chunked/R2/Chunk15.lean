import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk15Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk15_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk15 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk15_production_check

theorem chunk15_count :
    pairCountLT 6 274877906946 = pairCountLT 6 257698037762 + 65555581 := by
  have h := checked_count_add chunk15_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk15.ownedLo = 257698037762 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk15.ownedHi = 274877906946 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk15.expectedEventCount = 65555581 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
