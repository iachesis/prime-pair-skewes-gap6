import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk12Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk12_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk12 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk12_production_check

theorem chunk12_count :
    pairCountLT 6 223338299394 = pairCountLT 6 206158430210 + 66639735 := by
  have h := checked_count_add chunk12_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk12.ownedLo = 206158430210 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk12.ownedHi = 223338299394 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk12.expectedEventCount = 66639735 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
