import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk11Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk11_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk11 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk11_production_check

theorem chunk11_count :
    pairCountLT 6 206158430210 = pairCountLT 6 188978561026 + 67069973 := by
  have h := checked_count_add chunk11_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk11.ownedLo = 188978561026 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk11.ownedHi = 206158430210 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk11.expectedEventCount = 67069973 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
