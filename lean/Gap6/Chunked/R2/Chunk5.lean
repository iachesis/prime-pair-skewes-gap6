import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R2Prod.Chunk5Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk5_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R2Prod.Generated.chunk5 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R2Prod.chunk5_production_check

theorem chunk5_count :
    pairCountLT 6 103079215106 = pairCountLT 6 85899345922 + 71042271 := by
  have h := checked_count_add chunk5_semantic
  have hlo : Gap6.Execution.R2Prod.Generated.chunk5.ownedLo = 85899345922 := rfl
  have hhi : Gap6.Execution.R2Prod.Generated.chunk5.ownedHi = 103079215106 := rfl
  have hc : Gap6.Execution.R2Prod.Generated.chunk5.expectedEventCount = 71042271 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
