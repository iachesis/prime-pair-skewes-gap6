import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R1Prod.Chunk19Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk19_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R1Prod.Generated.chunk19 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R1Prod.chunk19_production_check

theorem chunk19_count :
    pairCountLT 6 343597383682 = pairCountLT 6 326417514498 + 64424420 := by
  have h := checked_count_add chunk19_semantic
  have hlo : Gap6.Execution.R1Prod.Generated.chunk19.ownedLo = 326417514498 := rfl
  have hhi : Gap6.Execution.R1Prod.Generated.chunk19.ownedHi = 343597383682 := rfl
  have hc : Gap6.Execution.R1Prod.Generated.chunk19.expectedEventCount = 64424420 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
