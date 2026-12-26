import Gap6.Chunked.R2CountLemmas
import Gap6.Chunked.KernelCorrectness
import Gap6.Execution.R1Prod.Chunk20Check

namespace Gap6.Chunked.R2

open Gap6

/-! Generated ordinary wrapper. The production source/check is unchanged. -/

theorem chunk20_semantic :
    CheckedChunkRunSemantic Gap6.Execution.R1Prod.Generated.chunk20 :=
  Gap6.Execution.checkedKernel_semantic _ Gap6.Execution.R1Prod.chunk20_production_check

theorem chunk20_count :
    pairCountLT 6 349018493648 = pairCountLT 6 343597383682 + 20283333 := by
  have h := checked_count_add chunk20_semantic
  have hlo : Gap6.Execution.R1Prod.Generated.chunk20.ownedLo = 343597383682 := rfl
  have hhi : Gap6.Execution.R1Prod.Generated.chunk20.ownedHi = 349018493648 := rfl
  have hc : Gap6.Execution.R1Prod.Generated.chunk20.expectedEventCount = 20283333 := rfl
  rw [hlo, hhi, hc] at h
  exact h

end Gap6.Chunked.R2
