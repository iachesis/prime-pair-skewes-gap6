import Gap6.Execution.Kernel
import Gap6.Execution.R1Prod.Generated.Chunk20

namespace Gap6.Execution.R1Prod

open Gap6.Chunked

/-! The W=2^34 Chunk20 production equality covers the final
    partial chunk ending at the candidate. -/

@[noinline] def chunk20Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk20

theorem chunk20_production_check : chunk20Check () = true := by
  native_decide

#print axioms chunk20_production_check

end Gap6.Execution.R1Prod
