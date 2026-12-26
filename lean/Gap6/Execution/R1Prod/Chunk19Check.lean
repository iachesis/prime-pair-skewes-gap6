import Gap6.Execution.Kernel
import Gap6.Execution.R1Prod.Generated.Chunk19

namespace Gap6.Execution.R1Prod

open Gap6.Chunked

/-! The W=2^34 Chunk19 production equality. The Unit argument keeps
    the closed scan behind the theorem-side native check. -/

@[noinline] def chunk19Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk19

theorem chunk19_production_check : chunk19Check () = true := by
  native_decide

#print axioms chunk19_production_check

end Gap6.Execution.R1Prod
