import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk3

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk3Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk3

theorem chunk3_production_check : chunk3Check () = true := by
  native_decide

#print axioms chunk3_production_check

end Gap6.Execution.R2Prod
