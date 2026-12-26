import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk14

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk14Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk14

theorem chunk14_production_check : chunk14Check () = true := by
  native_decide

#print axioms chunk14_production_check

end Gap6.Execution.R2Prod
