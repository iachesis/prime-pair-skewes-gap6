import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk4

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk4Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk4

theorem chunk4_production_check : chunk4Check () = true := by
  native_decide

#print axioms chunk4_production_check

end Gap6.Execution.R2Prod
