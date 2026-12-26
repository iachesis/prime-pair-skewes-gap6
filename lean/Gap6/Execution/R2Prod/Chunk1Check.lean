import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk1

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk1Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk1

theorem chunk1_production_check : chunk1Check () = true := by
  native_decide

#print axioms chunk1_production_check

end Gap6.Execution.R2Prod
