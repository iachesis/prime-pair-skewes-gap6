import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk16

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk16Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk16

theorem chunk16_production_check : chunk16Check () = true := by
  native_decide

#print axioms chunk16_production_check

end Gap6.Execution.R2Prod
