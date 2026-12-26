import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk5

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk5Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk5

theorem chunk5_production_check : chunk5Check () = true := by
  native_decide

#print axioms chunk5_production_check

end Gap6.Execution.R2Prod
