import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk0

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk0Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk0

theorem chunk0_production_check : chunk0Check () = true := by
  native_decide

#print axioms chunk0_production_check

end Gap6.Execution.R2Prod
