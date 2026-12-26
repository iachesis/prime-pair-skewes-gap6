import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk15

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk15Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk15

theorem chunk15_production_check : chunk15Check () = true := by
  native_decide

#print axioms chunk15_production_check

end Gap6.Execution.R2Prod
