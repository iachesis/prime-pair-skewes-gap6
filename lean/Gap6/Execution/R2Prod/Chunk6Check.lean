import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk6

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk6Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk6

theorem chunk6_production_check : chunk6Check () = true := by
  native_decide

#print axioms chunk6_production_check

end Gap6.Execution.R2Prod
