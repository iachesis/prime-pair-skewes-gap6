import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk10

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk10Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk10

theorem chunk10_production_check : chunk10Check () = true := by
  native_decide

#print axioms chunk10_production_check

end Gap6.Execution.R2Prod
