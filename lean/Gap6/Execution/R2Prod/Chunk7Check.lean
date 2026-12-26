import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk7

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk7Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk7

theorem chunk7_production_check : chunk7Check () = true := by
  native_decide

#print axioms chunk7_production_check

end Gap6.Execution.R2Prod
