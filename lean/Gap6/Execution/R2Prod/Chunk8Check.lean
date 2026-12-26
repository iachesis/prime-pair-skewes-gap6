import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk8

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk8Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk8

theorem chunk8_production_check : chunk8Check () = true := by
  native_decide

#print axioms chunk8_production_check

end Gap6.Execution.R2Prod
