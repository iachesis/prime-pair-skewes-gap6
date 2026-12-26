import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk11

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk11Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk11

theorem chunk11_production_check : chunk11Check () = true := by
  native_decide

#print axioms chunk11_production_check

end Gap6.Execution.R2Prod
