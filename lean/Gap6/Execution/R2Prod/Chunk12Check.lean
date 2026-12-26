import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk12

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk12Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk12

theorem chunk12_production_check : chunk12Check () = true := by
  native_decide

#print axioms chunk12_production_check

end Gap6.Execution.R2Prod
