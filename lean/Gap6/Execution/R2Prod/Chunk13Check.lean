import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk13

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk13Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk13

theorem chunk13_production_check : chunk13Check () = true := by
  native_decide

#print axioms chunk13_production_check

end Gap6.Execution.R2Prod
