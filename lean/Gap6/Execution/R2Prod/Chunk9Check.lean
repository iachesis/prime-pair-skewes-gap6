import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk9

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk9Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk9

theorem chunk9_production_check : chunk9Check () = true := by
  native_decide

#print axioms chunk9_production_check

end Gap6.Execution.R2Prod
