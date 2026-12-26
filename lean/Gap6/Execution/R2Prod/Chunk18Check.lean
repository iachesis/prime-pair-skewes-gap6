import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk18

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk18Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk18

theorem chunk18_production_check : chunk18Check () = true := by
  native_decide

#print axioms chunk18_production_check

end Gap6.Execution.R2Prod
