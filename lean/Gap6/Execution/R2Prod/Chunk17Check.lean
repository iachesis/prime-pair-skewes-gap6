import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk17

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk17Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk17

theorem chunk17_production_check : chunk17Check () = true := by
  native_decide

#print axioms chunk17_production_check

end Gap6.Execution.R2Prod
