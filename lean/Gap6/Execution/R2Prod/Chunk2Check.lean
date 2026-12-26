import Gap6.Execution.Kernel
import Gap6.Execution.R2Prod.Generated.Chunk2

namespace Gap6.Execution.R2Prod

open Gap6.Chunked

@[noinline] def chunk2Check (_ : Unit) : Bool :=
  kernelChunkRuntimeStructureOK Generated.chunk2

theorem chunk2_production_check : chunk2Check () = true := by
  native_decide

#print axioms chunk2_production_check

end Gap6.Execution.R2Prod
