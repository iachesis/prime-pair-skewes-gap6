import Gap6.Chunked.KernelEquivalence
import Gap6.Chunked.BasePrimeTableCorrectness

namespace Gap6.Execution

open Gap6.Chunked

/-- The instantiated semantic wrapper exposes precisely the reusable base-table
    native boundary. A future production check supplies its own one Bool fact. -/
theorem checkedKernel_semantic (data : ChunkData)
    (hcheck : kernelChunkRuntimeStructureOK data = true) :
    CheckedChunkRunSemantic data :=
  kernelChunkRuntimeStructureOK_semantic data basePrimeTable_eq_executable hcheck

#print axioms checkedKernel_semantic

end Gap6.Execution
