import Gap6.Execution.Kernel
import Gap6.Chunked.ChunkGolden

namespace Gap6.Execution

open Gap6.Chunked

/-! Ordinary equivalence to the enumeration kernel. The table equality is an explicit
    hypothesis here: this generic module imports no table-correctness native
    theorem and no benchmark/production native result. -/

theorem runChunkWithPrimes_eq_runChunk (primes : List Nat) (data : ChunkData)
    (htable : primes = executableBasePrimesBelow basePrimeLimit) :
    runChunkWithPrimes primes data = runChunk data := by
  subst primes
  rfl

theorem kernelRunChunk_eq_runChunk (data : ChunkData)
    (htable : basePrimeTable = executableBasePrimesBelow basePrimeLimit) :
    kernelRunChunk data = runChunk data :=
  runChunkWithPrimes_eq_runChunk basePrimeTable data htable

theorem kernelChunkRuntimeStructureOK_eq (data : ChunkData)
    (htable : basePrimeTable = executableBasePrimesBelow basePrimeLimit) :
    kernelChunkRuntimeStructureOK data = chunkRuntimeStructureOK data := by
  unfold kernelChunkRuntimeStructureOK chunkRuntimeStructureOK
  rw [kernelRunChunk_eq_runChunk data htable]

theorem kernelChunkRuntimeStructureOK_semantic (data : ChunkData)
    (htable : basePrimeTable = executableBasePrimesBelow basePrimeLimit)
    (hcheck : kernelChunkRuntimeStructureOK data = true) :
    CheckedChunkRunSemantic data := by
  rw [kernelChunkRuntimeStructureOK_eq data htable] at hcheck
  exact chunkRuntimeStructureOK_semantic data hcheck

theorem kernelBenchmarkOK_eq (data : ChunkData)
    (htable : basePrimeTable = executableBasePrimesBelow basePrimeLimit) :
    kernelBenchmarkOK data = chunkBenchmarkRunOK data (runChunk data) := by
  unfold kernelBenchmarkOK
  rw [kernelRunChunk_eq_runChunk data htable]

#print axioms runChunkWithPrimes_eq_runChunk
#print axioms kernelRunChunk_eq_runChunk
#print axioms kernelChunkRuntimeStructureOK_eq
#print axioms kernelChunkRuntimeStructureOK_semantic
#print axioms kernelBenchmarkOK_eq

end Gap6.Execution
