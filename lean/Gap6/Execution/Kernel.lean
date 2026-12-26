import Gap6.Execution.ChunkCheckSurface
import Gap6.Execution.BasePrimeTable

namespace Gap6.Execution

open Gap6.Chunked

/-! The only R1-X production execution path. The generated table is data, with
    its equality/correctness boundary kept outside this Mathlib-free library.
    No closed run is evaluated while importing this module. -/

@[noinline] def kernelRunChunk (data : ChunkData) : ChunkRun :=
  runChunkWithPrimes basePrimeTable data

@[noinline] def kernelChunkRuntimeStructureOK (data : ChunkData) : Bool :=
  chunkRunStructureOK data (kernelRunChunk data)

/-- Benchmark-only comparison, where the existing source has no last-two row
    for this cut. All leaf result fields and the complete local count are
    checked. This is deliberately not a production pilot theorem. -/
def chunkBenchmarkRunOK (data : ChunkData) (run : ChunkRun) : Bool :=
  chunkContractOK data &&
    decide (data.scanHi ≤ candidateUpper + 1) &&
    (run.scan.results == data.expected) &&
    (run.scan.pairs.eventCount == data.expectedEventCount)

@[noinline] def kernelBenchmarkOK (data : ChunkData) : Bool :=
  chunkBenchmarkRunOK data (kernelRunChunk data)

end Gap6.Execution
