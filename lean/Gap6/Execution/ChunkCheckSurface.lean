import Gap6.Execution.ChunkChecks

namespace Gap6.Chunked

def chunkRunStructureOK (data : ChunkData) (run : ChunkRun) : Bool :=
  chunkContractOK data &&
    decide (data.scanHi ≤ candidateUpper + 1) &&
    (run.scan.results == data.expected) &&
    (run.scan.pairs.eventCount == data.expectedEventCount) &&
    (run.scan.pairs.previousEvent == data.expectedPreviousEvent) &&
    (run.scan.pairs.lastEvent == data.expectedLastEvent)

end Gap6.Chunked
