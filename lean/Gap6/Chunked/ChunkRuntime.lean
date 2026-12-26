import Gap6.PairSieve
import Gap6.Chunked.ChunkData
import Gap6.Execution.ChunkRuntime

namespace Gap6.Chunked

open Gap6

/-! Entry point for the shared enumeration algorithm. -/

def initialChunkStrikeState (lo : Nat) : StrikeState :=
  seekStrikeStateAt lo (initialStrikeState ())

def runChunk (data : ChunkData) : ChunkRun :=
  runSegments data data.ownedLo data.scanHi
    (initialChunkStrikeState data.ownedLo) (initialScanState data) 0

end Gap6.Chunked
