import Gap6.Chunked.ChunkChecks
import Gap6.Execution.ChunkCheckSurface

namespace Gap6.Chunked

def chunkRuntimeStructureOK (data : ChunkData) : Bool :=
  chunkRunStructureOK data (runChunk data)

end Gap6.Chunked
