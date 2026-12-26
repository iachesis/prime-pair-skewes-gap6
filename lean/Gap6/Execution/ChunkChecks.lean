import Gap6.Execution.ChunkRuntime

namespace Gap6.Chunked

open Gap6

def leafModeOK (node : BlockNode) : Bool :=
  match node.mode with
  | some LeafMode.analytic => true
  | some (LeafMode.direct p) =>
      decide (node.hi = node.lo + 1) && decide (p = node.lo)
  | none => false

def analyticRowOK (node : BlockNode) (row : AnalyticLeafData) : Bool :=
  decide (row.nodeId = node.id) && decide (row.lo = node.lo) &&
    decide (row.hi = node.hi) && decide (row.lo < row.hi)

def analyticSlotOK (data : ChunkData) (node : BlockNode) (analyticIndex : Nat) : Bool :=
  match node.mode with
  | some LeafMode.analytic =>
      if hrow : analyticIndex < data.analytic.size then
        analyticRowOK node data.analytic[analyticIndex]!
      else false
  | _ => true

def nextAnalyticIndex (node : BlockNode) (analyticIndex : Nat) : Nat :=
  match node.mode with
  | some LeafMode.analytic => analyticIndex + 1
  | _ => analyticIndex

def leavesOKFrom (data : ChunkData) (i cursor analyticIndex : Nat) : Bool :=
  if h : i < data.leaves.size then
    let node := data.leaves[i]!
    decide (node.id = i) && decide (node.lo = cursor) &&
        decide (node.lo < node.hi) && leafModeOK node &&
        analyticSlotOK data node analyticIndex &&
        leavesOKFrom data (i + 1) node.hi (nextAnalyticIndex node analyticIndex)
  else
    decide (cursor = data.ownedHi) &&
      decide (analyticIndex = data.analytic.size)
termination_by data.leaves.size - i
decreasing_by omega

def leavesOK (data : ChunkData) : Bool :=
  leavesOKFrom data 0 data.ownedLo 0

def expectedRowsOKFrom (data : ChunkData) (i cursor total : Nat) : Bool :=
  if h : i < data.expected.size then
    if hleaves : i < data.leaves.size then
      let row := data.expected[i]'h
      let node := data.leaves[i]'hleaves
      decide (row.lo = node.lo) && decide (row.hi = node.hi) &&
          decide (row.lo = cursor) && decide (row.prefixBefore = total) &&
          expectedRowsOKFrom data (i + 1) row.hi (total + row.eventCount)
    else false
  else
    decide (i = data.expected.size) && decide (i = data.leaves.size) &&
      decide (cursor = data.ownedHi) &&
      decide (total = data.expectedEventCount)
termination_by data.expected.size - i
decreasing_by omega

def expectedRowsOK (data : ChunkData) : Bool :=
  expectedRowsOKFrom data 0 data.ownedLo 0

def chunkContractOK (data : ChunkData) : Bool :=
  decide (data.ownedLo < data.ownedHi) &&
    decide (data.scanHi = data.ownedHi + 6) &&
    decide (data.priorHi ≤ data.ownedHi) &&
    leavesOK data && expectedRowsOK data

end Gap6.Chunked
