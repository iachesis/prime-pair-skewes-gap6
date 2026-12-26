import Gap6.Execution.Types

namespace Gap6.Chunked

/-! Data for one independently initialized logical chunk.  The expected array is
    untrusted generated input; the runtime and ordinary semantics give it
    meaning.  `priorHi` excludes the candidate when the final owned interval
    contains it. -/

structure ChunkData where
  id : Nat
  ownedLo : Nat
  ownedHi : Nat
  priorHi : Nat
  scanHi : Nat
  leaves : Array BlockNode
  analytic : Array AnalyticLeafData
  expected : Array PrefixLeafResult
  expectedEventCount : Nat
  expectedPreviousEvent : Option Nat
  expectedLastEvent : Option Nat
  deriving DecidableEq, Repr, Inhabited

end Gap6.Chunked
