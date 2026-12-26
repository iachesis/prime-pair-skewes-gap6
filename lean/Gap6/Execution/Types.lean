import Init

namespace Gap6

/-! Shared runtime data and constants, factored without semantic changes for R1-X. -/

def candidate : Nat := 349018493647
def candidateUpper : Nat := candidate + 6
def prefixLower : Nat := 2
def sieveSpan : Nat := 2 ^ 28
def envelopeScale : Nat := 2 ^ 64
def basePrimeLimit : Nat := 590778

inductive LeafMode
  | analytic
  | direct (p : Nat)
  deriving DecidableEq, Repr

structure BlockNode where
  id : Nat
  parent : Option Nat
  lo : Nat
  hi : Nat
  mode : Option LeafMode
  deriving DecidableEq, Repr, Inhabited

structure AnalyticLeafData where
  nodeId : Nat
  lo : Nat
  hi : Nat
  L : Nat
  M : Nat
  deriving DecidableEq, Repr, Inhabited

structure PrefixLeafResult where
  lo : Nat
  hi : Nat
  prefixBefore : Nat
  eventCount : Nat
  firstEvent : Option Nat
  lastEvent : Option Nat
  emax : Option Int
  deriving DecidableEq, Repr

end Gap6
