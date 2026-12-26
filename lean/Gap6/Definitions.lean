import Gap6.Execution.Types
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime

namespace Gap6

/-! The semantic objects in this file are the only source of mathematical
    truth for the prefix checker.  Generated certificate values
    are deliberately kept in separate data-only modules. -/

/-- A fixed-gap prime pair, indexed by its lower member. -/
def Pair (h p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (p + h)

instance (h p : ℕ) : Decidable (Pair h p) := by
  unfold Pair
  infer_instance

/-- Inclusive lower-member count. -/
def pairCount (h n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter fun p => Pair h p).card

/-- Half-open lower-member count used by block ownership. -/
def pairCountLT (h a : ℕ) : ℕ :=
  ((Finset.range a).filter fun p => Pair h p).card

def auditBlockWidth : ℕ := 2 ^ 24

structure DirectEventData where
  p : ℕ
  deriving DecidableEq, Repr

structure RefinementStep where
  parentLo : ℕ
  parentHi : ℕ
  leftLo : ℕ
  leftHi : ℕ
  rightLo : ℕ
  rightHi : ℕ
  deriving DecidableEq, Repr, Inhabited

structure PrefixResult where
  leaves : Array PrefixLeafResult
  prefixBeforeCandidate : ℕ
  candidateCount : ℕ
  previousEvent : ℕ
  candidateEvent : ℕ
  deriving DecidableEq, Repr

structure BlockData where
  roots : Array BlockNode
  leaves : Array BlockNode
  analytic : Array AnalyticLeafData
  direct : Array DirectEventData
  refinements : Array RefinementStep
  deriving DecidableEq, Repr

end Gap6
