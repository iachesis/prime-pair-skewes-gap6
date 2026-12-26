import Gap6.BlockIntegerCheck
import Gap6.Chunked.R2Data

namespace Gap6.Chunked

open Gap6

/-! One closed ordinary Boolean traverses the canonical 21 chunk records and
each record's analytic rows, invoking the existing per-row integer checker. -/

def analyticEnvelopeNegativeM4Check : Bool :=
  (List.finRange 21).all fun i =>
    (List.range (R2.chunkData i).analytic.size).all fun a =>
      analyticEnvelopeNegativeAt (R2.chunkData i) (R2.chunkOffset i) a

theorem analyticEnvelopeNegativeM4Check_sound
    (hcheck : analyticEnvelopeNegativeM4Check = true) :
    ∀ (i : Fin 21) (a : ℕ),
      a < (R2.chunkData i).analytic.size →
        analyticEnvelopeNegativeAt (R2.chunkData i) (R2.chunkOffset i) a = true := by
  intro i a ha
  unfold analyticEnvelopeNegativeM4Check at hcheck
  have hi := (List.all_eq_true.mp hcheck) i (by simp)
  have ha' := (List.all_eq_true.mp hi) a (by simp [ha])
  exact ha'

set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem analyticEnvelopeNegativeM4Check_checked :
    analyticEnvelopeNegativeM4Check = true := by
  native_decide

#print axioms analyticEnvelopeNegativeM4Check_checked

end Gap6.Chunked
