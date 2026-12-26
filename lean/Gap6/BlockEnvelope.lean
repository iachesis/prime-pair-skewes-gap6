import Gap6.BlockEventRank

namespace Gap6.Chunked

open Gap6

private theorem envelopeValuesFrom_append_event_mem
    (m a ordinal p : ℕ) (before after : List ℕ) :
    intEnvelope m a (ordinal + before.length) p ∈
      envelopeValuesFrom m a ordinal (before ++ p :: after) := by
  induction before generalizing ordinal with
  | nil => simp [envelopeValuesFrom]
  | cons q before ih =>
      rw [List.cons_append, envelopeValuesFrom]
      simp only [List.mem_cons]
      right
      have hordinal : ordinal + (q :: before).length =
          (ordinal + 1) + before.length := by
        simp only [List.length_cons]
        omega
      rw [hordinal]
      exact ih (ordinal + 1)

/-- The one-based envelope for an event is a member of the leaf
envelope list at its exact event ordinal. -/
theorem intEnvelope_mem_oneBasedEnvelopeValues
    {m a p ordinal : ℕ} {events before after : List ℕ}
    (hrank : events = before ++ p :: after)
    (hordinal : before.length + 1 = ordinal) :
    intEnvelope m a ordinal p ∈ oneBasedEnvelopeValues m a events := by
  have hmem := envelopeValuesFrom_append_event_mem m a 1 p before after
  have hindex : 1 + before.length = ordinal := by omega
  rw [oneBasedEnvelopeValues, hrank]
  simpa [hindex] using hmem

/-- Every exact event envelope is bounded by the exact maximum recorded for
the leaf. -/
theorem intEnvelope_le_of_exactMaximum
    {values : List ℤ} {maximum value : ℤ}
    (hmaximum : ExactListMaximum values (some maximum))
    (hvalue : value ∈ values) :
    value ≤ maximum :=
  (hmaximum.2 maximum rfl).2 value hvalue

/-- Combine the event-rank membership with the exact maximum to bound
the event envelope by the leaf's stored Emax. -/
theorem eventOrdinal_envelope_le_emax
    {m a p ordinal : ℕ} {events before after : List ℕ} {maximum : ℤ}
    (hrank : events = before ++ p :: after)
    (hordinal : before.length + 1 = ordinal)
    (hmaximum : ExactListMaximum (oneBasedEnvelopeValues m a events)
      (some maximum)) :
    intEnvelope m a ordinal p ≤ maximum :=
  intEnvelope_le_of_exactMaximum hmaximum
    (intEnvelope_mem_oneBasedEnvelopeValues hrank hordinal)

end Gap6.Chunked

#print axioms Gap6.Chunked.intEnvelope_mem_oneBasedEnvelopeValues
#print axioms Gap6.Chunked.intEnvelope_le_of_exactMaximum
#print axioms Gap6.Chunked.eventOrdinal_envelope_le_emax
