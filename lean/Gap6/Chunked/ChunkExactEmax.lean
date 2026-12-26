import Gap6.Chunked.ChunkLeafPartition

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Exact whole-leaf analytic envelope semantics with one-based ordinals. -/

def envelopeValuesFrom (slope lo ordinal : ℕ) : List ℕ → List ℤ
  | [] => []
  | event :: events =>
      intEnvelope slope lo ordinal event ::
        envelopeValuesFrom slope lo (ordinal + 1) events

def oneBasedEnvelopeValues (slope lo : ℕ) (events : List ℕ) : List ℤ :=
  envelopeValuesFrom slope lo 1 events

def envelopeMaximum (values : List ℤ) : Option ℤ :=
  values.foldl maxEnvelope none

def ExactListMaximum (values : List ℤ) (result : Option ℤ) : Prop :=
  (result = none ↔ values = []) ∧
    ∀ maximum, result = some maximum →
      maximum ∈ values ∧ ∀ value, value ∈ values → value ≤ maximum

theorem foldl_maxEnvelope_some (current : ℤ) (values : List ℤ) :
    values.foldl maxEnvelope (some current) =
      some (values.foldl max current) := by
  induction values generalizing current with
  | nil => rfl
  | cons value values ih =>
      simp only [List.foldl, maxEnvelope]
      exact ih (max current value)

theorem foldl_max_upper (current : ℤ) (values : List ℤ) :
    current ≤ values.foldl max current ∧
      ∀ value, value ∈ values → value ≤ values.foldl max current := by
  induction values generalizing current with
  | nil => simp
  | cons value values ih =>
      have htail := ih (max current value)
      constructor
      · exact le_trans (le_max_left current value) htail.1
      · intro candidate hcandidate
        simp only [List.mem_cons] at hcandidate
        rcases hcandidate with hcandidate | hcandidate
        · rw [hcandidate]
          exact le_trans (le_max_right current value) htail.1
        · exact htail.2 candidate hcandidate

theorem foldl_max_attained (current : ℤ) (values : List ℤ) :
    values.foldl max current = current ∨
      ∃ value ∈ values, values.foldl max current = value := by
  induction values generalizing current with
  | nil => exact Or.inl rfl
  | cons value values ih =>
      have htail := ih (max current value)
      rcases htail with hsame | ⟨candidate, hmem, hcand⟩
      · rcases max_choice current value with hmax | hmax
        · exact Or.inl (hsame.trans hmax)
        · exact Or.inr ⟨value, by simp, hsame.trans hmax⟩
      · exact Or.inr ⟨candidate, by simp [hmem], hcand⟩

theorem envelopeMaximum_exact (values : List ℤ) :
    ExactListMaximum values (envelopeMaximum values) := by
  cases values with
  | nil => simp [ExactListMaximum, envelopeMaximum]
  | cons value values =>
      have hoption : envelopeMaximum (value :: values) =
          some (values.foldl max value) := by
        rw [envelopeMaximum]
        simp only [List.foldl, maxEnvelope]
        exact foldl_maxEnvelope_some value values
      rw [ExactListMaximum, hoption]
      constructor
      · simp
      · intro maximum hmaximum
        have hmax : maximum = values.foldl max value := by
          simpa using hmaximum.symm
        subst maximum
        have hupper := foldl_max_upper value values
        have hattained := foldl_max_attained value values
        constructor
        · rcases hattained with hattained | ⟨candidate, hmem, hattained⟩
          · simp [hattained]
          · rw [hattained]
            simp [hmem]
        · intro candidate hcandidate
          simp only [List.mem_cons] at hcandidate
          rcases hcandidate with hcandidate | hcandidate
          · rw [hcandidate]
            exact hupper.1
          · exact hupper.2 candidate hcandidate

theorem pushLeafEvents_analytic_emax
    (node : BlockNode) (slope : ℕ) (state : PrefixLeafResult)
    (events : List ℕ) (hanalytic : node.mode = some LeafMode.analytic) :
    (pushLeafEvents node slope state events).emax =
      (envelopeValuesFrom slope state.lo (state.eventCount + 1) events).foldl
        maxEnvelope state.emax := by
  induction events generalizing state with
  | nil => rfl
  | cons event events ih =>
      simp only [pushLeafEvents, envelopeValuesFrom, List.foldl]
      have htail := ih (leafEventStep node slope state event)
      simpa [leafEventStep, hanalytic, Nat.add_assoc] using htail

theorem leafResultFromEvents_analytic_emax
    (node : BlockNode) (slope prefixBefore : ℕ) (events : List ℕ)
    (hanalytic : node.mode = some LeafMode.analytic) :
    (leafResultFromEvents node slope prefixBefore events).emax =
      envelopeMaximum (oneBasedEnvelopeValues slope node.lo events) := by
  rw [leafResultFromEvents, ← pushLeafEvents_eq_fold]
  simpa [emptyLeafResult, oneBasedEnvelopeValues, envelopeMaximum] using
    pushLeafEvents_analytic_emax node slope (emptyLeafResult node prefixBefore)
      events hanalytic

theorem leafResultFromEvents_analytic_exactEmax
    (node : BlockNode) (slope prefixBefore : ℕ) (events : List ℕ)
    (hanalytic : node.mode = some LeafMode.analytic) :
    let values := oneBasedEnvelopeValues slope node.lo events
    (leafResultFromEvents node slope prefixBefore events).emax =
        envelopeMaximum values ∧
      ExactListMaximum values
        (leafResultFromEvents node slope prefixBefore events).emax := by
  dsimp only
  have heq := leafResultFromEvents_analytic_emax node slope prefixBefore events hanalytic
  exact ⟨heq, heq ▸ envelopeMaximum_exact _⟩

end Gap6.Chunked
