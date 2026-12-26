import Gap6.Chunked.ChunkLeafRows

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Direct-singleton and analytic exact-maximum consequences of semantic rows. -/

theorem directLeafEvents_empty_or_singleton
    {node : BlockNode} {declared : ℕ} {events : List ℕ}
    (hmode : node.mode = some (LeafMode.direct declared))
    (hmodeSpec : LeafModeSpec node)
    (hevents : LeafEventsFor node events) :
    events = [] ∨ events = [declared] := by
  have hshape : node.hi = node.lo + 1 ∧ declared = node.lo := by
    simpa [LeafModeSpec, hmode] using hmodeSpec
  cases events with
  | nil => exact Or.inl rfl
  | cons event events =>
      have heventData := hevents.1 event (by simp)
      have hevent : event = declared := by omega
      subst event
      have htail : events = [] := by
        cases events with
        | nil => rfl
        | cons next rest =>
            have hnextData := hevents.1 next (by simp)
            have hnext : next = declared := by omega
            have hordered : declared < next :=
              (List.pairwise_cons.mp hevents.2.2).1 next (by simp)
            omega
      exact Or.inr (by simp [htail])

theorem directLeafEvents_singleton_iff_pair
    {node : BlockNode} {declared : ℕ} {events : List ℕ}
    (hmode : node.mode = some (LeafMode.direct declared))
    (hmodeSpec : LeafModeSpec node)
    (hevents : LeafEventsFor node events) :
    events = [declared] ↔ Pair 6 declared := by
  have hshape : node.hi = node.lo + 1 ∧ declared = node.lo := by
    simpa [LeafModeSpec, hmode] using hmodeSpec
  constructor
  · intro hsingle
    exact (hevents.1 declared (by simp [hsingle])).2.2
  · intro hpair
    have hmem : declared ∈ events := by
      apply hevents.2.1 declared <;> omega
    rcases directLeafEvents_empty_or_singleton hmode hmodeSpec hevents with
      hempty | hsingle
    · simp [hempty] at hmem
    · exact hsingle

theorem directLeafResult_count_one_iff_pair
    {node : BlockNode} {declared slope prefixBefore : ℕ}
    {events : List ℕ} {result : PrefixLeafResult}
    (hmode : node.mode = some (LeafMode.direct declared))
    (hmodeSpec : LeafModeSpec node)
    (hresult : LeafResultSemantic node slope prefixBefore events result) :
    result.eventCount = 1 ↔ Pair 6 declared := by
  rw [leafResultSemantic_eventCount hresult]
  have hcases := directLeafEvents_empty_or_singleton hmode hmodeSpec hresult.1
  have hiff := directLeafEvents_singleton_iff_pair hmode hmodeSpec hresult.1
  constructor
  · intro hlength
    rcases hcases with hempty | hsingle
    · simp [hempty] at hlength
    · exact hiff.mp hsingle
  · intro hpair
    rw [hiff.mpr hpair]
    rfl

theorem directLeafResult_exact_fields_of_count_one
    {node : BlockNode} {declared slope prefixBefore : ℕ}
    {events : List ℕ} {result : PrefixLeafResult}
    (hmode : node.mode = some (LeafMode.direct declared))
    (hmodeSpec : LeafModeSpec node)
    (hresult : LeafResultSemantic node slope prefixBefore events result)
    (hcount : result.eventCount = 1) :
    Pair 6 declared ∧ result.firstEvent = some declared ∧
      result.lastEvent = some declared := by
  have hpair := (directLeafResult_count_one_iff_pair hmode hmodeSpec hresult).mp hcount
  have hevents := (directLeafEvents_singleton_iff_pair hmode hmodeSpec hresult.1).mpr hpair
  rw [hresult.2, hevents]
  simp [leafResultFromEvents, leafEventStep, emptyLeafResult, hmode]
  exact hpair

theorem analyticLeafResult_exactEmax
    {node : BlockNode} {slope prefixBefore : ℕ}
    {events : List ℕ} {result : PrefixLeafResult}
    (hanalytic : node.mode = some LeafMode.analytic)
    (hresult : LeafResultSemantic node slope prefixBefore events result) :
    let values := oneBasedEnvelopeValues slope node.lo events
    result.emax = envelopeMaximum values ∧ ExactListMaximum values result.emax := by
  rw [hresult.2]
  exact leafResultFromEvents_analytic_exactEmax node slope prefixBefore events hanalytic

end Gap6.Chunked
