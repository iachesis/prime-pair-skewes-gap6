import Gap6.Chunked.ChunkPairSummary

namespace Gap6.Chunked

open Gap6

set_option maxHeartbeats 10000000
set_option maxRecDepth 1000000

/-! Exact finite-set cardinality and last-two meaning of the owned event list. -/

def ownedPairFinset (data : ChunkData) : Finset ℕ :=
  (Finset.Ico data.ownedLo data.ownedHi).filter (Pair 6)

theorem completeOwnedPairEvents_toFinset
    {data : ChunkData} {events : List ℕ}
    (hcomplete : CompleteOwnedPairEvents data events) :
    events.toFinset = ownedPairFinset data := by
  apply Finset.ext
  intro q
  simp only [List.mem_toFinset, ownedPairFinset, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · intro hq
    exact ⟨⟨(hcomplete.1 q hq).1, (hcomplete.1 q hq).2.1⟩,
      (hcomplete.1 q hq).2.2⟩
  · rintro ⟨⟨hqlo, hqhi⟩, hpair⟩
    exact hcomplete.2.1 q hqlo hqhi hpair

theorem ownedPairFinset_card (data : ChunkData)
    (hlohi : data.ownedLo ≤ data.ownedHi) :
    (ownedPairFinset data).card =
      pairCountLT 6 data.ownedHi - pairCountLT 6 data.ownedLo := by
  let lower := (Finset.range data.ownedLo).filter (Pair 6)
  let upper := (Finset.range data.ownedHi).filter (Pair 6)
  have hsubset : lower ⊆ upper := by
    intro q hq
    simp only [lower, upper, Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact ⟨lt_of_lt_of_le hq.1 hlohi, hq.2⟩
  have hsdiff : upper \ lower = ownedPairFinset data := by
    apply Finset.ext
    intro q
    simp only [upper, lower, ownedPairFinset, Finset.mem_sdiff,
      Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hqhi, hpair⟩, hnot⟩
      have hqlo : data.ownedLo ≤ q := by
        by_contra h
        exact hnot ⟨Nat.lt_of_not_ge h, hpair⟩
      exact ⟨⟨hqlo, hqhi⟩, hpair⟩
    · rintro ⟨⟨hqlo, hqhi⟩, hpair⟩
      exact ⟨⟨hqhi, hpair⟩, by
        intro hlow
        exact (Nat.not_lt_of_ge hqlo) hlow.1⟩
  calc
    (ownedPairFinset data).card = (upper \ lower).card := by rw [hsdiff]
    _ = upper.card - lower.card := Finset.card_sdiff_of_subset hsubset
    _ = pairCountLT 6 data.ownedHi - pairCountLT 6 data.ownedLo := rfl

theorem completeOwnedPairEvents_length
    {data : ChunkData} {events : List ℕ}
    (hlohi : data.ownedLo ≤ data.ownedHi)
    (hcomplete : CompleteOwnedPairEvents data events) :
    events.length = pairCountLT 6 data.ownedHi - pairCountLT 6 data.ownedLo := by
  rw [← List.toFinset_card_of_nodup hcomplete.2.2.nodup,
    completeOwnedPairEvents_toFinset hcomplete, ownedPairFinset_card data hlohi]

def ExactLastTwoSummary (events : List ℕ) (summary : EventSummary) : Prop :=
  (events = [] → summary.previous = none ∧ summary.last = none) ∧
  (∀ event, events = [event] →
    summary.previous = none ∧ summary.last = some event) ∧
  (∀ initial previous last, events = initial ++ [previous, last] →
    summary.previous = some previous ∧ summary.last = some last)

theorem pairEventSummary_exactLastTwo (events : List ℕ) :
    ExactLastTwoSummary events (pairEventSummary events) := by
  constructor
  · intro hempty
    subst events
    simp [pairEventSummary, emptyEventSummary, consumeEvents]
  constructor
  · intro event hsingle
    subst events
    simp [pairEventSummary, emptyEventSummary, consumeEvents, pushEventSummary]
  · intro initial previous last hmany
    subst events
    unfold pairEventSummary
    rw [← consumeEvents_append]
    simp [consumeEvents, pushEventSummary]

end Gap6.Chunked
