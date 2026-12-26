import Gap6.Chunked.ChunkGoldenFacts

namespace Gap6.Chunked

open Gap6

/-! Ordinary scalar consequences. No generated data or native theorem imports. -/

theorem pairCountLT_mono {a b : ℕ} (hab : a ≤ b) :
    pairCountLT 6 a ≤ pairCountLT 6 b := by
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
  exact ⟨lt_of_lt_of_le hp.1 hab, hp.2⟩

theorem checked_event_count {data : ChunkData}
    (h : CheckedChunkRunSemantic data) {events : List ℕ}
    (hs : ChunkEventRunSemantic data events) :
    events.length = data.expectedEventCount := by
  exact (pairEventSummary_count events).symm.trans
    (hs.pairSummary.1.symm.trans h.eventCount_eq_expected)

theorem checked_count_add {data : ChunkData}
    (h : CheckedChunkRunSemantic data) :
    pairCountLT 6 data.ownedHi =
      pairCountLT 6 data.ownedLo + data.expectedEventCount := by
  obtain ⟨events, hs⟩ := h.semantic
  have hc := (checked_event_count h hs).symm.trans hs.cardinality
  have hm := pairCountLT_mono hs.structureSpec.owned_nonempty.le
  exact (Nat.add_sub_of_le hm).symm.trans (by rw [← hc])

theorem pairCountLT_two : pairCountLT 6 2 = 0 := by
  decide

theorem pairCount_eq_countLT_succ (p : ℕ) :
    pairCount 6 p = pairCountLT 6 (p + 1) := rfl

theorem pairCountLT_succ_of_pair {p : ℕ} (hp : Pair 6 p) :
    pairCountLT 6 (p + 1) = pairCountLT 6 p + 1 := by
  simp only [pairCountLT, Finset.range_add_one, Finset.filter_insert,
    if_pos hp, Finset.card_insert_of_notMem
      (show p ∉ (Finset.range p).filter (Pair 6) by simp)]

#print axioms checked_count_add
#print axioms pairCountLT_succ_of_pair

end Gap6.Chunked
