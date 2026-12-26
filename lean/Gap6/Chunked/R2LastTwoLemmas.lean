import Gap6.Chunked.R2CountLemmas

namespace Gap6.Chunked

open Gap6

/-! Invert the last-two summary without evaluating an event list. -/

theorem exactLastTwoSummary_inverse {events : List ℕ} {summary : EventSummary}
    (h : ExactLastTwoSummary events summary) {previous last : ℕ}
    (hp : summary.previous = some previous) (hl : summary.last = some last) :
    ∃ initial, events = initial ++ [previous, last] := by
  cases events using List.reverseRecOn with
  | nil =>
    have hn := (h.1 rfl).1
    rw [hp] at hn
    contradiction
  | append_singleton xs x =>
    cases xs using List.reverseRecOn with
    | nil =>
      have hn := (h.2.1 x rfl).1
      rw [hp] at hn
      contradiction
    | append_singleton initial y =>
      have he : (initial ++ [y]) ++ [x] = initial ++ [y, x] := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hs := h.2.2 initial y x he
      have hy : y = previous := Option.some.inj (hs.1.symm.trans hp)
      have hx : x = last := Option.some.inj (hs.2.symm.trans hl)
      exact ⟨initial, by simpa only [hy, hx] using he⟩

theorem checked_last_two {data : ChunkData} (h : CheckedChunkRunSemantic data)
    {previous last : ℕ}
    (hp : data.expectedPreviousEvent = some previous)
    (hl : data.expectedLastEvent = some last) :
    Pair 6 previous ∧ Pair 6 last ∧ previous < last ∧
      ∀ p, previous < p → p < last → ¬ Pair 6 p := by
  obtain ⟨events, hs⟩ := h.semantic
  have hp' := hs.pairSummary.2.1.symm.trans (h.previousEvent_eq_expected.trans hp)
  have hl' := hs.pairSummary.2.2.symm.trans (h.lastEvent_eq_expected.trans hl)
  obtain ⟨initial, he⟩ := exactLastTwoSummary_inverse hs.exactLastTwo hp' hl'
  have hpmem : previous ∈ events := by rw [he]; simp
  have hlmem : last ∈ events := by rw [he]; simp
  have hprev := hs.completeOwnedEvents.1 previous hpmem
  have hlast := hs.completeOwnedEvents.1 last hlmem
  have hord : List.Pairwise (· < ·) (initial ++ [previous, last]) :=
    he ▸ hs.completeOwnedEvents.2.2
  have hpord : previous < last := by
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hord).2.1).1 last (by simp)
  refine ⟨hprev.2.2, hlast.2.2, hpord, ?_⟩
  intro p hpbetween hlbetween hpair
  have hmem := hs.completeOwnedEvents.2.1 p
    (le_trans hprev.1 (Nat.le_of_lt hpbetween))
    (lt_trans hlbetween hlast.2.1) hpair
  rw [he] at hmem
  rcases List.mem_append.mp hmem with hbefore | htail
  · have hlt := (List.pairwise_append.mp hord).2.2 p hbefore previous (by simp)
    exact (Nat.not_lt_of_ge (Nat.le_of_lt hpbetween)) hlt
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at htail
    rcases htail with rfl | rfl <;> omega

#print axioms checked_last_two

end Gap6.Chunked
