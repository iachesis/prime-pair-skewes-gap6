import Gap6.Chunked.R2LeafLemmas

namespace Gap6.Chunked

open Gap6

/-! The rank of an actual event in a leaf is its inclusive fixed-gap pair
count, after adding the global prefix before that leaf. -/

private theorem pairwise_take_event
    {events before after : List ℕ} {p : ℕ}
    (hsplit : events = before ++ p :: after)
    (hordered : List.Pairwise (· < ·) events) :
    List.Pairwise (· < ·) (before ++ [p]) := by
  subst events
  induction before with
  | nil => simp at hordered ⊢
  | cons x xs ih =>
      have hcons : List.Pairwise (· < ·) (x :: (xs ++ p :: after)) := by
        simpa [List.cons_append] using hordered
      rcases List.pairwise_cons.mp hcons with ⟨hhead, htail⟩
      have hprefix := ih htail
      apply List.pairwise_cons.mpr
      refine ⟨?_, hprefix⟩
      intro y hy
      apply hhead y
      rcases List.mem_append.mp hy with hxs | hp
      · exact List.mem_append.mpr (Or.inl hxs)
      · have hpy : y = p := by simpa using hp
        subst y
        simp

/-- At the `j`th one-based event of a leaf, the inclusive global pair count is
the leaf's global prefix plus `j`.  The decomposition witness records the
event's ordinal; exact event membership and ordering come from `LeafEventsFor`.
-/
theorem eventOrdinal_pairCount
    {node : BlockNode} {events before after : List ℕ}
    {p ordinal prefixBefore : ℕ}
    (hevents : LeafEventsFor node events)
    (hlo : node.lo ≤ p) (hhi : p < node.hi)
    (hprefix : pairCountLT 6 node.lo = prefixBefore)
    (hrank : events = before ++ p :: after)
    (hordinal : before.length + 1 = ordinal) :
    pairCount 6 p = prefixBefore + ordinal := by
  have hpPair : Pair 6 p := by
    exact (hevents.1 p (by rw [hrank]; simp)).2.2
  have hbefore_lt : ∀ q, q ∈ before → q < p := by
    intro q hq
    have hqevent : q ∈ events := by rw [hrank]; simp [hq]
    have hpref := pairwise_take_event hrank hevents.2.2
    have hpairwise := List.pairwise_append.mp hpref
    exact (hpairwise.2.2 q hq p (by simp))
  have hafter_gt : ∀ q, q ∈ after → p < q := by
    intro q hq
    have htail : List.Pairwise (· < ·) (p :: after) :=
      (List.pairwise_append.mp (by simpa [hrank] using hevents.2.2)).2.1
    exact (List.pairwise_cons.mp htail).1 q hq
  let prefixEvents : List ℕ := before ++ [p]
  let upto : Finset ℕ := (Finset.range (p + 1)).filter (Pair 6)
  let prior : Finset ℕ := (Finset.range node.lo).filter (Pair 6)
  have hprior_subset : prior ⊆ upto := by
    intro q hq
    simp only [prior, upto, Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact ⟨by omega, hq.2⟩
  have hinterval_eq : upto \ prior = prefixEvents.toFinset := by
    apply Finset.ext
    intro q
    simp only [Finset.mem_sdiff, upto, prior, Finset.mem_filter,
      Finset.mem_range, List.mem_toFinset]
    constructor
    · rintro ⟨⟨hqp, hpair⟩, hqlo⟩
      have hqrange : node.lo ≤ q := by
        by_contra hn
        apply hqlo
        exact ⟨by omega, hpair⟩
      have hqevent : q ∈ events :=
        hevents.2.1 q hqrange (by omega) hpair
      rw [hrank] at hqevent
      simp only [List.mem_append, List.mem_cons] at hqevent
      rcases hqevent with hbefore | hrest
      · simp [prefixEvents, hbefore]
      · rcases hrest with hqeq | hafter
        · simp [prefixEvents, hqeq]
        · have : p < q := hafter_gt q hafter
          omega
    · intro hq
      simp only [prefixEvents, List.mem_append, List.mem_cons,
        List.mem_nil_iff, or_false] at hq
      rcases hq with hbefore | hpeq
      · have hqevent : q ∈ events := by rw [hrank]; simp [hbefore]
        have hqdata := hevents.1 q hqevent
        have hqp : q < p := hbefore_lt q hbefore
        exact ⟨⟨by omega, hqdata.2.2⟩, by omega⟩
      · subst q
        exact ⟨⟨by omega, hpPair⟩, by omega⟩
  have hpref_pairwise : List.Pairwise (· < ·) prefixEvents :=
    pairwise_take_event hrank hevents.2.2
  have hprefix_nodup : prefixEvents.Nodup := hpref_pairwise.nodup
  have hinterval_card : (upto \ prior).card = ordinal := by
    rw [hinterval_eq]
    rw [List.toFinset_card_of_nodup hprefix_nodup]
    simp [prefixEvents, hordinal]
  have hcount_difference : upto.card - prior.card = ordinal := by
    rw [← Finset.card_sdiff_of_subset hprior_subset]
    exact hinterval_card
  have hcount_le : prior.card ≤ upto.card := Finset.card_le_card hprior_subset
  have hsum : prior.card + ordinal = upto.card := by
    have h := Nat.add_sub_of_le hcount_le
    rw [hcount_difference] at h
    exact h
  change upto.card = prefixBefore + ordinal
  rw [← hprefix]
  exact hsum.symm

end Gap6.Chunked
