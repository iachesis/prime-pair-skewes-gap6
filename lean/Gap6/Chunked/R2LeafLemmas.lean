import Gap6.Chunked.R2CountLemmas

namespace Gap6.Chunked

open Gap6

/-! An indexed interface to every checked leaf, with a mathematical global
prefixBefore. Lists here are specification witnesses and are never evaluated. -/

def GlobalLeafFact (data : ChunkData) (offset index : ℕ)
    (row : PrefixLeafResult) : Prop :=
  ∃ analyticIndex events,
    data.leaves[index]!.lo < data.leaves[index]!.hi ∧
    LeafModeSpec data.leaves[index]! ∧
    AnalyticSlotSpec data data.leaves[index]! analyticIndex ∧
    LeafResultSemantic data.leaves[index]!
      (referenceLeafSlope data data.leaves[index]! analyticIndex)
      row.prefixBefore events row ∧
    pairCountLT 6 data.leaves[index]!.lo = offset + row.prefixBefore

theorem leaf_count_add {node : BlockNode} {events : List ℕ}
    (hlohi : node.lo ≤ node.hi) (he : LeafEventsFor node events) :
    pairCountLT 6 node.hi = pairCountLT 6 node.lo + events.length := by
  let d : ChunkData := { (default : ChunkData) with ownedLo := node.lo, ownedHi := node.hi }
  have hc := completeOwnedPairEvents_length (data := d) hlohi he
  have hm := pairCountLT_mono hlohi
  exact (Nat.add_sub_of_le hm).symm.trans (by rw [← hc])

theorem global_leaf_lookup_from
    (data : ChunkData) (offset : ℕ) (events : List ℕ)
    (i cursor analyticIndex prefixBefore : ℕ) (rows : List PrefixLeafResult)
    (hstructure : LeavesStructureFrom data i cursor analyticIndex)
    (hremaining : RemainingOwnedPairEvents data cursor events)
    (hrows : LeafRowsSemanticFrom data events i cursor analyticIndex prefixBefore rows)
    (hprefix : pairCountLT 6 cursor = offset + prefixBefore)
    {k : ℕ} (hik : i ≤ k) (hk : k < data.leaves.size) :
    ∃ row, rows[k - i]? = some row ∧ GlobalLeafFact data offset k row := by
  have hi : i < data.leaves.size := lt_of_le_of_lt hik hk
  rw [LeavesStructureFrom, dif_pos hi] at hstructure
  rw [LeafRowsSemanticFrom, dif_pos hi] at hrows
  obtain ⟨row, tail, rfl, hrow, htail⟩ := hrows
  have hshape := leafResultSemantic_shape hrow
  by_cases hki : k = i
  · subst k
    refine ⟨row, by simp, analyticIndex, eventsBelow data.leaves[i]!.hi events,
      hstructure.2.2.1, hstructure.2.2.2.1, hstructure.2.2.2.2.1, ?_, ?_⟩
    · simpa only [hshape.2.2] using hrow
    · rw [hstructure.2.1, hshape.2.2]
      exact hprefix
  · have hupper := leavesStructureFrom_cursor_le_ownedHi data (i + 1)
      data.leaves[i]!.hi (nextAnalyticIndex data.leaves[i]! analyticIndex)
      hstructure.2.2.2.2.2
    have hsplit := remainingOwnedPairEvents_split data data.leaves[i]! cursor events
      hstructure.2.1 hstructure.2.2.1 hupper hremaining
    have hadd := leaf_count_add hstructure.2.2.1.le hrow.1
    have hnext : pairCountLT 6 data.leaves[i]!.hi =
        offset + (prefixBefore + (eventsBelow data.leaves[i]!.hi events).length) := by
      rw [hadd, hstructure.2.1, hprefix, Nat.add_assoc]
    obtain ⟨found, hfound, hfact⟩ := global_leaf_lookup_from data offset
      (eventsAtLeast data.leaves[i]!.hi events) (i + 1) data.leaves[i]!.hi
      (nextAnalyticIndex data.leaves[i]! analyticIndex)
      (prefixBefore + (eventsBelow data.leaves[i]!.hi events).length) tail
      hstructure.2.2.2.2.2 hsplit.2.2 htail hnext (by omega) hk
    refine ⟨found, ?_, hfact⟩
    have hdiff : k - i = (k - (i + 1)) + 1 := by omega
    simpa only [hdiff, List.getElem?_cons_succ] using hfound
termination_by data.leaves.size - i
decreasing_by omega

theorem checked_global_leaf {data : ChunkData} (h : CheckedChunkRunSemantic data)
    {offset : ℕ} (hoffset : pairCountLT 6 data.ownedLo = offset)
    (k : ℕ) (hk : k < data.leaves.size) :
    ∃ row, data.expected.toList[k]? = some row ∧ GlobalLeafFact data offset k row := by
  obtain ⟨events, hs⟩ := h.semantic
  have hr := hs.leafResults.row_semantics
  rw [h.results_eq_expected] at hr
  simpa only [Nat.sub_zero] using global_leaf_lookup_from data offset events
    0 data.ownedLo 0 0 data.expected.toList hs.structureSpec.leaves
    hs.completeOwnedEvents hr (by simpa only [Nat.add_zero] using hoffset)
    (Nat.zero_le k) hk

theorem globalLeafFact_count {data : ChunkData} {offset k : ℕ}
    {row : PrefixLeafResult} (h : GlobalLeafFact data offset k row) :
    pairCountLT 6 row.lo = offset + row.prefixBefore ∧
      pairCountLT 6 row.hi = offset + row.prefixBefore + row.eventCount := by
  obtain ⟨a, events, hnonempty, hm, ha, hr, hp⟩ := h
  have hshape := leafResultSemantic_shape hr
  have hcount := leafResultSemantic_eventCount hr
  rw [hshape.1, hshape.2.1, hcount]
  exact ⟨hp, (leaf_count_add hnonempty.le hr.1).trans (by rw [hp])⟩

theorem globalLeafFact_direct {data : ChunkData} {offset k p : ℕ}
    {row : PrefixLeafResult} (h : GlobalLeafFact data offset k row)
    (hd : data.leaves[k]!.mode = some (LeafMode.direct p)) :
    (row.eventCount = 1 ↔ Pair 6 p) ∧
    (row.eventCount = 1 → row.firstEvent = some p ∧ row.lastEvent = some p) := by
  obtain ⟨a, events, _, hm, _, hr, _⟩ := h
  refine ⟨directLeafResult_count_one_iff_pair hd hm hr, ?_⟩
  intro hc
  exact (directLeafResult_exact_fields_of_count_one hd hm hr hc).2

theorem globalLeafFact_analytic {data : ChunkData} {offset k : ℕ}
    {row : PrefixLeafResult} (h : GlobalLeafFact data offset k row)
    (ha : data.leaves[k]!.mode = some LeafMode.analytic) :
    ∃ a events, a < data.analytic.size ∧
      AnalyticRowSpec data.leaves[k]! data.analytic[a]! ∧
      LeafEventsFor data.leaves[k]! events ∧ row.eventCount = events.length ∧
      row.emax = envelopeMaximum
        (oneBasedEnvelopeValues data.analytic[a]!.M data.leaves[k]!.lo events) ∧
      ExactListMaximum
        (oneBasedEnvelopeValues data.analytic[a]!.M data.leaves[k]!.lo events) row.emax := by
  obtain ⟨a, events, _, _, hslot, hr, _⟩ := h
  have hm : a < data.analytic.size ∧
      AnalyticRowSpec data.leaves[k]! data.analytic[a]! := by
    simpa only [AnalyticSlotSpec, ha] using hslot
  have hx := analyticLeafResult_exactEmax ha hr
  refine ⟨a, events, hm.1, hm.2, hr.1, leafResultSemantic_eventCount hr, ?_⟩
  simpa only [referenceLeafSlope, ha] using hx

#print axioms checked_global_leaf
#print axioms globalLeafFact_count
#print axioms globalLeafFact_direct
#print axioms globalLeafFact_analytic

end Gap6.Chunked
