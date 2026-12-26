import Gap6.BlockIntegerCheck

namespace Gap6.Chunked

open Gap6

/-! Finite slices of the canonical analytic array pass exactly the existing
per-row integer-envelope check. Bounds are half-open: `[lo, hi)`. -/

def analyticEnvelopeNegativeSlice (data : ChunkData) (offset lo hi : ℕ) : Bool :=
  if h : lo < hi then
    analyticEnvelopeNegativeAt data offset lo &&
      analyticEnvelopeNegativeSlice data offset (lo + 1) hi
  else
    true
termination_by hi - lo
decreasing_by omega

theorem analyticEnvelopeNegativeSlice_sound
    {data : ChunkData} {offset lo hi a : ℕ}
    (hslice : analyticEnvelopeNegativeSlice data offset lo hi = true)
    (hlo : lo ≤ a) (hhi : a < hi) :
    analyticEnvelopeNegativeAt data offset a = true := by
  by_cases hlt : lo < hi
  · have hparts :
        analyticEnvelopeNegativeAt data offset lo = true ∧
          analyticEnvelopeNegativeSlice data offset (lo + 1) hi = true := by
      rw [analyticEnvelopeNegativeSlice, dif_pos hlt] at hslice
      simpa only [Bool.and_eq_true] using hslice
    by_cases hfirst : lo = a
    · simpa [hfirst] using hparts.1
    · exact analyticEnvelopeNegativeSlice_sound hparts.2 (by omega) hhi
  · exact False.elim (hlt (lt_of_le_of_lt hlo hhi))
termination_by hi - lo
decreasing_by omega

/-! The structural run check makes the expected row index a valid leaf index.
This lets `checked_leaf_id` connect the analytic row's `nodeId` to that exact
array index without asking each caller to prove the bound separately. -/

private theorem expectedRowsStructureFrom_leaf_bound
    (data : ChunkData) (i cursor total k : ℕ)
    (hstructure : ExpectedRowsStructureFrom data i cursor total)
    (hik : i ≤ k) (hk : k < data.expected.size) :
    k < data.leaves.size := by
  have hi : i < data.expected.size := lt_of_le_of_lt hik hk
  rw [ExpectedRowsStructureFrom, dif_pos hi] at hstructure
  by_cases hleaves : i < data.leaves.size
  · rw [dif_pos hleaves] at hstructure
    by_cases hki : k = i
    · omega
    · exact expectedRowsStructureFrom_leaf_bound data (i + 1) _ _ k
        hstructure.2.2.2.2 (by omega) hk
  · rw [dif_neg hleaves] at hstructure
    contradiction
termination_by data.expected.size - i
decreasing_by omega

/-- A successful integer gate on a canonical analytic row yields its exact
strict negativity for the expected row attached to the semantically checked
global leaf. The leaf ID comes from the structural semantics, while
the prefix is the one carried by `GlobalLeafFact`. -/
theorem analyticEnvelopeNegativeAt_global_leaf_sound
    {data : ChunkData} {offset a k : ℕ}
    {row : PrefixLeafResult} {E : ℤ}
    (hcheck : analyticEnvelopeNegativeAt data offset a = true)
    (hglobal : GlobalLeafFact data offset k row)
    (hmode : data.leaves[k]!.mode = some LeafMode.analytic)
    (ha : a < data.analytic.size)
    (hspec : AnalyticRowSpec data.leaves[k]! data.analytic[a]!)
    (hchecked : CheckedChunkRunSemantic data)
    (hlookup : data.expected.toList[k]? = some row)
    (hem : row.emax = some E) :
    (envelopeScale : ℤ) * ((offset + row.prefixBefore : ℕ) : ℤ) -
      (data.analytic[a]!.L : ℤ) + E < 0 := by
  have _hanalyticRows := globalLeafFact_analytic hglobal hmode
  have hglobalCount := (globalLeafFact_count hglobal).1
  obtain ⟨he, _⟩ := List.getElem?_eq_some_iff.mp hlookup
  have heArray : k < data.expected.size := by
    simpa only [Array.length_toList] using he
  obtain ⟨events, run⟩ := hchecked.semantic
  have hk : k < data.leaves.size :=
    expectedRowsStructureFrom_leaf_bound data 0 data.ownedLo 0 k
      run.structureSpec.expected (Nat.zero_le _) heArray
  have hindex : data.analytic[a]!.nodeId = k := by
    calc
      data.analytic[a]!.nodeId = data.leaves[k]!.id := hspec.1
      _ = k := checked_leaf_id hchecked ⟨k, hk⟩
  have hnegative := analyticEnvelopeNegativeAt_sound hcheck ha hk hindex hlookup hem
  have hnegativeAtGlobalCount :
      (envelopeScale : ℤ) * ((pairCountLT 6 row.lo : ℕ) : ℤ) -
        (data.analytic[a]!.L : ℤ) + E < 0 := by
    simpa only [← hglobalCount] using hnegative
  simpa only [hglobalCount] using hnegativeAtGlobalCount

end Gap6.Chunked
