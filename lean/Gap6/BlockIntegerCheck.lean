import Gap6.Chunked.R2LeafCoverage

namespace Gap6.Chunked

open Gap6

/-- The structural traversal identifies each leaf by its array
index. This is the bridge from an analytic row's `nodeId` to the canonical
expected-result row used by the finite check. -/
theorem leavesStructure_id_from (data : ChunkData) (i cursor a : ℕ)
    (hs : LeavesStructureFrom data i cursor a) {k : ℕ}
    (hik : i ≤ k) (hk : k < data.leaves.size) :
    data.leaves[k]!.id = k := by
  have hi : i < data.leaves.size := lt_of_le_of_lt hik hk
  rw [LeavesStructureFrom, dif_pos hi] at hs
  by_cases hki : k = i
  · subst k
    exact hs.1
  · exact leavesStructure_id_from data (i + 1) data.leaves[i]!.hi
      (nextAnalyticIndex data.leaves[i]! a) hs.2.2.2.2.2
      (by omega) hk
termination_by data.leaves.size - i
decreasing_by omega

theorem checked_leaf_id {data : ChunkData} (h : CheckedChunkRunSemantic data)
    (k : Fin data.leaves.size) : data.leaves[k.val]!.id = k.val := by
  obtain ⟨_, hs⟩ := h.semantic
  exact leavesStructure_id_from data 0 data.ownedLo 0 hs.structureSpec.leaves
    (Nat.zero_le _) k.isLt

/-! A finite integer-only check on the canonical arrays.  The row's
`nodeId` points at its existing leaf and expected result; no certificate
partition or numerical H computation is introduced here. -/

def analyticEnvelopeNegativeAt (data : ChunkData) (offset a : ℕ) : Bool :=
  if ha : a < data.analytic.size then
    let analytic := data.analytic[a]
    let k := analytic.nodeId
    if hk : k < data.leaves.size then
      if he : k < data.expected.size then
        let node := data.leaves[k]
        let row := data.expected[k]
        decide (node.mode = some LeafMode.analytic ∧
          analytic.lo = node.lo ∧ analytic.hi = node.hi ∧
          row.lo = node.lo ∧ row.hi = node.hi) &&
          match row.emax with
          | none => true
          | some e => decide
              ((envelopeScale : ℤ) * ((offset + row.prefixBefore : ℕ) : ℤ) -
                (analytic.L : ℤ) + e < 0)
      else false
    else false
  else false

/-- The checker result for one canonical analytic row implies precisely its
integer-envelope inequality when the Emax is populated. -/
theorem analyticEnvelopeNegativeAt_sound {data : ChunkData} {offset a k : ℕ}
    {row : PrefixLeafResult} {e : ℤ}
    (hcheck : analyticEnvelopeNegativeAt data offset a = true)
    (ha : a < data.analytic.size)
    (hk : k < data.leaves.size)
    (hindex : data.analytic[a]!.nodeId = k)
    (hlookup : data.expected.toList[k]? = some row)
    (hem : row.emax = some e) :
    (envelopeScale : ℤ) * ((offset + row.prefixBefore : ℕ) : ℤ) -
      (data.analytic[a]!.L : ℤ) + e < 0 := by
  obtain ⟨he, hrow⟩ := List.getElem?_eq_some_iff.mp hlookup
  have heArray : k < data.expected.size := by
    simpa only [Array.length_toList] using he
  have hrowArray : row = data.expected[k] := by
    calc
      row = data.expected.toList[k] := hrow.symm
      _ = data.expected[k] := Array.getElem_toList he
  subst row
  have hindex' : data.analytic[a].nodeId = k := by
    simpa only [getElem!_pos data.analytic a ha] using hindex
  have hemArray : data.expected[k].emax = some e := by
    simpa only [Array.getElem_toList he] using hem
  have hcheck' := hcheck
  dsimp only [analyticEnvelopeNegativeAt] at hcheck'
  simp only [dif_pos ha, hindex', dif_pos hk, dif_pos heArray,
    hemArray, Bool.and_eq_true, decide_eq_true_eq] at hcheck'
  simpa only [Array.getElem_toList he, getElem!_pos data.analytic a ha] using hcheck'.2

end Gap6.Chunked
