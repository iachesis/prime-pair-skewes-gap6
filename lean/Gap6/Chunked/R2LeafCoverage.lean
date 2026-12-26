import Gap6.Chunked.R2LeafLemmas

namespace Gap6.Chunked

open Gap6

theorem leavesStructure_lower_bound (data : ChunkData) (i cursor a : ℕ)
    (hs : LeavesStructureFrom data i cursor a)
    {k : ℕ} (hik : i ≤ k) (hk : k < data.leaves.size) :
    cursor ≤ data.leaves[k]!.lo := by
  have hi : i < data.leaves.size := lt_of_le_of_lt hik hk
  rw [LeavesStructureFrom, dif_pos hi] at hs
  by_cases hki : k = i
  · subst k
    exact hs.2.1.symm.le
  · have ht := leavesStructure_lower_bound data (i + 1) data.leaves[i]!.hi
      (nextAnalyticIndex data.leaves[i]! a) hs.2.2.2.2.2 (by omega) hk
    exact le_trans (by rw [← hs.2.1]; exact hs.2.2.1.le) ht
termination_by data.leaves.size - i
decreasing_by omega

theorem leavesStructure_owner_from (data : ChunkData) (i cursor a p : ℕ)
    (hs : LeavesStructureFrom data i cursor a)
    (hp : cursor ≤ p) (hhi : p < data.ownedHi) :
    ∃ k, i ≤ k ∧ k < data.leaves.size ∧
      (data.leaves[k]!.lo ≤ p ∧ p < data.leaves[k]!.hi) ∧
      ∀ j, i ≤ j → j < data.leaves.size →
        (data.leaves[j]!.lo ≤ p ∧ p < data.leaves[j]!.hi) → j = k := by
  by_cases hi : i < data.leaves.size
  · rw [LeavesStructureFrom, dif_pos hi] at hs
    by_cases hpcur : p < data.leaves[i]!.hi
    · refine ⟨i, le_rfl, hi, ⟨by rw [hs.2.1]; exact hp, hpcur⟩, ?_⟩
      intro j hij hj hjp
      by_cases hji : j = i
      · exact hji
      · have hlow := leavesStructure_lower_bound data (i + 1) data.leaves[i]!.hi
          (nextAnalyticIndex data.leaves[i]! a) hs.2.2.2.2.2 (by omega) hj
        omega
    · obtain ⟨k, hik, hk, hkp, hu⟩ := leavesStructure_owner_from data (i + 1)
        data.leaves[i]!.hi (nextAnalyticIndex data.leaves[i]! a) p
        hs.2.2.2.2.2 (by omega) hhi
      refine ⟨k, by omega, hk, hkp, ?_⟩
      intro j hij hj hjp
      by_cases hji : j = i
      · subst j
        exact False.elim (hpcur hjp.2)
      · exact hu j (by omega) hj hjp
  · rw [LeavesStructureFrom, dif_neg hi] at hs
    omega
termination_by data.leaves.size - i
decreasing_by omega

theorem checked_leaf_ownership {data : ChunkData} (h : CheckedChunkRunSemantic data)
    (p : ℕ) (hlo : data.ownedLo ≤ p) (hhi : p < data.ownedHi) :
    ∃! k : Fin data.leaves.size,
      data.leaves[k.val]!.lo ≤ p ∧ p < data.leaves[k.val]!.hi := by
  obtain ⟨events, hs⟩ := h.semantic
  obtain ⟨k, _, hk, hkp, hu⟩ := leavesStructure_owner_from data 0 data.ownedLo 0 p
    hs.structureSpec.leaves hlo hhi
  refine ⟨⟨k, hk⟩, hkp, ?_⟩
  intro j hj
  apply Fin.ext
  exact hu j.val (Nat.zero_le _) j.isLt hj

theorem leavesStructure_upper_bound (data : ChunkData) (i cursor a : ℕ)
    (hs : LeavesStructureFrom data i cursor a)
    {k : ℕ} (hik : i ≤ k) (hk : k < data.leaves.size) :
    data.leaves[k]!.hi ≤ data.ownedHi := by
  have hi : i < data.leaves.size := lt_of_le_of_lt hik hk
  rw [LeavesStructureFrom, dif_pos hi] at hs
  by_cases hki : k = i
  · subst k
    exact leavesStructureFrom_cursor_le_ownedHi data (i + 1) data.leaves[i]!.hi
      (nextAnalyticIndex data.leaves[i]! a) hs.2.2.2.2.2
  · exact leavesStructure_upper_bound data (i + 1) data.leaves[i]!.hi
      (nextAnalyticIndex data.leaves[i]! a) hs.2.2.2.2.2 (by omega) hk
termination_by data.leaves.size - i
decreasing_by omega

theorem checked_leaf_bounds {data : ChunkData} (h : CheckedChunkRunSemantic data)
    (k : Fin data.leaves.size) :
    data.ownedLo ≤ data.leaves[k.val]!.lo ∧ data.leaves[k.val]!.hi ≤ data.ownedHi := by
  obtain ⟨events, hs⟩ := h.semantic
  exact ⟨leavesStructure_lower_bound data 0 data.ownedLo 0 hs.structureSpec.leaves
    (Nat.zero_le _) k.isLt,
    leavesStructure_upper_bound data 0 data.ownedLo 0 hs.structureSpec.leaves
    (Nat.zero_le _) k.isLt⟩

#print axioms checked_leaf_ownership

end Gap6.Chunked
