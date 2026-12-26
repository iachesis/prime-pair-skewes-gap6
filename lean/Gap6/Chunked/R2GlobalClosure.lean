import Gap6.Chunked.R2Coverage
import Gap6.Chunked.R2Boundary
import Gap6.Chunked.R2LeafCoverage

namespace Gap6.Chunked.R2

open Gap6

/-! These counting results use the previously proved finite equalities.
No new native computation occurs here. -/

theorem pairCount_before_candidate : pairCountLT 6 349018493647 = 1416008995 := by
  have hs := pairCountLT_succ_of_pair candidate_pair
  rw [show (349018493647 : ℕ) + 1 = 349018493648 from rfl, boundary21] at hs
  omega

theorem pairCount_at_candidate : pairCount 6 349018493647 = 1416008996 :=
  boundary21

theorem countLT_eq_count_of_no_intermediate {a b : ℕ} (hab : a < b)
    (hgap : ∀ p, a < p → p < b → ¬ Pair 6 p) :
    pairCountLT 6 b = pairCount 6 a := by
  unfold pairCountLT pairCount
  congr 1
  apply Finset.ext
  intro p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hpb, hp⟩
    have hpa : p ≤ a := by
      by_contra hn
      exact hgap p (Nat.lt_of_not_ge hn) hpb hp
    exact ⟨by omega, hp⟩
  · rintro ⟨hpa, hp⟩
    exact ⟨by omega, hp⟩

theorem pairCount_at_predecessor : pairCount 6 349018493563 = 1416008995 := by
  rw [← countLT_eq_count_of_no_intermediate (by decide : 349018493563 < 349018493647)
    no_intermediate_pair]
  exact pairCount_before_candidate

theorem global_leaf (i : Fin 21) (k : ℕ) (hk : k < (chunkData i).leaves.size) :
    ∃ row, (chunkData i).expected.toList[k]? = some row ∧
      GlobalLeafFact (chunkData i) (chunkOffset i) k row :=
  checked_global_leaf (chunk_checked i) (chunk_offset i) k hk

theorem complete_leaf_ownership (p : ℕ) (hp : 2 ≤ p ∧ p < 349018493648) :
    ∃! i : Fin 21, ∃! k : Fin (chunkData i).leaves.size,
      (chunkData i).leaves[k.val]!.lo ≤ p ∧ p < (chunkData i).leaves[k.val]!.hi := by
  obtain ⟨i, hi, hu⟩ := (complete_ownership p).mp hp
  refine ⟨i, checked_leaf_ownership (chunk_checked i) p hi.1 hi.2, ?_⟩
  intro j hj
  obtain ⟨k, hkp, _⟩ := hj
  have hb := checked_leaf_bounds (chunk_checked j) k
  exact hu j ⟨le_trans hb.1 hkp.1, lt_of_lt_of_le hkp.2 hb.2⟩

/-- A reviewable conjunction of the required numerical, event, ownership and
leaf outcomes. Each indexed leaf exposes its direct/analytic meaning through
`globalLeafFact_direct` and `globalLeafFact_analytic`. -/
theorem complete_prefix :
    pairCountLT 6 349018493647 = 1416008995 ∧
    pairCount 6 349018493647 = 1416008996 ∧
    Pair 6 349018493563 ∧ Pair 6 349018493647 ∧
    (∀ p, 349018493563 < p → p < 349018493647 → ¬ Pair 6 p) ∧
    (∀ i : Fin 21, CheckedChunkRunSemantic (chunkData i)) ∧
    (∀ p, (2 ≤ p ∧ p < 349018493648) ↔
      ∃! i : Fin 21, (chunkData i).ownedLo ≤ p ∧ p < (chunkData i).ownedHi) ∧
    (∀ i : Fin 21, ∀ k, k < (chunkData i).leaves.size →
      ∃ row, (chunkData i).expected.toList[k]? = some row ∧
        GlobalLeafFact (chunkData i) (chunkOffset i) k row) :=
  ⟨pairCount_before_candidate, pairCount_at_candidate, preceding_pair, candidate_pair,
    no_intermediate_pair, chunk_checked, complete_ownership, global_leaf⟩

end Gap6.Chunked.R2
