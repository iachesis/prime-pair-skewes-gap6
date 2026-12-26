import Gap6.C6Tail
import Gap6.C6FiniteProduct

namespace Gap6

/-- Adjacent finite residual prime ranges multiply exactly. -/
theorem residualRangeProduct_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    residualRangeProduct a c =
      residualRangeProduct a b * residualRangeProduct b c := by
  classical
  unfold residualRangeProduct
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc]
  rw [Finset.filter_union]
  have hd : Disjoint
      ((Finset.Ico a b).filter (fun p => p.Prime ∧ 2 < p))
      ((Finset.Ico b c).filter (fun p => p.Prime ∧ 2 < p)) :=
    (Finset.Ico_disjoint_Ico_consecutive a b c).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  exact Finset.prod_union hd

/-- The inclusive natural prefix is the filtered odd-prime range used by the checker. -/
theorem residualPrefixProduct_eq_range (N : ℕ) :
    residualPrefixProduct N = residualRangeProduct 0 (N + 1) := by
  classical
  unfold residualPrefixProduct residualRangeProduct
  rw [Nat.Ico_zero_eq_range]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p hp
  by_cases hactive : p.Prime ∧ 2 < p
  · simp [hactive]
  · simp [hactive, residualFactor, residualCorrection]

end Gap6
