import Gap6.C6Certificate

namespace Gap6

/-- Checked closed interval for the first generated residual-prime block. -/
theorem c6Block0Fold_eq_generated :
    residualRangeFold 0 1048576 = c6Block0Expected := by
  native_decide

/-- Exact real enclosure for the first block, derived from its checked fold. -/
theorem c6Block0_enclosure :
    (Generated.c6Block0Lo : ℝ) / residualScale ≤ residualRangeProduct 0 1048576 ∧
      residualRangeProduct 0 1048576 ≤ (Generated.c6Block0Hi : ℝ) / residualScale := by
  exact residualRangeFold_enclosure_of_eq c6Block0Fold_eq_generated

end Gap6
