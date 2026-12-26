import Gap6.C6Certificate

namespace Gap6

/-- Checked closed interval for the fourth generated residual-prime block. -/
theorem c6Block3Fold_eq_generated :
    residualRangeFold 3145728 4194305 = c6Block3Expected := by
  native_decide

/-- Exact real enclosure for the fourth block, derived from its checked fold. -/
theorem c6Block3_enclosure :
    (Generated.c6Block3Lo : ℝ) / residualScale ≤ residualRangeProduct 3145728 4194305 ∧
      residualRangeProduct 3145728 4194305 ≤
        (Generated.c6Block3Hi : ℝ) / residualScale := by
  exact residualRangeFold_enclosure_of_eq c6Block3Fold_eq_generated

end Gap6
