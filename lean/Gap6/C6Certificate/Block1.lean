import Gap6.C6Certificate

namespace Gap6

/-- Checked closed interval for the second generated residual-prime block. -/
theorem c6Block1Fold_eq_generated :
    residualRangeFold 1048576 2097152 = c6Block1Expected := by
  native_decide

/-- Exact real enclosure for the second block, derived from its checked fold. -/
theorem c6Block1_enclosure :
    (Generated.c6Block1Lo : ℝ) / residualScale ≤ residualRangeProduct 1048576 2097152 ∧
      residualRangeProduct 1048576 2097152 ≤
        (Generated.c6Block1Hi : ℝ) / residualScale := by
  exact residualRangeFold_enclosure_of_eq c6Block1Fold_eq_generated

end Gap6
