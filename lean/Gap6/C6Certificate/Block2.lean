import Gap6.C6Certificate

namespace Gap6

/-- Checked closed interval for the third generated residual-prime block. -/
theorem c6Block2Fold_eq_generated :
    residualRangeFold 2097152 3145728 = c6Block2Expected := by
  native_decide

/-- Exact real enclosure for the third block, derived from its checked fold. -/
theorem c6Block2_enclosure :
    (Generated.c6Block2Lo : ℝ) / residualScale ≤ residualRangeProduct 2097152 3145728 ∧
      residualRangeProduct 2097152 3145728 ≤
        (Generated.c6Block2Hi : ℝ) / residualScale := by
  exact residualRangeFold_enclosure_of_eq c6Block2Fold_eq_generated

end Gap6
