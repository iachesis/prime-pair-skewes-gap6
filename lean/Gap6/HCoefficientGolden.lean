import Gap6.HCheckCore
import Gap6.C6PreciseGolden

namespace Gap6

/-- The checker's concrete coefficient interval is exactly the two formal C6
bounds: the supplementary lower theorem and the original upper
theorem. No numerical source is promoted to an axiom. -/
theorem hCoefficientDyadic_sound : hCoefficientDyadic.Sound (C 6) := by
  constructor
  · convert C_six_precise_bounds.1 using 1
    norm_num [hCoefficientDyadic, PositiveDyadic.Sound,
      residualScale, residualBits]
  · convert C_six_precise_bounds.2 using 1
    norm_num [hCoefficientDyadic, PositiveDyadic.Sound,
      residualScale, residualBits]

end Gap6

#print axioms Gap6.hCoefficientDyadic_sound
