import Gap6.C6FiniteProduct
import Gap6.Generated.C6Data

namespace Gap6

/-- The ordinary real enclosure obtained once a closed block fold is checked. -/
theorem residualRangeFold_enclosure_of_eq {lo hi : ℕ} {i : ResidualDyadicInterval}
    (hfold : residualRangeFold lo hi = i) :
    (i.lo : ℝ) / residualScale ≤ residualRangeProduct lo hi ∧
      residualRangeProduct lo hi ≤ (i.hi : ℝ) / residualScale := by
  rw [← hfold]
  exact residualRangeFold_sound lo hi

/-- Untrusted generated interval endpoints for the first cutoff block. -/
def c6Block0Expected : ResidualDyadicInterval :=
  ⟨Generated.c6Block0Lo, Generated.c6Block0Hi⟩

/-- Untrusted generated interval endpoints for the second cutoff block. -/
def c6Block1Expected : ResidualDyadicInterval :=
  ⟨Generated.c6Block1Lo, Generated.c6Block1Hi⟩

/-- Untrusted generated interval endpoints for the third cutoff block. -/
def c6Block2Expected : ResidualDyadicInterval :=
  ⟨Generated.c6Block2Lo, Generated.c6Block2Hi⟩

/-- Untrusted generated interval endpoints for the fourth cutoff block. -/
def c6Block3Expected : ResidualDyadicInterval :=
  ⟨Generated.c6Block3Lo, Generated.c6Block3Hi⟩

end Gap6
