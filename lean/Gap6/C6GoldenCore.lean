import Gap6.C6ProductBridge

namespace Gap6

/-- The inclusive cutoff prefix is exactly the four independently checked ranges. -/
theorem residualPrefixProduct_eq_four_blocks :
    residualPrefixProduct residualCutoff =
      residualRangeProduct 0 1048576 *
        residualRangeProduct 1048576 2097152 *
          residualRangeProduct 2097152 3145728 *
            residualRangeProduct 3145728 4194305 := by
  have h0 := residualRangeProduct_split
    (a := 0) (b := 1048576) (c := 4194305) (by norm_num) (by norm_num)
  have h1 := residualRangeProduct_split
    (a := 1048576) (b := 2097152) (c := 4194305) (by norm_num) (by norm_num)
  have h2 := residualRangeProduct_split
    (a := 2097152) (b := 3145728) (c := 4194305) (by norm_num) (by norm_num)
  rw [residualPrefixProduct_eq_range]
  change residualRangeProduct 0 4194305 = _
  rw [h0, h1, h2]
  ring

end Gap6
