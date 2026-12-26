import Gap6.C6Golden
import Gap6.C6Precise.Numeric
import Mathlib.Analysis.Real.Pi.Bounds

namespace Gap6

open C6Precise

/-- The four finite ranges, reused through their checked theorem surface. -/
private noncomputable def acceptedFourLower : ℝ :=
  ((Generated.c6Block0Lo : ℝ) / residualScale) *
    ((Generated.c6Block1Lo : ℝ) / residualScale) *
      ((Generated.c6Block2Lo : ℝ) / residualScale) *
        ((Generated.c6Block3Lo : ℝ) / residualScale)

private theorem acceptedFourLower_nonneg : 0 ≤ acceptedFourLower := by
  have h0 : 0 ≤ (Generated.c6Block0Lo : ℝ) / residualScale :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : 0 ≤ (Generated.c6Block1Lo : ℝ) / residualScale :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2 : 0 ≤ (Generated.c6Block2Lo : ℝ) / residualScale :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h3 : 0 ≤ (Generated.c6Block3Lo : ℝ) / residualScale :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold acceptedFourLower
  exact mul_nonneg (mul_nonneg (mul_nonneg h0 h1) h2) h3

private theorem acceptedFourLower_le_prefix :
    acceptedFourLower ≤ residualPrefixProduct residualCutoff := by
  have h0 := c6Block0_enclosure.1
  have h1 := c6Block1_enclosure.1
  have h2 := c6Block2_enclosure.1
  have h3 := c6Block3_enclosure.1
  have hn0 : 0 ≤ (Generated.c6Block0Lo : ℝ) / residualScale :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hn1 : 0 ≤ (Generated.c6Block1Lo : ℝ) / residualScale :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hn2 : 0 ≤ (Generated.c6Block2Lo : ℝ) / residualScale :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hn3 : 0 ≤ (Generated.c6Block3Lo : ℝ) / residualScale :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp0 : 0 ≤ residualRangeProduct 0 1048576 := hn0.trans h0
  have hp1 : 0 ≤ residualRangeProduct 1048576 2097152 := hn1.trans h1
  have hp2 : 0 ≤ residualRangeProduct 2097152 3145728 := hn2.trans h2
  have h01 := mul_le_mul h0 h1 hn1 hp0
  have h012 := mul_le_mul h01 h2 hn2 (mul_nonneg hp0 hp1)
  have h0123 := mul_le_mul h012 h3 hn3
    (mul_nonneg (mul_nonneg hp0 hp1) hp2)
  rw [residualPrefixProduct_eq_four_blocks]
  exact h0123

/-- The first eight new blocks give an exact real lower bound. -/
private theorem firstPreciseRange_lower :
    1 - (1101343079789835510741411 : ℝ) / residualScale ≤
      residualRangeProduct 4194305 12582913 := by
  have h := residualRangeProduct_lower_of_uniform_blocks
    4194305 1048576 8 firstLower firstLower_le_scale firstLower_enclosure
  rw [residualDeficitRealSum_eq 8 firstLower firstLower_le_scale,
    firstDeficitSum_eq] at h
  norm_num at h ⊢
  exact h

/-- The remaining 116 independently checked ranges complete the extension. -/
private theorem remainingPreciseRange_lower :
    1 - (126662191874097687474770 : ℝ) / residualScale ≤
      residualRangeProduct 12582913 134217729 := by
  have h := residualRangeProduct_lower_of_uniform_blocks
    12582913 1048576 116 remainingLower remainingLower_le_scale
      remainingLower_enclosure
  rw [residualDeficitRealSum_eq 116 remainingLower remainingLower_le_scale,
    remainingDeficitSum_eq] at h
  norm_num at h ⊢
  exact h

private noncomputable def preciseFiniteLower : ℝ :=
  acceptedFourLower *
    (1 - (1101343079789835510741411 : ℝ) / residualScale) *
      (1 - (126662191874097687474770 : ℝ) / residualScale)

/-- The checked extension refines the exact residual prefix through `2^27`. -/
private theorem preciseFiniteLower_le_prefix :
    preciseFiniteLower ≤ residualPrefixProduct (2 ^ 27) := by
  have hfour := acceptedFourLower_le_prefix
  have hfirst := firstPreciseRange_lower
  have hrest := remainingPreciseRange_lower
  have hfirstNonneg :
      0 ≤ 1 - (1101343079789835510741411 : ℝ) / residualScale := by
    norm_num [residualScale, residualBits]
  have hrestNonneg :
      0 ≤ 1 - (126662191874097687474770 : ℝ) / residualScale := by
    norm_num [residualScale, residualBits]
  have hfourNonneg : 0 ≤ acceptedFourLower := acceptedFourLower_nonneg
  have hprefNonneg : 0 ≤ residualPrefixProduct residualCutoff :=
    hfourNonneg.trans hfour
  have hfirstProdNonneg : 0 ≤ residualRangeProduct 4194305 12582913 :=
    hfirstNonneg.trans hfirst
  have h01 := mul_le_mul hfour hfirst hfirstNonneg hprefNonneg
  have h012 := mul_le_mul h01 hrest hrestNonneg
    (mul_nonneg hprefNonneg hfirstProdNonneg)
  have hsplit0 := residualRangeProduct_split
    (a := 0) (b := 4194305) (c := 134217729) (by norm_num) (by norm_num)
  have hsplit1 := residualRangeProduct_split
    (a := 4194305) (b := 12582913) (c := 134217729)
    (by norm_num) (by norm_num)
  rw [residualPrefixProduct_eq_range] at hfour ⊢
  change preciseFiniteLower ≤ residualRangeProduct 0 134217729
  rw [hsplit0, hsplit1]
  rw [show residualRangeProduct 0 4194305 =
    residualPrefixProduct residualCutoff from
      (residualPrefixProduct_eq_range residualCutoff).symm]
  simpa only [preciseFiniteLower, mul_assoc] using h012

/-- Supplementary high-precision lower coefficient bound, proved from the
Euler identity, finite blocks, new checked ranges and the
ordinary cubic tail. The Audit endpoint is only the conclusion, not a premise. -/
theorem C_six_precise_lower :
    (199521666075239595394029 : ℝ) / 2 ^ 76 ≤ C 6 := by
  have hpi : Real.pi ≤ (3.14159265358979323847 : ℝ) :=
    le_of_lt Real.pi_lt_d20
  have hfactor :
      (32 / (3.14159265358979323847 : ℝ) ^ 2) ≤
        32 / Real.pi ^ 2 := by
    gcongr
  have hfinite := preciseFiniteLower_le_prefix
  have htail := residualTailProduct_lower (2 ^ 27) (by norm_num)
  have hfirstNonneg :
      0 ≤ 1 - (1101343079789835510741411 : ℝ) / residualScale := by
    norm_num [residualScale, residualBits]
  have hrestNonneg :
      0 ≤ 1 - (126662191874097687474770 : ℝ) / residualScale := by
    norm_num [residualScale, residualBits]
  have hfiniteNonneg : 0 ≤ preciseFiniteLower := by
    unfold preciseFiniteLower
    exact mul_nonneg (mul_nonneg acceptedFourLower_nonneg hfirstNonneg)
      hrestNonneg
  have htailLowerNonneg :
      0 ≤ 1 - 1 / ((((2 ^ 27 : ℕ) - 1 : ℕ) : ℝ) ^ 2) := by norm_num
  have hprefNonneg : 0 ≤ residualPrefixProduct (2 ^ 27) :=
    hfiniteNonneg.trans hfinite
  have htailNonneg : 0 ≤ residualTailProduct (2 ^ 27) :=
    htailLowerNonneg.trans htail
  have hprod := mul_le_mul hfinite htail htailLowerNonneg hprefNonneg
  have hproductNonneg :
      0 ≤ preciseFiniteLower *
        (1 - 1 / ((((2 ^ 27 : ℕ) - 1 : ℕ) : ℝ) ^ 2)) :=
    mul_nonneg hfiniteNonneg htailLowerNonneg
  have hnum :
      (199521666075239595394029 : ℝ) / 2 ^ 76 ≤
        (32 / (3.14159265358979323847 : ℝ) ^ 2) *
          preciseFiniteLower *
            (1 - 1 / ((((2 ^ 27 : ℕ) - 1 : ℕ) : ℝ) ^ 2)) := by
    norm_num [preciseFiniteLower, acceptedFourLower, residualScale, residualBits,
      Generated.c6Block0Lo, Generated.c6Block1Lo, Generated.c6Block2Lo,
      Generated.c6Block3Lo]
  calc
    (199521666075239595394029 : ℝ) / 2 ^ 76 ≤
        (32 / (3.14159265358979323847 : ℝ) ^ 2) *
          preciseFiniteLower *
            (1 - 1 / ((((2 ^ 27 : ℕ) - 1 : ℕ) : ℝ) ^ 2)) := hnum
    _ ≤ (32 / Real.pi ^ 2) *
          (residualPrefixProduct (2 ^ 27) * residualTailProduct (2 ^ 27)) := by
      have hfacNonneg : 0 ≤ 32 / Real.pi ^ 2 := by positivity
      have h := mul_le_mul hfactor hprod hproductNonneg hfacNonneg
      simpa only [mul_assoc] using h
    _ = C 6 := by
      rw [C_six_eq_euler, residualProduct_eq_prefix_mul_tail (2 ^ 27)]

/-- The new lower check and the original upper theorem together. -/
theorem C_six_precise_bounds :
    (199521666075239595394029 : ℝ) / 2 ^ 76 ≤ C 6 ∧
      C 6 ≤ (2903422370950 : ℝ) / 2 ^ 40 :=
  ⟨C_six_precise_lower, C_six_bounds.2⟩

#print axioms C_six_precise_lower
#print axioms C_six_precise_bounds

end Gap6
