import Gap6.C6GoldenCore
import Gap6.C6Certificate.Block0
import Gap6.C6Certificate.Block1
import Gap6.C6Certificate.Block2
import Gap6.C6Certificate.Block3
import Mathlib.Analysis.Real.Pi.Bounds

namespace Gap6

private noncomputable def c6FiniteLower : ℝ :=
  ((Generated.c6Block0Lo : ℝ) / residualScale) *
    ((Generated.c6Block1Lo : ℝ) / residualScale) *
      ((Generated.c6Block2Lo : ℝ) / residualScale) *
        ((Generated.c6Block3Lo : ℝ) / residualScale)

private noncomputable def c6FiniteUpper : ℝ :=
  ((Generated.c6Block0Hi : ℝ) / residualScale) *
    ((Generated.c6Block1Hi : ℝ) / residualScale) *
      ((Generated.c6Block2Hi : ℝ) / residualScale) *
        ((Generated.c6Block3Hi : ℝ) / residualScale)

/-- The checked dyadic block enclosures cover the exact inclusive prefix. -/
theorem c6Finite_enclosure :
    c6FiniteLower ≤ residualPrefixProduct residualCutoff ∧
      residualPrefixProduct residualCutoff ≤ c6FiniteUpper := by
  have h0 := c6Block0_enclosure
  have h1 := c6Block1_enclosure
  have h2 := c6Block2_enclosure
  have h3 := c6Block3_enclosure
  have hl0 : 0 ≤ (Generated.c6Block0Lo : ℝ) / residualScale := by positivity
  have hl1 : 0 ≤ (Generated.c6Block1Lo : ℝ) / residualScale := by positivity
  have hl2 : 0 ≤ (Generated.c6Block2Lo : ℝ) / residualScale := by positivity
  have hl3 : 0 ≤ (Generated.c6Block3Lo : ℝ) / residualScale := by positivity
  have hp0 : 0 ≤ residualRangeProduct 0 1048576 := hl0.trans h0.1
  have hp1 : 0 ≤ residualRangeProduct 1048576 2097152 := hl1.trans h1.1
  have hp2 : 0 ≤ residualRangeProduct 2097152 3145728 := hl2.trans h2.1
  have hp3 : 0 ≤ residualRangeProduct 3145728 4194305 := hl3.trans h3.1
  have hu0 : 0 ≤ (Generated.c6Block0Hi : ℝ) / residualScale := hp0.trans h0.2
  have hu1 : 0 ≤ (Generated.c6Block1Hi : ℝ) / residualScale := hp1.trans h1.2
  have hu2 : 0 ≤ (Generated.c6Block2Hi : ℝ) / residualScale := hp2.trans h2.2
  have hu3 : 0 ≤ (Generated.c6Block3Hi : ℝ) / residualScale := hp3.trans h3.2
  have h01lo := mul_le_mul h0.1 h1.1 hl1 hp0
  have h012lo := mul_le_mul h01lo h2.1 hl2 (mul_nonneg hp0 hp1)
  have h0123lo := mul_le_mul h012lo h3.1 hl3
    (mul_nonneg (mul_nonneg hp0 hp1) hp2)
  have h01hi := mul_le_mul h0.2 h1.2 hp1 hu0
  have h012hi := mul_le_mul h01hi h2.2 hp2 (mul_nonneg hu0 hu1)
  have h0123hi := mul_le_mul h012hi h3.2 hp3
    (mul_nonneg (mul_nonneg hu0 hu1) hu2)
  rw [residualPrefixProduct_eq_four_blocks]
  exact ⟨h0123lo, h0123hi⟩

private noncomputable def c6CalculatedLower : ℝ :=
  (32 / (3.14159265358979323847 : ℝ) ^ 2) * c6FiniteLower *
    (1 - 1 / (((residualCutoff - 1 : ℕ) : ℝ) ^ 2))

private noncomputable def c6CalculatedUpper : ℝ :=
  (32 / (3.14159265358979323846 : ℝ) ^ 2) * c6FiniteUpper

/-- The ordinary analytic connection from the coefficient to checked finite data. -/
theorem C_six_calculated_enclosure :
    c6CalculatedLower ≤ C 6 ∧ C 6 ≤ c6CalculatedUpper := by
  have hpiLo : (3.14159265358979323846 : ℝ) ≤ Real.pi :=
    le_of_lt Real.pi_gt_d20
  have hpiHi : Real.pi ≤ (3.14159265358979323847 : ℝ) :=
    le_of_lt Real.pi_lt_d20
  have hpiPos : 0 < Real.pi := Real.pi_pos
  have hfacLo :
      (32 / (3.14159265358979323847 : ℝ) ^ 2) ≤
        32 / Real.pi ^ 2 := by
    gcongr
  have hfacHi :
      32 / Real.pi ^ 2 ≤
        32 / (3.14159265358979323846 : ℝ) ^ 2 := by
    gcongr
  have hpref := c6Finite_enclosure
  have htailLo := residualTailProduct_lower residualCutoff (by norm_num [residualCutoff])
  have htailHi := residualTailProduct_upper residualCutoff (by norm_num [residualCutoff])
  have hfiniteLoNonneg : 0 ≤ c6FiniteLower := by
    unfold c6FiniteLower
    positivity
  have hfiniteHiNonneg : 0 ≤ c6FiniteUpper := by
    unfold c6FiniteUpper
    positivity
  have htailLoNonneg :
      0 ≤ 1 - 1 / (((residualCutoff - 1 : ℕ) : ℝ) ^ 2) := by
    norm_num [residualCutoff]
  have hprefNonneg : 0 ≤ residualPrefixProduct residualCutoff :=
    hfiniteLoNonneg.trans hpref.1
  have htailNonneg : 0 ≤ residualTailProduct residualCutoff :=
    htailLoNonneg.trans htailLo
  have hprodLo :
      c6FiniteLower * (1 - 1 / (((residualCutoff - 1 : ℕ) : ℝ) ^ 2)) ≤
        residualPrefixProduct residualCutoff * residualTailProduct residualCutoff :=
    mul_le_mul hpref.1 htailLo htailLoNonneg hprefNonneg
  have hprodHi :
      residualPrefixProduct residualCutoff * residualTailProduct residualCutoff ≤
        c6FiniteUpper := by
    calc
      _ ≤ c6FiniteUpper * 1 :=
        mul_le_mul hpref.2 htailHi htailNonneg hfiniteHiNonneg
      _ = c6FiniteUpper := by ring
  have hfacNonneg : 0 ≤ 32 / Real.pi ^ 2 := by positivity
  have hfacUpperNonneg :
      0 ≤ 32 / (3.14159265358979323846 : ℝ) ^ 2 := by positivity
  have hprodLowerNonneg :
      0 ≤ c6FiniteLower * (1 - 1 / (((residualCutoff - 1 : ℕ) : ℝ) ^ 2)) :=
    mul_nonneg hfiniteLoNonneg htailLoNonneg
  have hprodNonneg :
      0 ≤ residualPrefixProduct residualCutoff * residualTailProduct residualCutoff :=
    mul_nonneg hprefNonneg htailNonneg
  rw [C_six_eq_euler, residualProduct_eq_prefix_mul_tail residualCutoff]
  constructor
  · unfold c6CalculatedLower
    have h := mul_le_mul hfacLo hprodLo hprodLowerNonneg hfacNonneg
    simpa only [mul_assoc] using h
  · unfold c6CalculatedUpper
    exact mul_le_mul hfacHi hprodHi hprodNonneg hfacUpperNonneg

/-- The gap-six coefficient lies in the target dyadic cell. -/
theorem C_six_bounds :
    (2903422370949 : ℝ) / 2 ^ 40 ≤ C 6 ∧
      C 6 ≤ (2903422370950 : ℝ) / 2 ^ 40 := by
  have h := C_six_calculated_enclosure
  constructor
  · calc
      (2903422370949 : ℝ) / 2 ^ 40 ≤ c6CalculatedLower := by
        norm_num [c6CalculatedLower, c6FiniteLower, residualCutoff,
          residualScale, residualBits, Generated.c6Block0Lo, Generated.c6Block1Lo,
          Generated.c6Block2Lo, Generated.c6Block3Lo]
      _ ≤ C 6 := h.1
  · calc
      C 6 ≤ c6CalculatedUpper := h.2
      _ ≤ (2903422370950 : ℝ) / 2 ^ 40 := by
        norm_num [c6CalculatedUpper, c6FiniteUpper, residualScale, residualBits,
          Generated.c6Block0Hi, Generated.c6Block1Hi, Generated.c6Block2Hi,
          Generated.c6Block3Hi]

end Gap6
