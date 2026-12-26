import Gap6.BlockHLower

namespace Gap6

/-! The real arithmetic of the analytic envelope is independent of the
canonical data and of event enumeration. -/

theorem envelope_sign_core {Q N j L M delta E h : ℝ}
    (hQ : 0 < Q)
    (hH : L + M * delta ≤ Q * h)
    (hE : Q * j - M * delta ≤ E)
    (hneg : Q * N - L + E < 0) :
    N + j < h := by
  by_contra hnot
  have hmul := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) hQ.le
  nlinarith

/-- The lower H endpoint and lower slope yield the scaled block
bound used by the integer envelope. -/
theorem H_scaled_block_lower {a p b L M Q : ℝ}
    (ha : 2 ≤ a) (hap : a ≤ p) (hpb : p ≤ b)
    (hQ : 0 < Q)
    (hL : L / Q ≤ H a)
    (hM : M / Q ≤ hSlope b) :
    L + M * (p - a) ≤ Q * H p := by
  have hdelta : 0 ≤ p - a := sub_nonneg.mpr hap
  have hbase := H_lower_block_minimality ha hap hpb
  have hslope := mul_le_mul_of_nonneg_left hM hdelta
  have hcombined : L / Q + (p - a) * (M / Q) ≤ H p := by
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hcombined hQ.le
  have hne : Q ≠ 0 := ne_of_gt hQ
  have hnormalize : Q * (L / Q + (p - a) * (M / Q)) =
      L + M * (p - a) := by
    field_simp
  rw [hnormalize] at hscaled
  exact hscaled

#print axioms envelope_sign_core
#print axioms H_scaled_block_lower

end Gap6
