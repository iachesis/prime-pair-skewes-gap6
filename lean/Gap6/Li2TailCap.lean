import Gap6.Li2Series
import Mathlib.Tactic.NormNum

namespace Gap6

open Real

/-- The integrated Li2-series tail is bounded by an exponential Taylor tail cap.
The only analytic hypothesis on `x` beyond its domain is the explicit upper bound
on `log x`; the exponential is eliminated using `exp_log`. -/
theorem li2_series_tail_le_of_log_le {x B : ℝ} (hx : 2 ≤ x) (_hB : 0 ≤ B)
    (hlog : Real.log x ≤ B) (N : ℕ) :
    (∑' k : ℕ,
      li2IntegratedSeriesTerm (Real.log 2) (Real.log x) (N + k)) ≤
      (B ^ (N + 1) * x) / (Nat.factorial (N + 2) : ℝ) := by
  have hlog0 : 0 ≤ Real.log x := by
    have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact le_trans (le_of_lt htwo) (Real.log_le_log (by norm_num) hx)
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have htail := (li2_eq_log_series_finite_remainder hx N).2.2
  rw [Real.exp_log hxpos] at htail
  have hpow : (Real.log x) ^ (N + 1) ≤ B ^ (N + 1) :=
    pow_le_pow_left₀ hlog0 hlog _
  calc
    (∑' k : ℕ,
      li2IntegratedSeriesTerm (Real.log 2) (Real.log x) (N + k)) ≤
        ((Real.log x) ^ (N + 1) / (Nat.factorial (N + 2) : ℝ)) * x := htail
    _ ≤ (B ^ (N + 1) / (Nat.factorial (N + 2) : ℝ)) * x := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hpow (by positivity)) (le_of_lt hxpos)
    _ = (B ^ (N + 1) * x) / (Nat.factorial (N + 2) : ℝ) := by ring

#print axioms li2_series_tail_le_of_log_le

end Gap6
