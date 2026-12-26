import Gap6.Coefficients
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.GroupWithZero

namespace Gap6

open Set MeasureTheory

/-- The integrand in the integral definition of `li2`. -/
private noncomputable def li2Integrand (t : ℝ) : ℝ := 1 / (Real.log t) ^ 2

/-- The integrand is continuous throughout the positive-log region. -/
private theorem li2Integrand_continuousOn :
    ContinuousOn li2Integrand (Set.Ioi (1 : ℝ)) := by
  have hlog : ContinuousOn Real.log (Set.Ioi (1 : ℝ)) :=
    Real.continuousOn_log.mono (by
      intro t ht
      change 1 < t at ht
      exact ne_of_gt (by linarith))
  apply continuousOn_const.div (hlog.pow 2)
  intro t ht
  exact pow_ne_zero 2 (ne_of_gt (Real.log_pos ht))

/-- The ordinary derivative of the integral defining `li2`. -/
theorem li2_hasDerivAt_of_two_lt {x : ℝ} (hx : 2 < x) :
    HasDerivAt li2 (1 / (Real.log x) ^ 2) x := by
  have hdom : Set.Icc (2 : ℝ) x ⊆ Set.Ioi (1 : ℝ) := by
    intro t ht
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ht.1
  have hcontIcc : ContinuousOn li2Integrand (Set.Icc (2 : ℝ) x) :=
    li2Integrand_continuousOn.mono hdom
  have hint : IntervalIntegrable li2Integrand volume 2 x :=
    hcontIcc.intervalIntegrable_of_Icc (le_of_lt hx)
  have hmeas := ContinuousOn.stronglyMeasurableAtFilter (μ := volume)
    isOpen_Ioi li2Integrand_continuousOn x
    (show x ∈ Set.Ioi (1 : ℝ) from Set.mem_Ioi.mpr (by linarith))
  have hlogAt : ContinuousAt Real.log x :=
    Real.continuousAt_log (ne_of_gt (show 0 < x by linarith))
  have hdenAt : (Real.log x) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (ne_of_gt (Real.log_pos (by linarith)))
  have hcontAt : ContinuousAt li2Integrand x :=
    continuousAt_const.div (hlogAt.pow 2) hdenAt
  change HasDerivAt (fun u : ℝ => ∫ t in (2 : ℝ)..u, li2Integrand t)
    (li2Integrand x) x
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

/-- The derivative statement in `deriv` form for downstream calculus. -/
theorem deriv_li2_of_two_lt {x : ℝ} (hx : 2 < x) :
    deriv li2 x = 1 / (Real.log x) ^ 2 :=
  (li2_hasDerivAt_of_two_lt hx).deriv

/-- The analytic quantity bounded at each event. -/
noncomputable def H (x : ℝ) : ℝ := C 6 * li2 x

/-- The ordinary slope of `H` on the range relevant to the certificate. -/
noncomputable def hSlope (x : ℝ) : ℝ := C 6 / (Real.log x) ^ 2

/-- The derivative of `H` is the stated slope for every `x > 2`. -/
theorem H_hasDerivAt_of_two_lt {x : ℝ} (hx : 2 < x) :
    HasDerivAt H (hSlope x) x := by
  have hderiv := (li2_hasDerivAt_of_two_lt hx).const_mul (C 6)
  have hvalue : C 6 * (1 / (Real.log x) ^ 2) = C 6 / (Real.log x) ^ 2 := by
    ring
  have hderiv' := hderiv.congr_deriv hvalue
  change HasDerivAt (fun y : ℝ => C 6 * li2 y)
    (C 6 / (Real.log x) ^ 2) x
  exact hderiv'

/-- The analytic slope is positive for every certificate point `x ≥ 2`. -/
theorem hSlope_pos_of_two_le {x : ℝ} (hx : 2 ≤ x) : 0 < hSlope x := by
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  unfold hSlope
  exact div_pos C_six_pos (sq_pos_of_pos hlog)

/-- The analytic slope decreases on the complete certificate domain. -/
theorem hSlope_antitoneOn : AntitoneOn hSlope (Set.Ici (2 : ℝ)) := by
  intro x hx y hy hxy
  have hx2 : 2 ≤ x := hx
  have hy2 : 2 ≤ y := hy
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlogxy : Real.log x ≤ Real.log y :=
    Real.log_le_log (by linarith) hxy
  have hdenxy : (Real.log x) ^ 2 ≤ (Real.log y) ^ 2 :=
    (sq_le_sq₀ hlogx.le hlogy.le).2 hlogxy
  unfold hSlope
  exact div_le_div_of_nonneg_left C_six_pos.le
    (sq_pos_of_pos hlogx) hdenxy

end Gap6
