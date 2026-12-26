import Gap6.HCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Gap6

open Set MeasureTheory

private noncomputable def blockLi2Integrand (t : ℝ) : ℝ :=
  1 / (Real.log t) ^ 2

/-- The integral defining `li2` is continuous on every certificate interval,
including at its left endpoint `2`. -/
private theorem li2_continuousOn_two_to {p : ℝ} (hp : 2 ≤ p) :
    ContinuousOn li2 (Icc 2 p) := by
  have hlog : ContinuousOn Real.log (Icc (2 : ℝ) p) :=
    Real.continuousOn_log.mono (by
      intro t ht
      exact ne_of_gt (by linarith [ht.1]))
  have hintegrand : ContinuousOn blockLi2Integrand (Icc (2 : ℝ) p) := by
    apply continuousOn_const.div (hlog.pow 2)
    intro t ht
    exact pow_ne_zero 2 (ne_of_gt (Real.log_pos (by linarith [ht.1])))
  have hintegrable :
      IntegrableOn blockLi2Integrand (uIcc (2 : ℝ) p) volume := by
    rw [uIcc_of_le hp]
    exact hintegrand.integrableOn_compact isCompact_Icc
  have hprimitive :=
    intervalIntegral.continuousOn_primitive_interval
      (μ := volume) (a := (2 : ℝ)) (b := p)
      hintegrable
  have hprimitiveIcc :
      ContinuousOn (fun x => ∫ t in (2 : ℝ)..x, blockLi2Integrand t) (Icc 2 p) := by
    simpa only [uIcc_of_le hp] using hprimitive
  change ContinuousOn
    (fun x => ∫ t in (2 : ℝ)..x, blockLi2Integrand t) (Icc 2 p)
  exact hprimitiveIcc

/-- On a certificate block, the minimum derivative slope bounds every secant
from below. The endpoint `a = 2` is included by continuity of the defining
interval integral and the mean value theorem on the closed interval. -/
theorem H_lower_block_minimality {a p b : ℝ}
    (ha : 2 ≤ a) (hap : a ≤ p) (hpb : p ≤ b) :
    H p ≥ H a + (p - a) * hSlope b := by
  by_cases hstrict : a < p
  · have hcontLi2 := li2_continuousOn_two_to (p := p) (le_trans ha hap)
    have hcontH : ContinuousOn H (Icc a p) := by
      unfold H
      exact continuousOn_const.mul
        (hcontLi2.mono (Icc_subset_Icc ha le_rfl))
    obtain ⟨c, hc, hsecant⟩ :=
      exists_hasDerivAt_eq_slope H hSlope hstrict hcontH
        (fun x hx => H_hasDerivAt_of_two_lt (lt_of_le_of_lt ha hx.1))
    have hc2 : 2 ≤ c := le_trans ha (le_of_lt hc.1)
    have hb2 : 2 ≤ b := le_trans ha (le_trans hap hpb)
    have hcb : c ≤ b := le_trans (le_of_lt hc.2) hpb
    have hslopeLower : hSlope b ≤ hSlope c :=
      hSlope_antitoneOn (a := c) (b := b)
        (Set.mem_Ici.mpr hc2) (Set.mem_Ici.mpr hb2) hcb
    have hnonzero : p - a ≠ 0 := ne_of_gt (sub_pos.mpr hstrict)
    have hdiff : (p - a) * hSlope c = H p - H a := by
      calc
        (p - a) * hSlope c = (p - a) * ((H p - H a) / (p - a)) := by
          rw [hsecant]
        _ = H p - H a := by field_simp [hnonzero]
    have hmul := mul_le_mul_of_nonneg_left hslopeLower (sub_nonneg.mpr hap)
    rw [hdiff] at hmul
    linarith
  · have hEq : a = p := le_antisymm hap (not_lt.mp hstrict)
    subst p
    simp

#print axioms H_lower_block_minimality

end Gap6
