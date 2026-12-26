import Gap6.Li2PointDyadic
import Gap6.HCalculus

namespace Gap6

/-- Fixed-scale lower endpoint for `H(x)`, multiplying the supplied C
interval's lower endpoint by the certified Li2 main-part lower endpoint and
rounding down once. -/
def hPointDyadicLower (c base : PositiveDyadic) : ℕ :=
  c.lo * base.lo / residualScale

/-- The ordinary H lower bound follows from the two nonnegative interval lower
endpoints. The omitted Li2 series tail is nonnegative, so its main-part lower
endpoint is also a lower bound for the integral-defined value. -/
theorem hPointDyadic_lower_of_base {c base : PositiveDyadic} {x : ℝ}
    (hc : c.Sound (C 6))
    (hbase : (base.lo : ℝ) / residualScale ≤ li2 x) :
    (hPointDyadicLower c base : ℝ) / residualScale ≤ H x := by
  have hscale : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  have hClo : 0 ≤ (c.lo : ℝ) / residualScale :=
    div_nonneg (Nat.cast_nonneg _) hscale.le
  have hLlo : 0 ≤ (base.lo : ℝ) / residualScale :=
    div_nonneg (Nat.cast_nonneg _) hscale.le
  have hC : 0 ≤ C 6 := le_trans hClo hc.1
  have hLi2 : 0 ≤ li2 x := le_trans hLlo hbase
  have hprod := mul_le_mul hc.1 hbase hLlo hC
  have hfloor := residualNatDivCastLe
    (c.lo * base.lo) residualScale residualScale_pos
  have hrounded :
      ((c.lo * base.lo / residualScale : ℕ) : ℝ) /
          residualScale ≤
        ((c.lo : ℝ) / residualScale) *
          (base.lo : ℝ) / residualScale := by
    calc
      ((c.lo * base.lo / residualScale : ℕ) : ℝ) /
          residualScale ≤
        (((c.lo * base.lo : ℕ) : ℝ) / residualScale) /
          residualScale := by
            exact div_le_div_of_nonneg_right hfloor (by exact_mod_cast hscale.le)
      _ = ((c.lo : ℝ) / residualScale) *
          (base.lo : ℝ) / residualScale := by
            push_cast
            ring
  calc
    (hPointDyadicLower c base : ℝ) / residualScale ≤
        ((c.lo : ℝ) / residualScale) *
          (base.lo : ℝ) / residualScale := by
      simpa [hPointDyadicLower] using hrounded
    _ ≤ (C 6) * li2 (x : ℝ) := by
      calc
        _ = ((c.lo : ℝ) / residualScale) *
            ((base.lo : ℝ) / residualScale) := by ring
        _ ≤ (C 6) * li2 (x : ℝ) := hprod
    _ = H x := by rfl

/-- Pointwise instance of the generic lower bound, using the Li2 main-part
interval and its integral remainder theorem. -/
theorem hPointDyadic_lower {c : PositiveDyadic} {x N : ℕ}
    (hc : c.Sound (C 6)) (hx : 2 ≤ x)
    (hAlo : 0 < (logNatPositiveDyadic 2 41).lo)
    (hBlo : 0 < (logNatPositiveDyadic x 41).lo) :
    (hPointDyadicLower c (li2PointDyadicBase x N) : ℝ) / residualScale ≤
      H (x : ℝ) := by
  have hbase := li2PointDyadic_lower (N := N) hx hAlo hBlo
  exact hPointDyadic_lower_of_base hc hbase

/-- An upper H bound from the certified Li2 main-part upper endpoint and an
explicit analytic tail cap, keeping all factors rational/real and the C
upper endpoint dyadic. -/
theorem hPointDyadic_upper_of_base_cap {c base : PositiveDyadic} {x : ℝ}
    {Bcap : ℝ} (hc : c.Sound (C 6))
    (hbaseLower : (base.lo : ℝ) / residualScale ≤ li2 x)
    (hbaseUpper : li2 x ≤ (base.hi : ℝ) / residualScale + Bcap)
    : H x ≤
      ((c.hi : ℝ) / residualScale) *
        ((base.hi : ℝ) / residualScale + Bcap) := by
  have hscale : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  have hClo : 0 ≤ (c.lo : ℝ) / residualScale :=
    div_nonneg (Nat.cast_nonneg _) hscale.le
  have hC : 0 ≤ C 6 := le_trans hClo hc.1
  have hLi2 : 0 ≤ li2 x :=
    le_trans (div_nonneg (Nat.cast_nonneg _) hscale.le) hbaseLower
  have hCap : 0 ≤ (base.hi : ℝ) / residualScale + Bcap := le_trans hLi2 hbaseUpper
  have hChi : 0 ≤ (c.hi : ℝ) / residualScale := le_trans hC hc.2
  have hmul := mul_le_mul hc.2 hbaseUpper hLi2 hChi
  change (C 6) * li2 x ≤ _
  exact hmul

/-- Pointwise upper instance with the explicit integrated-series tail cap. -/
theorem hPointDyadic_upper_of_log_cap {c : PositiveDyadic} {x N : ℕ}
    (hc : c.Sound (C 6)) (hx : 2 ≤ x)
    (hAlo : 0 < (logNatPositiveDyadic 2 41).lo)
    (hBlo : 0 < (logNatPositiveDyadic x 41).lo)
    {B : ℝ} (hB : 0 ≤ B) (hlog : Real.log x ≤ B) :
    H (x : ℝ) ≤
      ((c.hi : ℝ) / residualScale) *
        (((li2PointDyadicBase x N).hi : ℝ) / residualScale +
          (B ^ (N + 1) * (x : ℝ)) / (Nat.factorial (N + 2) : ℝ)) := by
  have hbaseLower := li2PointDyadic_lower (N := N) hx hAlo hBlo
  have hbaseUpper := li2PointDyadic_upper_of_log_cap
    (N := N) hx hAlo hBlo hB hlog
  exact hPointDyadic_upper_of_base_cap hc hbaseLower hbaseUpper

/-- Dyadic interval used as the denominator in the hSlope certificate. -/
def hSlopeDenominatorDyadic (logX : PositiveDyadic) : PositiveDyadic :=
  positiveDyadicMul logX logX

/-- Enclose the ordinary slope by interval division, using the certified
logarithm interval at `x`. The caller supplies positivity of the computed
denominator lower endpoint; this is a finite Nat side condition. -/
theorem hSlopeIntervalDyadic_sound {c logX : PositiveDyadic} {x : ℝ}
    (hc : c.Sound (C 6)) (hlog : logX.Sound (Real.log x))
    (hx : 2 ≤ x)
    (hdenLo : 0 < (hSlopeDenominatorDyadic logX).lo) :
    (positiveDyadicDiv c (hSlopeDenominatorDyadic logX)).Sound
      (hSlope x) := by
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogSq := positiveDyadicMul_sound hlog hlog
  have hlogSqPos : 0 < (Real.log x) ^ 2 := sq_pos_of_pos hlogPos
  have hdiv := positiveDyadicDiv_sound hc hlogSq hdenLo (by simpa [pow_two] using hlogSqPos)
  simpa [hSlopeDenominatorDyadic, hSlope, pow_two] using hdiv

/-- Natural-point instance supplied by the proved log Nat enclosure. -/
theorem hSlopePointDyadic_sound {c : PositiveDyadic} {x : ℕ}
    (hc : c.Sound (C 6)) (hx : 2 ≤ x)
    (hdenLo : 0 < (hSlopeDenominatorDyadic (logNatPositiveDyadic x 41)).lo) :
    (positiveDyadicDiv c (hSlopeDenominatorDyadic (logNatPositiveDyadic x 41))).Sound
      (hSlope (x : ℝ)) := by
  have hlog := logNatPositiveDyadic_sound (x := x) (N := 41) (by omega)
  have hxReal : 2 ≤ (x : ℝ) := by
    have hxNat : 2 ≤ x := by omega
    exact_mod_cast hxNat
  exact hSlopeIntervalDyadic_sound hc hlog hxReal hdenLo

end Gap6

#print axioms Gap6.hPointDyadic_lower
#print axioms Gap6.hPointDyadic_upper_of_log_cap
#print axioms Gap6.hSlopePointDyadic_sound
