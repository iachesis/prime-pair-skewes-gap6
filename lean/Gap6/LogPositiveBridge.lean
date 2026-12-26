import Gap6.LogDyadic
import Gap6.PositiveDyadic

namespace Gap6

/-- Turn the logarithm evaluator's integer endpoints into the shared positive
dyadic interval representation. The two scales are definitionally the same
2^128 grid. -/
def logIntervalToPositiveDyadic (i : LogDyadicInterval) : PositiveDyadic :=
  ⟨i.lo, i.hi⟩

def logNatPositiveDyadic (x N : ℕ) : PositiveDyadic :=
  logIntervalToPositiveDyadic (logNatDyadic x N)

theorem logDyadicScale_eq_residualScale : logDyadicScale = residualScale := by
  norm_num [logDyadicScale, residualScale, residualBits]

/-- The common positive-dyadic view of `log x` inherits the ordinary
soundness theorem for every positive natural input. -/
theorem logNatPositiveDyadic_sound {x N : ℕ} (hx : 0 < x) :
    (logNatPositiveDyadic x N).Sound (Real.log x) := by
  have h := logNatDyadic_sound (x := x) (N := N) hx
  simpa [logNatPositiveDyadic, logIntervalToPositiveDyadic,
    PositiveDyadic.Sound, logDyadicScale_eq_residualScale] using h

/-- For `x > 1`, the enclosed logarithm is strictly positive as an ordinary
real number. -/
theorem logNatPositiveDyadic_sound_pos {x N : ℕ} (hx : 1 < x) :
    (logNatPositiveDyadic x N).Sound (Real.log x) ∧ 0 < Real.log x := by
  constructor
  · exact logNatPositiveDyadic_sound (Nat.zero_lt_of_lt hx)
  · apply Real.log_pos
    exact_mod_cast hx

/-- A signed fixed-scale interval, needed because outward-rounded endpoint
ratios can straddle 1 even when the true ratio is exactly 1. -/
structure SignedLogDyadicInterval where
  lo : ℤ
  hi : ℤ
deriving DecidableEq, Repr

def SignedLogDyadicInterval.Sound (i : SignedLogDyadicInterval) (x : ℝ) : Prop :=
  (i.lo : ℝ) / logDyadicScale ≤ x ∧ x ≤ (i.hi : ℝ) / logDyadicScale

/-- Computable enclosure for `log (b/a)` from positive-dyadic enclosures for
`a` and `b`. The scale cancels in the endpoint ratios. The output is signed,
so the equality case `a = b` remains sound even if interval rounding makes its
lower endpoint negative. -/
def logRatioPositiveDyadic (a b : PositiveDyadic) (N : ℕ) : SignedLogDyadicInterval :=
  ⟨(logNatDyadic b.lo N).lo - (logNatDyadic a.hi N).hi,
    (logNatDyadic b.hi N).hi - (logNatDyadic a.lo N).lo⟩

private theorem intSubDyadic_eq {u v : ℕ} :
    (((u : ℤ) - v : ℤ) : ℝ) / logDyadicScale =
      (u : ℝ) / logDyadicScale - (v : ℝ) / logDyadicScale := by
  push_cast
  rw [sub_div]

/-- Soundness of the generic log-ratio evaluator. The only positivity premises
are lower-endpoint certificates; `PositiveDyadic.Sound` then forces the upper
endpoints positive as well. -/
theorem logRatioPositiveDyadic_sound
    {a b : ℝ} {aI bI : PositiveDyadic} {N : ℕ}
    (ha : aI.Sound a) (hb : bI.Sound b)
    (haLo : 0 < aI.lo) (hbLo : 0 < bI.lo) :
    (logRatioPositiveDyadic aI bI N).Sound (Real.log (b / a)) := by
  have hscale : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  have hscaleNe : (residualScale : ℝ) ≠ 0 := ne_of_gt hscale
  have haUpCast : (aI.lo : ℝ) ≤ aI.hi := by
    apply (div_le_div_iff_of_pos_right hscale).mp
    exact le_trans ha.1 ha.2
  have hbUpCast : (bI.lo : ℝ) ≤ bI.hi := by
    apply (div_le_div_iff_of_pos_right hscale).mp
    exact le_trans hb.1 hb.2
  have haHi : 0 < aI.hi := by
    exact_mod_cast (lt_of_lt_of_le (show (0 : ℝ) < aI.lo by exact_mod_cast haLo) haUpCast)
  have hbHi : 0 < bI.hi := by
    exact_mod_cast (lt_of_lt_of_le (show (0 : ℝ) < bI.lo by exact_mod_cast hbLo) hbUpCast)
  have haPos : 0 < a := lt_of_lt_of_le
    (div_pos (by exact_mod_cast haLo) hscale) ha.1
  have hbPos : 0 < b := lt_of_lt_of_le
    (div_pos (by exact_mod_cast hbLo) hscale) hb.1
  have hratio := log_div_interval_bounds
    (bLo := (bI.lo : ℝ) / residualScale) (b := b)
    (bHi := (bI.hi : ℝ) / residualScale)
    (aLo := (aI.lo : ℝ) / residualScale) (a := a)
    (aHi := (aI.hi : ℝ) / residualScale)
    (div_pos (by exact_mod_cast hbLo) hscale) hb.1 hb.2
    (div_pos (by exact_mod_cast haLo) hscale) ha.1 ha.2
  have hBLo := logNatDyadic_sound (x := bI.lo) (N := N) (Nat.zero_lt_of_lt hbLo)
  have hBHi := logNatDyadic_sound (x := bI.hi) (N := N) (Nat.zero_lt_of_lt hbHi)
  have hALo := logNatDyadic_sound (x := aI.lo) (N := N) (Nat.zero_lt_of_lt haLo)
  have hAHi := logNatDyadic_sound (x := aI.hi) (N := N) (Nat.zero_lt_of_lt haHi)
  have hBLoEq :
      Real.log ((bI.lo : ℝ) / residualScale) -
        Real.log ((aI.hi : ℝ) / residualScale) =
      Real.log (bI.lo : ℝ) - Real.log (aI.hi : ℝ) := by
    rw [Real.log_div (by exact_mod_cast (Nat.ne_of_gt hbLo)) hscaleNe,
      Real.log_div (by exact_mod_cast (Nat.ne_of_gt haHi)) hscaleNe]
    ring
  have hBHiEq :
      Real.log ((bI.hi : ℝ) / residualScale) -
        Real.log ((aI.lo : ℝ) / residualScale) =
      Real.log (bI.hi : ℝ) - Real.log (aI.lo : ℝ) := by
    rw [Real.log_div (by exact_mod_cast (Nat.ne_of_gt hbHi)) hscaleNe,
      Real.log_div (by exact_mod_cast (Nat.ne_of_gt haLo)) hscaleNe]
    ring
  have hlow :
      ((logNatDyadic bI.lo N).lo : ℝ) / logDyadicScale -
          ((logNatDyadic aI.hi N).hi : ℝ) / logDyadicScale ≤
        Real.log (b / a) := by
    calc
      _ ≤ Real.log (bI.lo : ℝ) - Real.log (aI.hi : ℝ) :=
        sub_le_sub hBLo.1 hAHi.2
      _ = Real.log ((bI.lo : ℝ) / residualScale) -
            Real.log ((aI.hi : ℝ) / residualScale) := hBLoEq.symm
      _ ≤ Real.log (b / a) := hratio.1
  have hupp :
      Real.log (b / a) ≤
        ((logNatDyadic bI.hi N).hi : ℝ) / logDyadicScale -
          ((logNatDyadic aI.lo N).lo : ℝ) / logDyadicScale := by
    calc
      Real.log (b / a) ≤
          Real.log ((bI.hi : ℝ) / residualScale) -
            Real.log ((aI.lo : ℝ) / residualScale) := hratio.2
      _ = Real.log (bI.hi : ℝ) - Real.log (aI.lo : ℝ) := hBHiEq
      _ ≤ ((logNatDyadic bI.hi N).hi : ℝ) / logDyadicScale -
            ((logNatDyadic aI.lo N).lo : ℝ) / logDyadicScale :=
        sub_le_sub hBHi.2 hALo.1
  constructor
  · change ((((logNatDyadic bI.lo N).lo : ℤ) -
      (logNatDyadic aI.hi N).hi : ℤ) : ℝ) / logDyadicScale ≤ _
    rw [intSubDyadic_eq]
    exact hlow
  · change _ ≤ ((((logNatDyadic bI.hi N).hi : ℤ) -
      (logNatDyadic aI.lo N).lo : ℤ) : ℝ) / logDyadicScale
    rw [intSubDyadic_eq]
    exact hupp

/-- Clamp the lower endpoint of a signed log interval at zero, exposing it in
the shared nonnegative `PositiveDyadic` format. Negative integer endpoints map
to zero via `Int.toNat`. -/
def signedLogDyadicToPositive (i : SignedLogDyadicInterval) : PositiveDyadic :=
  ⟨i.lo.toNat, i.hi.toNat⟩

theorem signedLogDyadicToPositive_sound {i : SignedLogDyadicInterval} {x : ℝ}
    (hi : i.Sound x) (hx : 0 ≤ x) :
    (signedLogDyadicToPositive i).Sound x := by
  have hq : (0 : ℝ) < logDyadicScale := by
    rw [logDyadicScale_eq_residualScale]
    exact_mod_cast residualScale_pos
  have hhi : 0 ≤ i.hi := by
    have hdiv : 0 ≤ (i.hi : ℝ) / logDyadicScale := le_trans hx hi.2
    rw [div_nonneg_iff] at hdiv
    rcases hdiv with ⟨hnum, _⟩ | ⟨_, hden⟩
    · exact_mod_cast hnum
    · linarith
  have hhiCast : ((i.hi.toNat : ℕ) : ℝ) = (i.hi : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hhi)
  constructor
  · by_cases hlo : 0 ≤ i.lo
    · have hloCast : ((i.lo.toNat : ℕ) : ℝ) = (i.lo : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hlo)
      change (i.lo.toNat : ℝ) / residualScale ≤ x
      rw [hloCast, ← logDyadicScale_eq_residualScale]
      exact hi.1
    · have hloNeg : i.lo < 0 := lt_of_not_ge hlo
      have hloZero : i.lo.toNat = 0 := Int.toNat_of_nonpos hloNeg.le
      change (i.lo.toNat : ℝ) / residualScale ≤ x
      rw [hloZero]
      simpa using hx
  · change x ≤ (i.hi.toNat : ℝ) / residualScale
    rw [hhiCast, ← logDyadicScale_eq_residualScale]
    exact hi.2

/-- Computable nonnegative view of `log (b/a)`. If the signed lower endpoint
falls below zero due to outward rounding, it is safely clamped to zero whenever
the true ratio is known to be at least one. -/
def logRatioPositiveDyadicNonneg (a b : PositiveDyadic) (N : ℕ) : PositiveDyadic :=
  signedLogDyadicToPositive (logRatioPositiveDyadic a b N)

theorem logRatioPositiveDyadicNonneg_sound
    {a b : ℝ} {aI bI : PositiveDyadic} {N : ℕ}
    (ha : aI.Sound a) (hb : bI.Sound b)
    (haLo : 0 < aI.lo) (hbLo : 0 < bI.lo) (hab : a ≤ b) :
    (logRatioPositiveDyadicNonneg aI bI N).Sound (Real.log (b / a)) := by
  apply signedLogDyadicToPositive_sound
    (logRatioPositiveDyadic_sound ha hb haLo hbLo)
  have hscale : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  have haPos : 0 < a := lt_of_lt_of_le
    (div_pos (by exact_mod_cast haLo) hscale) ha.1
  have hratio : 1 ≤ b / a := (le_div_iff₀ haPos).2 (by linarith)
  exact Real.log_nonneg hratio

end Gap6

#print axioms Gap6.logNatPositiveDyadic_sound
#print axioms Gap6.logNatPositiveDyadic_sound_pos
#print axioms Gap6.logRatioPositiveDyadic_sound
#print axioms Gap6.signedLogDyadicToPositive_sound
#print axioms Gap6.logRatioPositiveDyadicNonneg_sound
