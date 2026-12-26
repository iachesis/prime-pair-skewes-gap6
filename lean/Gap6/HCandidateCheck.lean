import Gap6.HCheckCore

namespace Gap6

def hCandidatePoint : ℕ := 349018493647
def hCandidateCount : ℕ := 1416008996
def hCandidateLogCap : ℕ := 27
def hCandidateSeriesTerms : ℕ := 120

/-- The only upper H check: it uses the C6 upper endpoint, the
integral-connected finite Li2 enclosure, and the proved Taylor tail cap. -/
def candidateHCheck : Bool :=
  let x := hCandidatePoint
  let base := li2PointDyadicBase x hCandidateSeriesTerms
  let fact := Nat.factorial (hCandidateSeriesTerms + 2)
  let tailNumerator := hCandidateLogCap ^ (hCandidateSeriesTerms + 1) * x
  decide (2 ≤ x ∧
    0 < (logNatPositiveDyadic 2 41).lo ∧
    0 < (logNatPositiveDyadic x 41).lo ∧
    (logNatPositiveDyadic x 41).hi ≤ hCandidateLogCap * residualScale ∧
    hCoefficientDyadic.hi * (base.hi * fact + tailNumerator * residualScale) <
      hCandidateCount * residualScale * residualScale * fact)

private theorem upperRationalIdentity (c b t s f : ℝ)
    (hs : s ≠ 0) (hf : f ≠ 0) :
    (c / s) * (b / s + t / f) =
      c * (b * f + t * s) / (s * s * f) := by
  field_simp

theorem candidateHCheck_sound
    (hc : hCoefficientDyadic.Sound (C 6))
    (hcheck : candidateHCheck = true) :
    H (hCandidatePoint : ℝ) < (hCandidateCount : ℝ) := by
  let x := hCandidatePoint
  let base := li2PointDyadicBase x hCandidateSeriesTerms
  let fact := Nat.factorial (hCandidateSeriesTerms + 2)
  let tailNumerator := hCandidateLogCap ^ (hCandidateSeriesTerms + 1) * x
  have h : 2 ≤ x ∧
      0 < (logNatPositiveDyadic 2 41).lo ∧
      0 < (logNatPositiveDyadic x 41).lo ∧
      (logNatPositiveDyadic x 41).hi ≤ hCandidateLogCap * residualScale ∧
      hCoefficientDyadic.hi * (base.hi * fact + tailNumerator * residualScale) <
        hCandidateCount * residualScale * residualScale * fact := by
    exact of_decide_eq_true (show decide _ = true from hcheck)
  rcases h with ⟨hx, hA, hB, hlogNum, hnum⟩
  have hs : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  have hfNat : 0 < fact := Nat.factorial_pos _
  have hf : (0 : ℝ) < fact := by exact_mod_cast hfNat
  have hlogInterval := logNatPositiveDyadic_sound
    (x := x) (N := 41) (by omega)
  have hlogCap : Real.log (x : ℝ) ≤ (hCandidateLogCap : ℝ) := by
    calc
      Real.log (x : ℝ) ≤
          ((logNatPositiveDyadic x 41).hi : ℝ) / residualScale :=
        hlogInterval.2
      _ ≤ hCandidateLogCap := by
        apply (div_le_iff₀ hs).2
        exact_mod_cast hlogNum
  have hupper := hPointDyadic_upper_of_log_cap (c := hCoefficientDyadic)
    (x := x) (N := hCandidateSeriesTerms) (B := (hCandidateLogCap : ℝ))
    hc hx hA hB (by norm_num [hCandidateLogCap]) hlogCap
  have hnumR :
      (hCoefficientDyadic.hi : ℝ) *
        ((base.hi : ℝ) * fact + tailNumerator * residualScale) <
      (hCandidateCount : ℝ) * residualScale * residualScale * fact := by
    exact_mod_cast hnum
  have hden : (0 : ℝ) < residualScale * residualScale * fact :=
    mul_pos (mul_pos hs hs) hf
  have hquot :
      ((hCoefficientDyadic.hi : ℝ) *
        ((base.hi : ℝ) * fact + tailNumerator * residualScale)) /
          (residualScale * residualScale * fact) < hCandidateCount := by
    apply (div_lt_iff₀ hden).2
    simpa only [mul_assoc] using hnumR
  have hupperEq :
      ((hCoefficientDyadic.hi : ℝ) / residualScale) *
          (((base.hi : ℝ) / residualScale) +
            ((hCandidateLogCap : ℝ) ^ (hCandidateSeriesTerms + 1) * x) /
              (Nat.factorial (hCandidateSeriesTerms + 2) : ℝ)) =
      ((hCoefficientDyadic.hi : ℝ) *
        ((base.hi : ℝ) * fact + tailNumerator * residualScale)) /
          (residualScale * residualScale * fact) := by
    have htail : (tailNumerator : ℝ) =
        (hCandidateLogCap : ℝ) ^ (hCandidateSeriesTerms + 1) * (x : ℝ) := by
      simp [tailNumerator, Nat.cast_mul, Nat.cast_pow]
    rw [← htail]
    exact upperRationalIdentity _ _ _ _ _ (ne_of_gt hs) (ne_of_gt hf)
  have hfinal := lt_of_le_of_lt hupper (hupperEq.trans_lt hquot)
  simpa only [x, hCandidatePoint, hCandidateCount] using hfinal

/-- The sole candidate finite upper check, evaluated from exact generated
integers by Lean's native decision procedure. -/
theorem candidateHCheck_true : candidateHCheck = true := by
  native_decide

end Gap6

#print axioms Gap6.candidateHCheck_sound
#print axioms Gap6.candidateHCheck_true
