import Gap6.HPointDyadic
import Gap6.Execution.Types

namespace Gap6

/-- The fixed coefficient interval used by the H checker.  Its lower endpoint
is the supplementary checked C6 conclusion; its upper endpoint is the
original bound.  A separate theorem connects these integers to `C 6`. -/
def hCoefficientDyadic : PositiveDyadic :=
  ⟨199521666075239595394029 * 2 ^ 52,
    2903422370950 * 2 ^ 88⟩

/-- Decidable obligations for one *existing* analytic row.  There is no leaf
partition in this predicate: callers pass a row from `chunkData i.analytic`. -/
def analyticHCheck (row : AnalyticLeafData) : Bool :=
  decide (
    2 ≤ row.lo ∧ 2 ≤ row.hi ∧
    0 < (logNatPositiveDyadic 2 41).lo ∧
    0 < (logNatPositiveDyadic row.lo 41).lo ∧
    0 < (hSlopeDenominatorDyadic (logNatPositiveDyadic row.hi 41)).lo ∧
    row.L * residualScale ≤
      envelopeScale * hPointDyadicLower hCoefficientDyadic
        (li2PointDyadicBase row.lo 120) ∧
    row.M * residualScale ≤
      envelopeScale * (positiveDyadicDiv hCoefficientDyadic
        (hSlopeDenominatorDyadic (logNatPositiveDyadic row.hi 41))).lo)

/-- Decidable negative-sign obligation for one actual direct prior event.  The
global count is supplied from the prefix row. -/
def directHCheck (p count : ℕ) : Bool :=
  decide (
    2 ≤ p ∧
    0 < (logNatPositiveDyadic 2 41).lo ∧
    0 < (logNatPositiveDyadic p 41).lo ∧
    count * residualScale < hPointDyadicLower hCoefficientDyadic
      (li2PointDyadicBase p 120))

private theorem scaled_le_of_nat_le {a b : ℕ}
    (h : a * residualScale ≤ envelopeScale * b) :
    (a : ℝ) / envelopeScale ≤ (b : ℝ) / residualScale := by
  have hs : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  have hq : (0 : ℝ) < envelopeScale := by
    norm_num [envelopeScale]
  apply (div_le_div_iff₀ hq hs).2
  have hr : (a : ℝ) * residualScale ≤ envelopeScale * (b : ℝ) := by
    exact_mod_cast h
  simpa only [mul_comm (envelopeScale : ℝ) (b : ℝ)] using hr

private theorem scaled_lt_of_nat_lt {a b : ℕ}
    (h : a * residualScale < b) :
    (a : ℝ) < (b : ℝ) / residualScale := by
  have hs : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  apply (lt_div_iff₀ hs).2
  exact_mod_cast h

/-- Every successful finite row check entails the two ordinary H facts. -/
theorem analyticHCheck_sound {row : AnalyticLeafData}
    (hc : hCoefficientDyadic.Sound (C 6))
    (hcheck : analyticHCheck row = true) :
    (row.L : ℝ) / envelopeScale ≤ H (row.lo : ℝ) ∧
      (row.M : ℝ) / envelopeScale ≤ hSlope (row.hi : ℝ) := by
  have h : 2 ≤ row.lo ∧ 2 ≤ row.hi ∧
      0 < (logNatPositiveDyadic 2 41).lo ∧
      0 < (logNatPositiveDyadic row.lo 41).lo ∧
      0 < (hSlopeDenominatorDyadic (logNatPositiveDyadic row.hi 41)).lo ∧
      row.L * residualScale ≤
        envelopeScale * hPointDyadicLower hCoefficientDyadic
          (li2PointDyadicBase row.lo 120) ∧
      row.M * residualScale ≤
        envelopeScale * (positiveDyadicDiv hCoefficientDyadic
          (hSlopeDenominatorDyadic (logNatPositiveDyadic row.hi 41))).lo := by
    exact of_decide_eq_true (show decide _ = true from hcheck)
  rcases h with ⟨hlo, hhi, hA, hB, hden, hL, hM⟩
  constructor
  · exact (scaled_le_of_nat_le hL).trans
      (hPointDyadic_lower hc hlo hA hB)
  · exact (scaled_le_of_nat_le hM).trans
      (hSlopePointDyadic_sound hc hhi hden).1

/-- A successful direct check yields a strict negative numerical sign. -/
theorem directHCheck_sound {p count : ℕ}
    (hc : hCoefficientDyadic.Sound (C 6))
    (hcheck : directHCheck p count = true) :
    (count : ℝ) < H (p : ℝ) := by
  have h : 2 ≤ p ∧
      0 < (logNatPositiveDyadic 2 41).lo ∧
      0 < (logNatPositiveDyadic p 41).lo ∧
      count * residualScale < hPointDyadicLower hCoefficientDyadic
        (li2PointDyadicBase p 120) := by
    exact of_decide_eq_true (show decide _ = true from hcheck)
  rcases h with ⟨hp, hA, hB, hnum⟩
  exact (scaled_lt_of_nat_lt hnum).trans_le
    (hPointDyadic_lower hc hp hA hB)

end Gap6

#print axioms Gap6.analyticHCheck_sound
#print axioms Gap6.directHCheck_sound
