import Gap6.LogPositiveBridge
import Gap6.Li2PositiveTerms
import Gap6.Li2TailCap

namespace Gap6

/-- The finite dyadic Li2 main part: reciprocal difference, logarithm of the
logarithm ratio, and the first `N` integrated Taylor terms. -/
def positiveDyadicLi2MainPart (a b : PositiveDyadic) (N : ℕ) : PositiveDyadic :=
  positiveDyadicAdd
    (positiveDyadicAdd (positiveDyadicSub (positiveDyadicInv a) (positiveDyadicInv b))
      (logRatioPositiveDyadicNonneg a b 41)
    )
    (positiveDyadicLi2Prefix a b N)

/-- The real finite main part represented by `positiveDyadicLi2MainPart`. -/
noncomputable def li2FiniteMainValue (a b : ℝ) (N : ℕ) : ℝ :=
  a⁻¹ - b⁻¹ + Real.log (b / a) +
    ∑ n ∈ Finset.range N, li2IntegratedSeriesTerm a b n

theorem positiveDyadicLi2MainPart_sound {a b : PositiveDyadic} {ar br : ℝ}
    (ha : a.Sound ar) (hb : b.Sound br)
    (haLo : 0 < a.lo) (hbLo : 0 < b.lo)
    (har : 0 < ar) (hbr : 0 < br) (hab : ar ≤ br)
    (N : ℕ) :
    (positiveDyadicLi2MainPart a b N).Sound (li2FiniteMainValue ar br N) := by
  have hInvA := positiveDyadicInv_sound ha haLo har
  have hInvB := positiveDyadicInv_sound hb hbLo hbr
  have hInvOrder : br⁻¹ ≤ ar⁻¹ := (inv_le_inv₀ hbr har).2 hab
  have hInvDiff := positiveDyadicSub_sound hInvA hInvB hInvOrder
  have hRatio := logRatioPositiveDyadicNonneg_sound (N := 41) ha hb haLo hbLo hab
  have hPrefix := positiveDyadicLi2Prefix_sound ha hb har.le hab N
  have hFirst := positiveDyadicAdd_sound hInvDiff hRatio
  have hAll := positiveDyadicAdd_sound hFirst hPrefix
  simpa [positiveDyadicLi2MainPart, li2FiniteMainValue] using hAll

/-- Dyadic main-part interval at a natural point, using the fixed 41-term
logarithm evaluator and a caller-selected Li2 prefix length. -/
def li2PointDyadicBase (x N : ℕ) : PositiveDyadic :=
  positiveDyadicLi2MainPart (logNatPositiveDyadic 2 41)
    (logNatPositiveDyadic x 41) N

theorem li2PointDyadicBase_sound {x N : ℕ} (hx : 2 ≤ x)
    (hAlo : 0 < (logNatPositiveDyadic 2 41).lo)
    (hBlo : 0 < (logNatPositiveDyadic x 41).lo) :
    (li2PointDyadicBase x N).Sound
      (li2FiniteMainValue (Real.log 2) (Real.log x) N) := by
  have hA := logNatPositiveDyadic_sound (x := 2) (N := 41) (by omega)
  have hB := logNatPositiveDyadic_sound (x := x) (N := 41) (by omega)
  have hApos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBpos : 0 < Real.log x := lt_of_lt_of_le hApos
    (Real.log_le_log (by norm_num) (by exact_mod_cast hx))
  have hAB : Real.log 2 ≤ Real.log x :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hx)
  exact positiveDyadicLi2MainPart_sound hA hB hAlo hBlo hApos hBpos hAB N

private theorem li2FiniteMainValue_eq_seriesMain {x N : ℕ} (hx : 2 ≤ x) :
    li2FiniteMainValue (Real.log 2) (Real.log x) N =
      (Real.log 2)⁻¹ - (Real.log x)⁻¹ +
        (Real.log (Real.log x) - Real.log (Real.log 2)) +
        ∑ n ∈ Finset.range N,
          li2IntegratedSeriesTerm (Real.log 2) (Real.log x) n := by
  unfold li2FiniteMainValue
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx : 0 < Real.log x := lt_of_lt_of_le hlog2
    (Real.log_le_log (by norm_num) (by exact_mod_cast hx))
  rw [Real.log_div (ne_of_gt hlogx) (ne_of_gt hlog2)]

private theorem li2PointDyadic_decomposition {x N : ℕ} (hx : 2 ≤ x) :
    li2 (x : ℝ) = li2FiniteMainValue (Real.log 2) (Real.log x) N +
      ∑' k : ℕ, li2IntegratedSeriesTerm (Real.log 2) (Real.log x) (N + k) := by
  have hrem := li2_eq_log_series_finite_remainder
    (x := (x : ℝ)) (by exact_mod_cast hx) N
  have hmain := li2FiniteMainValue_eq_seriesMain (x := x) (N := N) hx
  rw [hrem.1, hmain]

/-- The certified lower endpoint of the finite dyadic main part is below the
integral-defined `li2` value; the omitted exact series tail is
nonnegative by the finite-remainder theorem. -/
theorem li2PointDyadic_lower {x N : ℕ} (hx : 2 ≤ x)
    (hAlo : 0 < (logNatPositiveDyadic 2 41).lo)
    (hBlo : 0 < (logNatPositiveDyadic x 41).lo) :
    ((li2PointDyadicBase x N).lo : ℝ) / residualScale ≤ li2 (x : ℝ) := by
  have hbase := li2PointDyadicBase_sound (x := x) (N := N) hx hAlo hBlo
  have hrem := li2_eq_log_series_finite_remainder
    (x := (x : ℝ)) (by exact_mod_cast hx) N
  have hdecomp := li2PointDyadic_decomposition (x := x) (N := N) hx
  have htail : 0 ≤
      ∑' k : ℕ, li2IntegratedSeriesTerm (Real.log 2) (Real.log x) (N + k) := hrem.2.1
  calc
    ((li2PointDyadicBase x N).lo : ℝ) / residualScale ≤
        li2FiniteMainValue (Real.log 2) (Real.log x) N := hbase.1
    _ ≤ li2FiniteMainValue (Real.log 2) (Real.log x) N +
        ∑' k : ℕ, li2IntegratedSeriesTerm (Real.log 2) (Real.log x) (N + k) := by
      linarith
    _ = li2 (x : ℝ) := hdecomp.symm

/-- A separate upper enclosure when a caller supplies an explicit real cap
`B` for `log x`. The analytic tail theorem controls the omitted series. -/
theorem li2PointDyadic_upper_of_log_cap {x N : ℕ} (hx : 2 ≤ x)
    (hAlo : 0 < (logNatPositiveDyadic 2 41).lo)
    (hBlo : 0 < (logNatPositiveDyadic x 41).lo)
    {B : ℝ} (hB : 0 ≤ B) (hlog : Real.log x ≤ B) :
    li2 (x : ℝ) ≤
      ((li2PointDyadicBase x N).hi : ℝ) / residualScale +
        (B ^ (N + 1) * (x : ℝ)) / (Nat.factorial (N + 2) : ℝ) := by
  have hbase := li2PointDyadicBase_sound (x := x) (N := N) hx hAlo hBlo
  have htail := li2_series_tail_le_of_log_le (x := (x : ℝ)) (B := B)
    (by exact_mod_cast hx) hB hlog N
  have hdecomp := li2PointDyadic_decomposition (x := x) (N := N) hx
  calc
    li2 (x : ℝ) = li2FiniteMainValue (Real.log 2) (Real.log x) N +
        ∑' k : ℕ, li2IntegratedSeriesTerm (Real.log 2) (Real.log x) (N + k) := hdecomp
    _ ≤ ((li2PointDyadicBase x N).hi : ℝ) / residualScale +
          (B ^ (N + 1) * (x : ℝ)) / (Nat.factorial (N + 2) : ℝ) :=
      add_le_add hbase.2 htail

end Gap6

#print axioms Gap6.positiveDyadicLi2MainPart_sound
#print axioms Gap6.li2PointDyadicBase_sound
#print axioms Gap6.li2PointDyadic_lower
#print axioms Gap6.li2PointDyadic_upper_of_log_cap
