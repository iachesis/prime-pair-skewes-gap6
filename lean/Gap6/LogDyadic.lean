import Gap6.LogBounds
import Mathlib.Algebra.BigOperators.Field

namespace Gap6

def logDyadicScale : ℕ := 2 ^ 128
def logDyadicTerms : ℕ := 41

def logCeilDiv (a d : ℕ) : ℕ := a / d + if a % d = 0 then 0 else 1

structure LogDyadicInterval where
  lo : ℕ
  hi : ℕ
deriving DecidableEq, Repr

def logTermNumerator (A _D j : ℕ) : ℕ :=
  2 * logDyadicScale * A ^ (2 * j + 1)

def logTermDenominator (_A D j : ℕ) : ℕ :=
  (2 * j + 1) * D ^ (2 * j + 1)

def logTermLower (A D j : ℕ) : ℕ :=
  logTermNumerator A D j / logTermDenominator A D j

def logTermUpper (A D j : ℕ) : ℕ :=
  logCeilDiv (logTermNumerator A D j) (logTermDenominator A D j)

def logPrefixDyadic (A D N : ℕ) : LogDyadicInterval :=
  ⟨(Finset.range N).sum (logTermLower A D),
    (Finset.range N).sum (logTermUpper A D)⟩

def logTailNumerator (A D N : ℕ) : ℕ :=
  2 * logDyadicScale * A ^ (2 * N + 1) * D ^ 2

def logTailDenominator (A D N : ℕ) : ℕ :=
  D ^ (2 * N + 1) * (D ^ 2 - A ^ 2)

def logTailUpper (A D N : ℕ) : ℕ :=
  logCeilDiv (logTailNumerator A D N) (logTailDenominator A D N)

def logLocalDyadic (A D N : ℕ) : LogDyadicInterval :=
  let p := logPrefixDyadic A D N
  ⟨p.lo, p.hi + logTailUpper A D N⟩

def logTwoDyadic (N : ℕ) : LogDyadicInterval := logLocalDyadic 1 3 N

def logNatDyadic (x N : ℕ) : LogDyadicInterval :=
  let k := x.log2
  let p := 2 ^ k
  let loc := logLocalDyadic (x - p) (x + p) N
  let two := logTwoDyadic N
  ⟨k * two.lo + loc.lo, k * two.hi + loc.hi⟩

theorem logCeilDiv_sound (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / d ≤ logCeilDiv a d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  have hnat : a ≤ logCeilDiv a d * d := by
    unfold logCeilDiv
    by_cases hmod : a % d = 0
    · simp only [hmod, ↓reduceIte, add_zero]
      calc
        a = a / d * d + a % d := (Nat.div_add_mod' a d).symm
        _ ≤ a / d * d := by simp [hmod]
    · simp only [hmod, ↓reduceIte]
      have hlt : a % d < d := Nat.mod_lt _ hd
      calc
        a = a / d * d + a % d := (Nat.div_add_mod' a d).symm
        _ ≤ a / d * d + d := Nat.add_le_add_left hlt.le _
        _ = (a / d + 1) * d := by ring
  exact_mod_cast hnat

private theorem logTermDenominator_pos {A D j : ℕ} (hD : 0 < D) :
    0 < logTermDenominator A D j := by
  unfold logTermDenominator
  positivity

private theorem logTerm_rational_eq {A D j : ℕ} (hD : 0 < D) :
    (logTermNumerator A D j : ℝ) / logTermDenominator A D j =
      logDyadicScale * logSeriesTerm ((A : ℝ) / D) j := by
  unfold logTermNumerator logTermDenominator logSeriesTerm
  push_cast
  have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  rw [div_pow]
  field_simp [hDreal, pow_ne_zero _ hDreal]

private theorem logTerm_interval_sound {A D j : ℕ} (hD : 0 < D) :
    (logTermLower A D j : ℝ) / logDyadicScale ≤
        logSeriesTerm ((A : ℝ) / D) j ∧
      logSeriesTerm ((A : ℝ) / D) j ≤
        (logTermUpper A D j : ℝ) / logDyadicScale := by
  have hd : 0 < logTermDenominator A D j := logTermDenominator_pos hD
  have hs : (0 : ℝ) < logDyadicScale := by unfold logDyadicScale; positivity
  have hlo : ((logTermNumerator A D j / logTermDenominator A D j : ℕ) : ℝ) ≤
      (logTermNumerator A D j : ℝ) / logTermDenominator A D j := Nat.cast_div_le
  have hhi := logCeilDiv_sound (logTermNumerator A D j)
    (logTermDenominator A D j) hd
  have heq := logTerm_rational_eq (A := A) (D := D) (j := j) hD
  constructor
  · have hlo' : ((logTermLower A D j : ℕ) : ℝ) ≤
        (logTermNumerator A D j : ℝ) / logTermDenominator A D j := by exact_mod_cast hlo
    calc
      (logTermLower A D j : ℝ) / logDyadicScale ≤
          ((logTermNumerator A D j : ℝ) / logTermDenominator A D j) /
            logDyadicScale := div_le_div_of_nonneg_right hlo' hs.le
      _ = logSeriesTerm ((A : ℝ) / D) j := by
        rw [heq]
        field_simp
  · have hhi' : (logTermNumerator A D j : ℝ) / logTermDenominator A D j ≤
        (logTermUpper A D j : ℝ) := by exact_mod_cast hhi
    calc
      logSeriesTerm ((A : ℝ) / D) j =
          ((logTermNumerator A D j : ℝ) / logTermDenominator A D j) /
            logDyadicScale := by
        rw [heq]
        field_simp
      _ ≤ (logTermUpper A D j : ℝ) / logDyadicScale :=
        div_le_div_of_nonneg_right hhi' hs.le

private theorem logPrefixDyadic_sound {A D N : ℕ} (hD : 0 < D) :
    (logPrefixDyadic A D N).lo / logDyadicScale ≤
        logSeriesPrefix ((A : ℝ) / D) N ∧
      logSeriesPrefix ((A : ℝ) / D) N ≤
        (logPrefixDyadic A D N).hi / logDyadicScale := by
  have hs : (0 : ℝ) < logDyadicScale := by unfold logDyadicScale; positivity
  constructor
  · unfold logPrefixDyadic logSeriesPrefix
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    exact (logTerm_interval_sound hD (j := j)).1
  · unfold logPrefixDyadic logSeriesPrefix
    rw [Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro j hj
    exact (logTerm_interval_sound hD (j := j)).2

private theorem logTailDenominator_pos {A D N : ℕ} (hD : 0 < D)
    (hAD : A < D) : 0 < logTailDenominator A D N := by
  unfold logTailDenominator
  apply Nat.mul_pos
  · positivity
  · exact Nat.sub_pos_of_lt (by nlinarith [hAD])

private theorem logTail_rational_eq {A D N : ℕ} (hD : 0 < D)
    (hAD : A < D) :
    (logTailNumerator A D N : ℝ) / logTailDenominator A D N =
      logDyadicScale *
        (2 * ((A : ℝ) / D) * (((A : ℝ) / D) ^ 2) ^ N /
          (1 - ((A : ℝ) / D) ^ 2)) := by
  unfold logTailNumerator logTailDenominator
  push_cast
  have hDreal : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hD)
  have hdiff : (D : ℝ) ^ 2 - (A : ℝ) ^ 2 ≠ 0 := by
    have hA : (A : ℝ) < D := by exact_mod_cast hAD
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
    nlinarith
  have hsq : A ^ 2 < D ^ 2 := by nlinarith [hAD]
  rw [Nat.cast_sub hsq.le]
  rw [show (((A : ℝ) / D) ^ 2) ^ N = ((A : ℝ) / D) ^ (2 * N) by rw [← pow_mul]]
  rw [div_pow]
  field_simp [hDreal, hdiff, pow_ne_zero _ hDreal]
  push_cast
  ring

private theorem logLocalSeries_sound {A D N : ℕ} (hD : 0 < D)
    (hA : A < D) :
    (logLocalDyadic A D N).lo / logDyadicScale ≤
        logSeriesPrefix ((A : ℝ) / D) N ∧
      logSeriesPrefix ((A : ℝ) / D) N +
          2 * ((A : ℝ) / D) * (((A : ℝ) / D) ^ 2) ^ N /
            (1 - ((A : ℝ) / D) ^ 2) ≤
        (logLocalDyadic A D N).hi / logDyadicScale := by
  have hp := logPrefixDyadic_sound (A := A) (D := D) (N := N) hD
  have ht := logCeilDiv_sound (logTailNumerator A D N)
    (logTailDenominator A D N) (logTailDenominator_pos hD hA)
  have heq := logTail_rational_eq (A := A) (D := D) (N := N) hD hA
  have hs : (0 : ℝ) < logDyadicScale := by unfold logDyadicScale; positivity
  have ht' :
      2 * ((A : ℝ) / D) * (((A : ℝ) / D) ^ 2) ^ N /
          (1 - ((A : ℝ) / D) ^ 2) ≤
        (logTailUpper A D N : ℝ) / logDyadicScale := by
    calc
      2 * ((A : ℝ) / D) * (((A : ℝ) / D) ^ 2) ^ N /
            (1 - ((A : ℝ) / D) ^ 2) =
          ((logTailNumerator A D N : ℝ) / logTailDenominator A D N) /
            logDyadicScale := by rw [heq]; field_simp
      _ ≤ (logTailUpper A D N : ℝ) / logDyadicScale :=
        div_le_div_of_nonneg_right (by exact_mod_cast ht) hs.le
  constructor
  · unfold logLocalDyadic
    exact hp.1
  · unfold logLocalDyadic
    have hsum := add_le_add hp.2 ht'
    simpa [LogDyadicInterval.mk.injEq, add_div] using hsum

private theorem logTwoDyadic_sound (N : ℕ) :
    (logTwoDyadic N).lo / logDyadicScale ≤ Real.log 2 ∧
      Real.log 2 ≤ (logTwoDyadic N).hi / logDyadicScale := by
  have hlocal := log_one_add_bounds (a := (1 : ℝ)) (by norm_num) (by norm_num) N
  have hseries := logLocalSeries_sound (A := 1) (D := 3) (N := N)
    (by norm_num) (by norm_num)
  have hpref : logSeriesPrefix ((1 : ℝ) / 3) N =
      logSeriesPrefix ((1 : ℝ) / (1 + 2)) N := by norm_num
  norm_num at hseries
  have hlocal' : logSeriesPrefix ((1 : ℝ) / 3) N ≤ Real.log 2 ∧
      Real.log 2 ≤ logSeriesPrefix ((1 : ℝ) / 3) N +
        2 * ((1 : ℝ) / 3) * (((1 : ℝ) / 3) ^ 2) ^ N /
          (1 - ((1 : ℝ) / 3) ^ 2) := by
    norm_num at hlocal ⊢
    exact hlocal
  constructor
  · have := hseries.1.trans hlocal'.1
    simpa [logTwoDyadic, logLocalDyadic] using this
  · have hlocalUpper :
        Real.log 2 ≤ logSeriesPrefix ((1 : ℝ) / 3) N +
          (2 / 3) * ((1 : ℝ) / 9) ^ N / ((8 : ℝ) / 9) := by
      calc
        Real.log 2 ≤ logSeriesPrefix ((1 : ℝ) / 3) N +
            2 * ((1 : ℝ) / 3) * (((1 : ℝ) / 3) ^ 2) ^ N /
              (1 - ((1 : ℝ) / 3) ^ 2) := hlocal'.2
        _ = logSeriesPrefix ((1 : ℝ) / 3) N +
            (2 / 3) * ((1 : ℝ) / 9) ^ N / ((8 : ℝ) / 9) := by ring
    have := hlocalUpper.trans hseries.2
    simpa [logTwoDyadic, logLocalDyadic] using this

private theorem logRangeRatio_eq {x p A D : ℕ} (hp : p ≤ x)
    (hpos : 0 < p) (hA : A = x - p) (hD : D = x + p) :
    (((x : ℝ) / p - 1) / (((x : ℝ) / p - 1) + 2)) = (A : ℝ) / D := by
  subst A
  subst D
  have hpR : (0 : ℝ) < p := by exact_mod_cast hpos
  have hden : (x : ℝ) + (p : ℝ) ≠ 0 := by positivity
  push_cast
  rw [Nat.cast_sub hp]
  field_simp [hpR, hden]
  calc
    _ = ((x : ℝ) ^ 2 - (p : ℝ) ^ 2) * ((x : ℝ) + p)⁻¹ := by ring
    _ = ((x : ℝ) - p) * ((x : ℝ) + p) * ((x : ℝ) + p)⁻¹ := by congr 1 <;> ring
    _ = (x : ℝ) - p := by field_simp [hden]

/-- Soundness of the executable fixed-scale enclosure for every positive
natural input. -/
theorem logNatDyadic_sound {x N : ℕ} (hx : 0 < x) :
    (logNatDyadic x N).lo / logDyadicScale ≤ Real.log x ∧
      Real.log x ≤ (logNatDyadic x N).hi / logDyadicScale := by
  let k := x.log2
  let p := 2 ^ k
  let A := x - p
  let D := x + p
  have hbr : p ≤ x ∧ x < 2 ^ (k + 1) := by
    dsimp [p, k]
    exact ⟨Nat.log2_self_le (Nat.ne_of_gt hx), Nat.lt_log2_self⟩
  have hp : 0 < p := by dsimp [p]; positivity
  have hD : 0 < D := by dsimp [D]; omega
  have hA : A < D := by dsimp [A, D]; omega
  have hratio : (A : ℝ) / D ≤ 1 / 3 := by
    dsimp [A, D]
    rw [div_le_iff₀ (by exact_mod_cast hD)]
    have hnat : 3 * (x - p) ≤ x + p := by omega
    have hsub : ((x - p : ℕ) : ℝ) = (x : ℝ) - p := by
      rw [Nat.cast_sub hbr.1]
    have hnatR : (3 : ℝ) * ((x : ℝ) - p) ≤ (x : ℝ) + p := by
      rw [← hsub]
      exact_mod_cast hnat
    norm_num
    nlinarith [hnatR]
  have hlocal := logLocalSeries_sound (A := A) (D := D) (N := N) hD hA
  have htwo := logTwoDyadic_sound N
  have hlog := log_nat_range_bounds hbr.1 hbr.2.le N
  have hpCast : (p : ℝ) = (2 : ℝ) ^ k := by
    dsimp [p]
    push_cast
    rfl
  have hratio' :
      (((x : ℝ) / p - 1) / (((x : ℝ) / p - 1) + 2)) = (A : ℝ) / D := by
    apply logRangeRatio_eq hbr.1 hp rfl rfl
  have hs : (0 : ℝ) < logDyadicScale := by unfold logDyadicScale; positivity
  rw [← hpCast] at hlog
  rw [hratio'] at hlog
  constructor
  · have hsum0 := add_le_add
      (mul_le_mul_of_nonneg_left htwo.1 (by positivity : (0 : ℝ) ≤ k))
      hlocal.1
    have hsum :
        (k : ℝ) * ((logTwoDyadic N).lo : ℝ) / logDyadicScale +
            (logLocalDyadic A D N).lo / logDyadicScale ≤
          (k : ℝ) * Real.log 2 + logSeriesPrefix ((A : ℝ) / D) N := by
      calc
        _ = (k : ℝ) * ((logTwoDyadic N).lo : ℝ) / logDyadicScale +
              (logLocalDyadic A D N).lo / logDyadicScale := by ring
        _ ≤ _ := by simpa [mul_div_assoc] using hsum0
    have hsum' :
        ((k * (logTwoDyadic N).lo + (logLocalDyadic A D N).lo : ℕ) : ℝ) /
            logDyadicScale ≤
          (k : ℝ) * Real.log 2 + logSeriesPrefix ((A : ℝ) / D) N := by
      have hleft :
          ((k * (logTwoDyadic N).lo + (logLocalDyadic A D N).lo : ℕ) : ℝ) /
              logDyadicScale =
            (k : ℝ) * ((logTwoDyadic N).lo : ℝ) / logDyadicScale +
              (logLocalDyadic A D N).lo / logDyadicScale := by
        push_cast
        ring
      rw [hleft]
      exact hsum
    simpa [logNatDyadic, k, p, A, D] using hsum'.trans hlog.1
  · have hsum0 := add_le_add
      (mul_le_mul_of_nonneg_left htwo.2 (by positivity : (0 : ℝ) ≤ k))
      hlocal.2
    have hsum :
        (k : ℝ) * Real.log 2 +
            logSeriesPrefix ((A : ℝ) / D) N +
              2 * ((A : ℝ) / D) * (((A : ℝ) / D) ^ 2) ^ N /
                (1 - ((A : ℝ) / D) ^ 2) ≤
          (k : ℝ) * ((logTwoDyadic N).hi : ℝ) / logDyadicScale +
            (logLocalDyadic A D N).hi / logDyadicScale := by
      simpa [add_assoc, mul_div_assoc] using hsum0
    have hsum' :
        (k : ℝ) * Real.log 2 +
            logSeriesPrefix ((A : ℝ) / D) N +
              2 * ((A : ℝ) / D) * (((A : ℝ) / D) ^ 2) ^ N /
                (1 - ((A : ℝ) / D) ^ 2) ≤
          ((k * (logTwoDyadic N).hi + (logLocalDyadic A D N).hi : ℕ) : ℝ) /
            logDyadicScale := by
      have hright :
          ((k * (logTwoDyadic N).hi + (logLocalDyadic A D N).hi : ℕ) : ℝ) /
              logDyadicScale =
            (k : ℝ) * ((logTwoDyadic N).hi : ℝ) / logDyadicScale +
              (logLocalDyadic A D N).hi / logDyadicScale := by
        push_cast
        ring
      rw [hright]
      exact hsum
    simpa [logNatDyadic, k, p, A, D] using hlog.2.trans hsum'

/-- Propagate positive interval bounds through `log (b / a)`. This is the
ordinary monotonicity step used when the inner logarithms have already been
enclosed by fixed-scale integer endpoints. -/
theorem log_div_interval_bounds {bLo b bHi aLo a aHi : ℝ}
    (hbLo : 0 < bLo) (hbLoB : bLo ≤ b) (hbBHi : b ≤ bHi)
    (haLo : 0 < aLo) (haLoA : aLo ≤ a) (haAHi : a ≤ aHi) :
    Real.log bLo - Real.log aHi ≤ Real.log (b / a) ∧
      Real.log (b / a) ≤ Real.log bHi - Real.log aLo := by
  have hb : 0 < b := lt_of_lt_of_le hbLo hbLoB
  have ha : 0 < a := lt_of_lt_of_le haLo haLoA
  have hbl := Real.log_le_log hbLo hbLoB
  have hbh := Real.log_le_log hb hbBHi
  have hal := Real.log_le_log haLo haLoA
  have hah := Real.log_le_log ha haAHi
  rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
  constructor <;> linarith

example : logTermDenominator 1 3 0 = 3 := by
  norm_num [logTermDenominator]

end Gap6
