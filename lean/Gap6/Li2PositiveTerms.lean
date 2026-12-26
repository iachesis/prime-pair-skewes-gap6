import Gap6.Li2Series
import Gap6.PositiveDyadic

namespace Gap6

/-- Fixed-scale enclosure for the natural power `x^n`. -/
def positiveDyadicPow (x : PositiveDyadic) : ℕ → PositiveDyadic
  | 0 => positiveDyadicFromNat 1
  | n + 1 => positiveDyadicMul (positiveDyadicPow x n) x

theorem positiveDyadicPow_sound {x : PositiveDyadic} {v : ℝ}
    (hx : x.Sound v) (n : ℕ) :
    (positiveDyadicPow x n).Sound (v ^ n) := by
  induction n with
  | zero =>
      simpa [positiveDyadicPow] using positiveDyadicFromNat_sound 1
  | succ n ih =>
      have hmul := positiveDyadicMul_sound ih hx
      simpa [positiveDyadicPow, pow_succ] using hmul

/-- One Taylor term from intervals already enclosing the required powers. -/
def positiveDyadicLi2TermFromPowers (ap bp : PositiveDyadic) (n : ℕ) : PositiveDyadic :=
  let numerator := positiveDyadicSub bp ap
  let denominator := (n + 1) * Nat.factorial (n + 2)
  ⟨numerator.lo / denominator, residualCeilDiv numerator.hi denominator⟩

theorem positiveDyadicLi2TermFromPowers_sound {ap bp : PositiveDyadic} {av bv : ℝ}
    (ha : ap.Sound av) (hb : bp.Sound bv) (horder : av ≤ bv)
    (n : ℕ) :
    (positiveDyadicLi2TermFromPowers ap bp n).Sound
      ((bv - av) / ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ))) := by
  have hnum := positiveDyadicSub_sound hb ha horder
  let den : ℕ := (n + 1) * Nat.factorial (n + 2)
  have hdenN : 0 < den := by
    dsimp [den]
    exact Nat.mul_pos (by omega) (Nat.factorial_pos _)
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hdenN
  have hs : (0 : ℝ) < residualScale := by exact_mod_cast residualScale_pos
  have hval : ((den : ℕ) : ℝ) =
      ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ)) := by
    simp [den, Nat.cast_mul, Nat.cast_add]
  constructor
  · dsimp [PositiveDyadic.Sound, positiveDyadicLi2TermFromPowers]
    calc
      (((positiveDyadicSub bp ap).lo / den : ℕ) : ℝ) / residualScale ≤
          (((positiveDyadicSub bp ap).lo : ℝ) / den) / residualScale := by
        exact div_le_div_of_nonneg_right
          (residualNatDivCastLe _ _ hdenN) hs.le
      _ = (((positiveDyadicSub bp ap).lo : ℝ) / residualScale) / den := by
        field_simp
      _ ≤ (bv - av) / den :=
        div_le_div_of_nonneg_right hnum.1 hdenR.le
      _ = (bv - av) / ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ)) := by
        rw [hval]
  · dsimp [PositiveDyadic.Sound, positiveDyadicLi2TermFromPowers]
    calc
      (bv - av) / ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ)) =
          (bv - av) / den := by rw [hval]
      _ ≤ (((positiveDyadicSub bp ap).hi : ℝ) / residualScale) / den :=
        div_le_div_of_nonneg_right hnum.2 hdenR.le
      _ = (((positiveDyadicSub bp ap).hi : ℝ) / den) / residualScale := by
        field_simp
      _ ≤ (residualCeilDiv (positiveDyadicSub bp ap).hi den : ℝ) /
          residualScale := by
        exact div_le_div_of_nonneg_right
          (residualNatCastLeCeilDiv _ _ hdenN) hs.le

/-- Interval enclosure of one exact integrated Li2 Taylor term. -/
def positiveDyadicLi2Term (a b : PositiveDyadic) (n : ℕ) : PositiveDyadic :=
  positiveDyadicLi2TermFromPowers
    (positiveDyadicPow a (n + 1)) (positiveDyadicPow b (n + 1)) n

theorem positiveDyadicLi2Term_sound {a b : PositiveDyadic} {ar br : ℝ}
    (ha : a.Sound ar) (hb : b.Sound br) (har : 0 ≤ ar) (hab : ar ≤ br)
    (n : ℕ) :
    (positiveDyadicLi2Term a b n).Sound (li2IntegratedSeriesTerm ar br n) := by
  have hpa := positiveDyadicPow_sound ha (n + 1)
  have hpb := positiveDyadicPow_sound hb (n + 1)
  have hporder : ar ^ (n + 1) ≤ br ^ (n + 1) :=
    pow_le_pow_left₀ har hab _
  have hterm := positiveDyadicLi2TermFromPowers_sound hpa hpb hporder n
  simpa [positiveDyadicLi2Term, li2IntegratedSeriesTerm] using hterm

/-- Reusable state for an incremental finite Li2 series evaluation. -/
structure PositiveDyadicLi2State where
  aPower : PositiveDyadic
  bPower : PositiveDyadic
  sumInterval : PositiveDyadic

/-- Initial state: first powers and the empty partial sum. -/
def positiveDyadicLi2StateInit (a b : PositiveDyadic) : PositiveDyadicLi2State :=
  ⟨a, b, positiveDyadicFromNat 0⟩

/-- Advance the powers and add the term for the current exponent index. -/
def positiveDyadicLi2StateStep (s : PositiveDyadicLi2State)
    (a b : PositiveDyadic) (n : ℕ) : PositiveDyadicLi2State :=
  ⟨positiveDyadicMul s.aPower a,
    positiveDyadicMul s.bPower b,
    positiveDyadicAdd s.sumInterval (positiveDyadicLi2TermFromPowers s.aPower s.bPower n)⟩

/-- Incrementally compute the first `N` terms, with linear rather than quadratic power work. -/
def positiveDyadicLi2StateRun (a b : PositiveDyadic) : ℕ → PositiveDyadicLi2State
  | 0 => positiveDyadicLi2StateInit a b
  | n + 1 => positiveDyadicLi2StateStep (positiveDyadicLi2StateRun a b n) a b n

/-- The fixed-scale interval for the first `N` nonnegative integrated Li2 terms. -/
def positiveDyadicLi2Prefix (a b : PositiveDyadic) (N : ℕ) : PositiveDyadic :=
  (positiveDyadicLi2StateRun a b N).sumInterval

theorem positiveDyadicLi2StateRun_sound {a b : PositiveDyadic} {ar br : ℝ}
    (ha : a.Sound ar) (hb : b.Sound br) (har : 0 ≤ ar) (hab : ar ≤ br)
    (N : ℕ) :
    (positiveDyadicLi2StateRun a b N).aPower.Sound (ar ^ (N + 1)) ∧
      (positiveDyadicLi2StateRun a b N).bPower.Sound (br ^ (N + 1)) ∧
      (positiveDyadicLi2StateRun a b N).sumInterval.Sound
        (∑ n ∈ Finset.range N, li2IntegratedSeriesTerm ar br n) := by
  induction N with
  | zero =>
      constructor
      · simpa [positiveDyadicLi2StateRun, positiveDyadicLi2StateInit, pow_one] using ha
      constructor
      · simpa [positiveDyadicLi2StateRun, positiveDyadicLi2StateInit, pow_one] using hb
      · simpa [positiveDyadicLi2StateRun, positiveDyadicLi2StateInit] using
          positiveDyadicFromNat_sound 0
  | succ N ih =>
      have hterm := positiveDyadicLi2TermFromPowers_sound ih.1 ih.2.1
        (pow_le_pow_left₀ har hab _) N
      have hsum := positiveDyadicAdd_sound ih.2.2 hterm
      have hapow := positiveDyadicMul_sound ih.1 ha
      have hbpow := positiveDyadicMul_sound ih.2.1 hb
      constructor
      · simpa [positiveDyadicLi2StateRun, positiveDyadicLi2StateStep,
          pow_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hapow
      constructor
      · simpa [positiveDyadicLi2StateRun, positiveDyadicLi2StateStep,
          pow_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hbpow
      · simpa [positiveDyadicLi2StateRun, positiveDyadicLi2StateStep,
          Finset.sum_range_succ, li2IntegratedSeriesTerm] using hsum

theorem positiveDyadicLi2Prefix_sound {a b : PositiveDyadic} {ar br : ℝ}
    (ha : a.Sound ar) (hb : b.Sound br) (har : 0 ≤ ar) (hab : ar ≤ br)
    (N : ℕ) :
    (positiveDyadicLi2Prefix a b N).Sound
      (∑ n ∈ Finset.range N, li2IntegratedSeriesTerm ar br n) := by
  exact (positiveDyadicLi2StateRun_sound ha hb har hab N).2.2

end Gap6

#print axioms Gap6.positiveDyadicPow_sound
#print axioms Gap6.positiveDyadicLi2TermFromPowers_sound
#print axioms Gap6.positiveDyadicLi2Term_sound
#print axioms Gap6.positiveDyadicLi2StateRun_sound
#print axioms Gap6.positiveDyadicLi2Prefix_sound
