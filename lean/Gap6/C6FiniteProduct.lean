import Gap6.C6Euler
import Mathlib.Data.Finset.Sort

namespace Gap6

/-- The fixed inclusive cutoff used by the residual product checker. -/
def residualCutoff : ℕ := 2 ^ 22

/-- The fixed number of fractional binary digits used by the interval fold. -/
def residualBits : ℕ := 128

/-- The transparent common dyadic denominator `2^128`. -/
def residualScale : ℕ := 2 ^ residualBits

/-- The exact natural numerator of the cubic residual factor at an odd prime. -/
def residualFactorNum (p : ℕ) : ℕ := p ^ 3 * (p - 2)

/-- The exact natural denominator of the cubic residual factor at an odd prime. -/
def residualFactorDen (p : ℕ) : ℕ := (p - 1) ^ 3 * (p + 1)

/-- Positive natural ceiling division, expressed only with exact natural arithmetic. -/
def residualCeilDiv (a d : ℕ) : ℕ :=
  a / d + if a % d = 0 then 0 else 1

/-- A positive fixed-scale dyadic interval, represented by natural numerators. -/
structure ResidualDyadicInterval where
  lo : ℕ
  hi : ℕ
deriving DecidableEq, Repr

/-- The exact initial interval `[1, 1]` at the fixed dyadic scale. -/
def residualInitialInterval : ResidualDyadicInterval :=
  ⟨residualScale, residualScale⟩

/-- One outward-rounded multiplication by the normalized residual factor at `p`. -/
def residualIntervalStep (i : ResidualDyadicInterval) (p : ℕ) : ResidualDyadicInterval :=
  ⟨(i.lo * residualFactorNum p) / residualFactorDen p,
    residualCeilDiv (i.hi * residualFactorNum p) (residualFactorDen p)⟩

/-- Internally derived, sorted active odd primes in the half-open range `[lo, hi)`. -/
def residualPrimesInRange (lo hi : ℕ) : List ℕ :=
  ((Finset.Ico lo hi).filter (fun p => p.Prime ∧ 2 < p)).sort (· ≤ ·)

/-- The executable fixed-scale fold over all active odd primes in `[lo, hi)`. -/
def residualRangeFold (lo hi : ℕ) : ResidualDyadicInterval :=
  (residualPrimesInRange lo hi).foldl residualIntervalStep residualInitialInterval

/-- The prefix fold is the half-open range `[0, N + 1)`. -/
def residualPrefixFold (N : ℕ) : ResidualDyadicInterval :=
  residualRangeFold 0 (N + 1)

/-- The exact real rational represented by one active residual factor. -/
noncomputable def residualFactorReal (p : ℕ) : ℝ :=
  (residualFactorNum p : ℝ) / (residualFactorDen p : ℝ)

/-- The exact residual prime product over the half-open natural range `[lo, hi)`. -/
noncomputable def residualRangeProduct (lo hi : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Ico lo hi).filter (fun p => p.Prime ∧ 2 < p), residualFactor p

theorem residualFactorDen_pos {p : ℕ} (hp : 2 < p) : 0 < residualFactorDen p := by
  unfold residualFactorDen
  exact Nat.mul_pos (pow_pos (Nat.sub_pos_of_lt (by omega)) _) (by omega)

theorem residualFactorNum_pos {p : ℕ} (hp : 2 < p) : 0 < residualFactorNum p := by
  unfold residualFactorNum
  exact Nat.mul_pos (pow_pos (by omega) _) (Nat.sub_pos_of_lt hp)

theorem residualFactorReal_pos {p : ℕ} (hp : 2 < p) : 0 < residualFactorReal p := by
  unfold residualFactorReal
  exact div_pos (by exact_mod_cast residualFactorNum_pos hp)
    (by exact_mod_cast residualFactorDen_pos hp)

theorem residualFactorReal_eq_residualFactor {p : ℕ} (hpprime : p.Prime) (hp : 2 < p) :
    residualFactorReal p = residualFactor p := by
  have hden : ((residualFactorDen p : ℕ) : ℝ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast residualFactorDen_pos hp)
  unfold residualFactorReal residualFactor residualCorrection
  unfold residualFactorNum residualFactorDen
  simp only [hpprime, hp, and_self, if_true]
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [Nat.cast_add]
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    linarith
  have hpp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hden, hpm1, hpp1]
  ring

theorem residualNatDivCastLe (a d : ℕ) (_hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  exact Nat.cast_div_le

theorem residualNatCastLeCeilDiv (a d : ℕ) (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ (residualCeilDiv a d : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  have hnat : a ≤ residualCeilDiv a d * d := by
    unfold residualCeilDiv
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

theorem residualInitialInterval_sound :
    (residualInitialInterval.lo : ℝ) / residualScale ≤ 1 ∧
      (1 : ℝ) ≤ (residualInitialInterval.hi : ℝ) / residualScale := by
  unfold residualInitialInterval
  have hs : (0 : ℝ) < residualScale := by
    unfold residualScale residualBits
    positivity
  constructor <;> field_simp
  all_goals simp

theorem residualIntervalStep_sound {i : ResidualDyadicInterval} {P : ℝ} {p : ℕ}
    (hI : (i.lo : ℝ) / residualScale ≤ P ∧ P ≤ (i.hi : ℝ) / residualScale)
    (hp : 2 < p) :
    ((residualIntervalStep i p).lo : ℝ) / residualScale ≤ P * residualFactorReal p ∧
      P * residualFactorReal p ≤ ((residualIntervalStep i p).hi : ℝ) / residualScale := by
  have hs : (0 : ℝ) < residualScale := by
    unfold residualScale residualBits
    positivity
  have hd : 0 < residualFactorDen p := residualFactorDen_pos hp
  have hf : 0 < residualFactorReal p := residualFactorReal_pos hp
  constructor
  · calc
      ((residualIntervalStep i p).lo : ℝ) / residualScale =
          (((i.lo * residualFactorNum p) / residualFactorDen p : ℕ) : ℝ) /
            residualScale := rfl
      _ ≤ ((i.lo * residualFactorNum p : ℕ) : ℝ) /
            (residualFactorDen p : ℝ) / residualScale :=
        div_le_div_of_nonneg_right
          (residualNatDivCastLe _ _ hd) (by exact_mod_cast hs.le)
      _ = ((i.lo : ℝ) / residualScale) * residualFactorReal p := by
        unfold residualFactorReal
        push_cast
        field_simp
      _ ≤ P * residualFactorReal p := mul_le_mul_of_nonneg_right hI.1 hf.le
  · calc
      P * residualFactorReal p ≤ ((i.hi : ℝ) / residualScale) * residualFactorReal p :=
        mul_le_mul_of_nonneg_right hI.2 hf.le
      _ = ((i.hi * residualFactorNum p : ℕ) : ℝ) /
            (residualFactorDen p : ℝ) / residualScale := by
        unfold residualFactorReal
        push_cast
        field_simp
      _ ≤ (residualCeilDiv (i.hi * residualFactorNum p)
            (residualFactorDen p) : ℝ) / residualScale :=
        div_le_div_of_nonneg_right
          (residualNatCastLeCeilDiv _ _ hd) (by exact_mod_cast hs.le)
      _ = ((residualIntervalStep i p).hi : ℝ) / residualScale := rfl

theorem residualPrimesInRange_mem {lo hi p : ℕ}
    (hp : p ∈ residualPrimesInRange lo hi) :
    p.Prime ∧ 2 < p ∧ lo ≤ p ∧ p < hi := by
  unfold residualPrimesInRange at hp
  have hm : p ∈ (Finset.Ico lo hi).filter (fun p => p.Prime ∧ 2 < p) := by
    simpa using hp
  rcases Finset.mem_filter.mp hm with ⟨hmem, hactive⟩
  rcases Finset.mem_Ico.mp hmem with ⟨hlo, hhi⟩
  exact ⟨hactive.1, hactive.2, hlo, hhi⟩

theorem residualPrimesInRange_increasing (lo hi : ℕ) :
    (residualPrimesInRange lo hi).SortedLE := by
  exact (Finset.pairwise_sort _ _).sortedLE

theorem residualFold_sound (l : List ℕ) (hactive : ∀ p ∈ l, p.Prime ∧ 2 < p)
    {i : ResidualDyadicInterval} {P : ℝ}
    (hI : (i.lo : ℝ) / residualScale ≤ P ∧ P ≤ (i.hi : ℝ) / residualScale) :
    ((l.foldl residualIntervalStep i).lo : ℝ) / residualScale ≤
        P * (l.map residualFactorReal).prod ∧
      P * (l.map residualFactorReal).prod ≤
        ((l.foldl residualIntervalStep i).hi : ℝ) / residualScale := by
  induction l generalizing i P with
  | nil => simpa using hI
  | cons p l ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      have hp : 2 < p := (hactive p (by simp)).2
      have hstep := residualIntervalStep_sound hI hp
      have htail : ∀ q ∈ l, q.Prime ∧ 2 < q := fun q hq => hactive q (by simp [hq])
      have hind := ih htail hstep
      simpa [mul_assoc] using hind

theorem residualRangeProduct_eq_residualPrimes_product (lo hi : ℕ) :
    residualRangeProduct lo hi = ((residualPrimesInRange lo hi).map residualFactorReal).prod := by
  classical
  unfold residualRangeProduct residualPrimesInRange
  rw [← List.prod_toFinset residualFactorReal (Finset.sort_nodup _ _),
    Finset.sort_toFinset]
  apply Finset.prod_congr rfl
  intro p hp
  exact (residualFactorReal_eq_residualFactor (Finset.mem_filter.mp hp).2.1
    (Finset.mem_filter.mp hp).2.2).symm

theorem residualRangeFold_sound (lo hi : ℕ) :
    ((residualRangeFold lo hi).lo : ℝ) / residualScale ≤ residualRangeProduct lo hi ∧
      residualRangeProduct lo hi ≤ ((residualRangeFold lo hi).hi : ℝ) / residualScale := by
  unfold residualRangeFold
  have hactive : ∀ p ∈ residualPrimesInRange lo hi, p.Prime ∧ 2 < p :=
    fun p hp => ⟨(residualPrimesInRange_mem hp).1, (residualPrimesInRange_mem hp).2.1⟩
  have hfold := residualFold_sound (residualPrimesInRange lo hi) hactive residualInitialInterval_sound
  rw [residualRangeProduct_eq_residualPrimes_product lo hi]
  simpa using hfold

theorem residualPrefixFold_sound (N : ℕ) :
    ((residualPrefixFold N).lo : ℝ) / residualScale ≤ residualRangeProduct 0 (N + 1) ∧
      residualRangeProduct 0 (N + 1) ≤ ((residualPrefixFold N).hi : ℝ) / residualScale := by
  rw [residualPrefixFold]
  exact residualRangeFold_sound 0 (N + 1)

end Gap6
