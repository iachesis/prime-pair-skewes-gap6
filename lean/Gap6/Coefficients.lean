import Gap6.Definitions
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace Gap6

noncomputable def ctpFactor (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then
    1 - 1 / ((n : ℝ) - 1) ^ 2
  else
    1

noncomputable def Ctp : ℝ :=
  ∏' n : ℕ, ctpFactor n

def oddPrimeDivisors (h : ℕ) : Finset ℕ :=
  (Nat.primesLE h).filter fun q => 2 < q ∧ q ∣ h

noncomputable def C (h : ℕ) : ℝ :=
  2 * Ctp * ∏ q ∈ oddPrimeDivisors h,
    ((q : ℝ) - 1) / ((q : ℝ) - 2)

/-- The additive perturbation of the neutral factor. -/
noncomputable def ctpU (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then
    -1 / ((n : ℝ) - 1) ^ 2
  else
    0

theorem ctpFactor_eq_one_add_ctpU (n : ℕ) : ctpFactor n = 1 + ctpU n := by
  simp only [ctpFactor, ctpU]
  split_ifs <;> ring

theorem ctpFactor_pos (n : ℕ) : 0 < ctpFactor n := by
  unfold ctpFactor
  split_ifs with hn
  · have hn' : 2 < (n : ℝ) := by exact_mod_cast hn.2
    have hbase : 1 < (n : ℝ) - 1 := by linarith
    have hden : 0 < ((n : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hden_gt_one : 1 < ((n : ℝ) - 1) ^ 2 := by nlinarith
    rw [sub_pos]
    exact (div_lt_one₀ hden).mpr hden_gt_one
  · positivity

theorem ctpU_shifted_norm_le (n : ℕ) :
    ‖ctpU (n + 2)‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [Real.norm_eq_abs]
  unfold ctpU
  split_ifs with hn
  · rw [abs_div, abs_neg, abs_one]
    have hnonneg : 0 ≤ (n : ℝ) + 1 := by positivity
    rw [show ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 by push_cast; ring,
      abs_of_nonneg (pow_nonneg hnonneg _)]
  · simp [sq_nonneg]

theorem ctpU_summable_norm : Summable (fun n : ℕ => ‖ctpU n‖) := by
  have hseries : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add] using
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
  have hshifted : Summable (fun n : ℕ => ‖ctpU (n + 2)‖) :=
    hseries.of_norm_bounded (fun n => by simpa using ctpU_shifted_norm_le n)
  exact (summable_nat_add_iff 2).mp hshifted

theorem ctpU_summable : Summable ctpU := by
  exact ctpU_summable_norm.of_norm

theorem ctpFactor_multipliable : Multipliable ctpFactor := by
  rw [show ctpFactor = fun n => 1 + ctpU n from funext ctpFactor_eq_one_add_ctpU]
  exact Real.multipliable_one_add_of_summable ctpU_summable

theorem ctpFactor_ne_zero (n : ℕ) : ctpFactor n ≠ 0 :=
  ne_of_gt (ctpFactor_pos n)

theorem Ctp_ne_zero : Ctp ≠ 0 := by
  rw [Ctp, show ctpFactor = fun n => 1 + ctpU n from funext ctpFactor_eq_one_add_ctpU]
  exact tprod_one_add_ne_zero_of_summable
    (fun n => by simpa [ctpFactor_eq_one_add_ctpU] using ctpFactor_ne_zero n)
    ctpU_summable_norm

theorem Ctp_pos : 0 < Ctp := by
  apply lt_of_le_of_ne
  · rw [Ctp]
    exact tprod_nonneg fun n => (ctpFactor_pos n).le
  · exact Ctp_ne_zero.symm

noncomputable def li2 (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2

noncomputable def D (h n : ℕ) : ℝ :=
  (pairCount h n : ℝ) - C h * li2 n

def IsFirstCrossing (h s : ℕ) : Prop :=
  Pair h s ∧
  D h s > 0 ∧
  ∀ q < s, Pair h q → D h q ≤ 0

def FirstCrossingWithCount (h s k : ℕ) : Prop :=
  IsFirstCrossing h s ∧ pairCount h s = k

noncomputable def realPairSet (h : ℕ) (x : ℝ) : Finset ℕ :=
  (Finset.range (⌊x⌋₊ + 1)).filter fun p => (p : ℝ) ≤ x ∧ Pair h p

noncomputable def pairCountReal (h : ℕ) (x : ℝ) : ℕ :=
  (realPairSet h x).card

noncomputable def DReal (h : ℕ) (x : ℝ) : ℝ :=
  (pairCountReal h x : ℝ) - C h * li2 x

def IsFirstRealCrossing (h s : ℕ) : Prop :=
  Pair h s ∧
  DReal h s > 0 ∧
  ∀ x : ℝ, 2 ≤ x → x < s → DReal h x ≤ 0

theorem oddPrimeDivisors_six : oddPrimeDivisors 6 = {3} := by
  decide

theorem C_six : C 6 = 4 * Ctp := by
  simp [C, oddPrimeDivisors_six]
  ring

theorem C_six_pos : 0 < C 6 := by
  rw [C_six]
  exact mul_pos (by norm_num) Ctp_pos

end Gap6
