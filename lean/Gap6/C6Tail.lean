import Gap6.C6Euler
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace Gap6

/-- The residual correction is nonnegative at every odd prime. -/
theorem residualCorrection_nonneg_of_oddPrime {p : ℕ} (hp : p.Prime ∧ 2 < p) :
    0 ≤ residualCorrection p := by
  rw [residualCorrection, if_pos hp]
  have hpR : 2 < (p : ℝ) := by exact_mod_cast hp.2
  have hden : 0 < ((p : ℝ) - 1) ^ 3 * ((p : ℝ) + 1) :=
    mul_pos (pow_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1) 3)
      (by linarith)
  exact div_nonneg (by nlinarith) hden.le

/-- The residual correction has the cubic majorant needed for a telescoping tail. -/
theorem residualCorrection_le_cubic_of_oddPrime {p : ℕ}
    (hp : p.Prime ∧ 2 < p) :
    residualCorrection p ≤ 2 / ((p : ℝ) - 1) ^ 3 := by
  rw [residualCorrection, if_pos hp]
  have hpR : 2 < (p : ℝ) := by exact_mod_cast hp.2
  have hm : 0 < (p : ℝ) - 1 := by linarith
  have hp1 : 0 < (p : ℝ) + 1 := by linarith
  apply (div_le_iff₀ (mul_pos (pow_pos hm 3) hp1)).2
  field_simp
  nlinarith

/-- The cubic majorant is bounded by a telescoping difference. -/
theorem cubic_le_telescope (m : ℕ) (hm : 2 ≤ m) :
    2 / (m : ℝ) ^ 3 ≤ 1 / ((m : ℝ) - 1) ^ 2 - 1 / (m : ℝ) ^ 2 := by
  have hmR : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1pos : 0 < (m : ℝ) - 1 := by linarith
  have hmpos : 0 < (m : ℝ) := by linarith
  field_simp
  nlinarith

/-- The residual correction along the natural tail strictly above `N`. -/
noncomputable def residualTailCorrection (N n : ℕ) : ℝ :=
  residualCorrection (n + (N + 1))

/-- The residual product over every natural index strictly above `N`. -/
noncomputable def residualTailProduct (N : ℕ) : ℝ :=
  ∏' n : ℕ, residualFactor (n + (N + 1))

/-- The finite residual product on the inclusive prefix through `N`. -/
noncomputable def residualPrefixProduct (N : ℕ) : ℝ :=
  ∏ n ∈ Finset.range (N + 1), residualFactor n

theorem residualTailCorrection_nonneg (N n : ℕ) :
    0 ≤ residualTailCorrection N n := by
  unfold residualTailCorrection
  by_cases hp : (n + (N + 1)).Prime ∧ 2 < n + (N + 1)
  · exact residualCorrection_nonneg_of_oddPrime hp
  · simp [residualCorrection, hp]

theorem residualTailCorrection_le_cubic (N n : ℕ) :
    residualTailCorrection N n ≤ 2 / ((n + N : ℕ) : ℝ) ^ 3 := by
  unfold residualTailCorrection
  by_cases hp : (n + (N + 1)).Prime ∧ 2 < n + (N + 1)
  · have h := residualCorrection_le_cubic_of_oddPrime hp
    have hshift : (((n + (N + 1) : ℕ) : ℝ) - 1) = ((n + N : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hshift] at h
    exact h
  · rw [residualCorrection, if_neg hp]
    positivity

theorem residualTailCorrection_le_one (N n : ℕ) (hN : 2 ≤ N) :
    residualTailCorrection N n ≤ 1 := by
  calc
    residualTailCorrection N n ≤ 2 / ((n + N : ℕ) : ℝ) ^ 3 :=
      residualTailCorrection_le_cubic N n
    _ ≤ 1 := by
      have hmN : 2 ≤ n + N := by omega
      have hm : 2 ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast hmN
      let x : ℝ := ((n + N : ℕ) : ℝ)
      have hx : 2 ≤ x := hm
      have hcube : (2 : ℝ) ^ 3 ≤ x ^ 3 := by gcongr
      change 2 / x ^ 3 ≤ 1
      exact (div_le_one (by positivity)).2 (by norm_num at hcube; linarith)

theorem residualTailCorrection_summable (N : ℕ) :
    Summable (residualTailCorrection N) := by
  have hbase : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 3) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (3 : ℕ))).mul_left 2
  have hshifted : Summable (fun n : ℕ => 2 / ((n + N : ℕ) : ℝ) ^ 3) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ => 2 / (n : ℝ) ^ 3) N).mpr hbase
  exact hshifted.of_norm_bounded fun n => by
    simpa only [Real.norm_eq_abs,
      abs_of_nonneg (residualTailCorrection_nonneg N n)] using
      residualTailCorrection_le_cubic N n

theorem residualTailFactor_eq_one_sub (N n : ℕ) :
    residualFactor (n + (N + 1)) = 1 - residualTailCorrection N n := by
  rfl

theorem residualTail_multipliable (N : ℕ) :
    Multipliable (fun n : ℕ => residualFactor (n + (N + 1))) := by
  rw [show (fun n : ℕ => residualFactor (n + (N + 1))) =
    fun n : ℕ => 1 + -(residualTailCorrection N n) from funext fun n => by
      rw [residualTailFactor_eq_one_sub]
      ring]
  exact Real.multipliable_one_add_of_summable
    (residualTailCorrection_summable N).neg

theorem residualTail_hasProd (N : ℕ) :
    HasProd (fun n : ℕ => residualFactor (n + (N + 1))) (residualTailProduct N) := by
  unfold residualTailProduct
  exact (residualTail_multipliable N).hasProd

theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
      rw [Finset.sum_insert hxs, Finset.prod_insert hxs]
      have hx0 : 0 ≤ a x := h0 x (by simp)
      have hx1 : a x ≤ 1 := h1 x (by simp)
      have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => h0 i (by simp [hi])
      have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => h1 i (by simp [hi])
      have hprod0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
        Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hs1 i hi)
      have hsum0 : 0 ≤ ∑ i ∈ s, a i :=
        Finset.sum_nonneg fun i hi => hs0 i hi
      have hih := ih hs0 hs1
      have hmul := mul_le_mul_of_nonneg_left hih (sub_nonneg.mpr hx1)
      calc
        1 - (a x + ∑ i ∈ s, a i) ≤
            (1 - a x) * (1 - ∑ i ∈ s, a i) := by
              nlinarith [mul_nonneg hx0 hsum0]
        _ ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) := hmul

theorem cubic_tail_sum_range_le (N k : ℕ) (hN : 2 ≤ N) :
    (∑ i ∈ Finset.range k, 2 / ((i + N : ℕ) : ℝ) ^ 3) ≤
      1 / ((N - 1 : ℕ) : ℝ) ^ 2 - 1 / ((N + k - 1 : ℕ) : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      have hm : 2 ≤ N + k := by omega
      have hstep := cubic_le_telescope (N + k) hm
      have hcast : ((N + k : ℕ) : ℝ) - 1 = ((N + k - 1 : ℕ) : ℝ) := by
        symm
        rw [Nat.cast_sub (show 1 ≤ N + k by omega), Nat.cast_one]
      rw [hcast] at hstep
      have hadd : k + N = N + k := by omega
      rw [hadd]
      have hend : N + Nat.succ k - 1 = N + k := by omega
      rw [hend]
      calc
        (∑ i ∈ Finset.range k, 2 / ((i + N : ℕ) : ℝ) ^ 3) +
            2 / ((N + k : ℕ) : ℝ) ^ 3 ≤
          (1 / ((N - 1 : ℕ) : ℝ) ^ 2 -
              1 / ((N + k - 1 : ℕ) : ℝ) ^ 2) +
            (2 / ((N + k : ℕ) : ℝ) ^ 3) := by linarith
        _ ≤ 1 / ((N - 1 : ℕ) : ℝ) ^ 2 -
              1 / ((N + k : ℕ) : ℝ) ^ 2 := by
          have hstep' :
              2 / ((N + k : ℕ) : ℝ) ^ 3 ≤
                1 / ((N + k - 1 : ℕ) : ℝ) ^ 2 -
                  1 / ((N + k : ℕ) : ℝ) ^ 2 := by
            simpa [Nat.cast_sub (show 1 ≤ N + k by omega)] using hstep
          linarith

theorem cubic_tail_tsum_le (N : ℕ) (hN : 2 ≤ N) :
    ∑' n : ℕ, 2 / ((n + N : ℕ) : ℝ) ^ 3 ≤
      1 / ((N - 1 : ℕ) : ℝ) ^ 2 := by
  apply Real.tsum_le_of_sum_range_le
  · intro n
    positivity
  · intro k
    calc
      (∑ i ∈ Finset.range k, 2 / ((i + N : ℕ) : ℝ) ^ 3) ≤
          1 / ((N - 1 : ℕ) : ℝ) ^ 2 - 1 / ((N + k - 1 : ℕ) : ℝ) ^ 2 :=
        cubic_tail_sum_range_le N k hN
      _ ≤ 1 / ((N - 1 : ℕ) : ℝ) ^ 2 := by
        exact sub_le_self _ (by positivity)

theorem residualTailCorrection_tsum_le (N : ℕ) (hN : 2 ≤ N) :
    ∑' n : ℕ, residualTailCorrection N n ≤
      1 / ((N - 1 : ℕ) : ℝ) ^ 2 := by
  have hmajor : Summable (fun n : ℕ => 2 / ((n + N : ℕ) : ℝ) ^ 3) := by
    have hbase : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 3) := by
      simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (3 : ℕ))).mul_left 2
    simpa using (summable_nat_add_iff (f := fun n : ℕ => 2 / (n : ℝ) ^ 3) N).mpr hbase
  calc
    ∑' n : ℕ, residualTailCorrection N n ≤
        ∑' n : ℕ, 2 / ((n + N : ℕ) : ℝ) ^ 3 :=
      (residualTailCorrection_summable N).tsum_le_tsum
        (residualTailCorrection_le_cubic N) hmajor
    _ ≤ 1 / ((N - 1 : ℕ) : ℝ) ^ 2 := cubic_tail_tsum_le N hN

theorem residualTailProduct_lower (N : ℕ) (hN : 2 ≤ N) :
    1 - 1 / ((N - 1 : ℕ) : ℝ) ^ 2 ≤ residualTailProduct N := by
  apply le_hasProd_of_le_prod (residualTail_hasProd N)
  intro s
  have hsum :
      (∑ n ∈ s, residualTailCorrection N n) ≤ 1 / ((N - 1 : ℕ) : ℝ) ^ 2 :=
    ((residualTailCorrection_summable N).sum_le_tsum s
      (fun n _ => residualTailCorrection_nonneg N n)).trans
        (residualTailCorrection_tsum_le N hN)
  have hfinite := one_sub_sum_le_prod_one_sub s (residualTailCorrection N)
    (fun n _ => residualTailCorrection_nonneg N n)
    (fun n _ => residualTailCorrection_le_one N n hN)
  calc
    1 - 1 / ((N - 1 : ℕ) : ℝ) ^ 2 ≤
        1 - ∑ n ∈ s, residualTailCorrection N n := by linarith
    _ ≤ ∏ n ∈ s, (1 - residualTailCorrection N n) := hfinite
    _ = ∏ n ∈ s, residualFactor (n + (N + 1)) := by
      apply Finset.prod_congr rfl
      intro n hn
      rw [← residualTailFactor_eq_one_sub]

theorem residualTailProduct_upper (N : ℕ) (hN : 2 ≤ N) :
    residualTailProduct N ≤ 1 := by
  apply hasProd_le_of_prod_le (residualTail_hasProd N)
  intro s
  apply Finset.prod_le_one
  · intro n hn
    rw [residualTailFactor_eq_one_sub]
    exact sub_nonneg.mpr (residualTailCorrection_le_one N n hN)
  · intro n hn
    rw [residualTailFactor_eq_one_sub]
    exact sub_le_self _ (residualTailCorrection_nonneg N n)

/-- The exact residual product splits at the inclusive natural prefix `N`. -/
theorem residualProduct_eq_prefix_mul_tail (N : ℕ) :
    residualProduct = residualPrefixProduct N * residualTailProduct N := by
  classical
  let s : Finset ℕ := Finset.range (N + 1)
  let t : Set ℕ := (s : Set ℕ)
  have hprefix := s.hasProd residualFactor
  have htail : HasProd (residualFactor ∘ Subtype.val : (↥(Set.compl t)) → ℝ)
      (residualTailProduct N) := by
    dsimp [t, s]
    have hset : Set.compl (↑(Finset.range (N + 1)) : Set ℕ) =
        {n | n ∉ Finset.range (N + 1)} := by
      ext n
      change (n ∉ Finset.range (N + 1)) ↔ (n ∉ Finset.range (N + 1))
      rfl
    rw [hset]
    change HasProd
      (residualFactor ∘ Subtype.val : {n : ℕ // n ∉ Finset.range (N + 1)} → ℝ)
      (residualTailProduct N)
    rw [← (notMemRangeEquiv (N + 1)).symm.hasProd_iff]
    simpa only [Function.comp_def, coe_notMemRangeEquiv_symm] using residualTail_hasProd N
  have hfull : HasProd residualFactor
      ((∏ n ∈ s, residualFactor n) * residualTailProduct N) := hprefix.mul_compl htail
  calc
    residualProduct = ∏' n : ℕ, residualFactor n := rfl
    _ = (∏ n ∈ s, residualFactor n) * residualTailProduct N := hfull.tprod_eq
    _ = residualPrefixProduct N * residualTailProduct N := by simp [residualPrefixProduct, s]

end Gap6
