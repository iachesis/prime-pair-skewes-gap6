import Gap6.Coefficients
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Sets.Compacts

namespace Gap6

open Real intervalIntegral TopologicalSpace

theorem li2_integral_log_subst {x : ℝ} (hx : 2 ≤ x) :
    li2 x = ∫ u in Real.log 2..Real.log x, Real.exp u / u ^ 2 := by
  have ha : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hab : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have he2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have hex : Real.exp (Real.log x) = x := Real.exp_log (by linarith)
  have hderiv : ∀ u ∈ Set.uIcc (Real.log 2) (Real.log x),
      HasDerivAt Real.exp (Real.exp u) u := by
    intro u hu
    exact Real.hasDerivAt_exp u
  have hcont : ContinuousOn Real.exp (Set.uIcc (Real.log 2) (Real.log x)) :=
    Real.continuous_exp.continuousOn
  have hlog : ContinuousOn Real.log
      (Real.exp '' Set.uIcc (Real.log 2) (Real.log x)) := by
    apply Real.continuousOn_log.mono
    rintro t ⟨u, hu, rfl⟩
    exact ne_of_gt (Real.exp_pos u)
  have hlog_ne : ∀ t ∈ Real.exp '' Set.uIcc (Real.log 2) (Real.log x),
      Real.log t ≠ 0 := by
    rintro t ⟨u, hu, rfl⟩
    rw [Real.log_exp]
    have hu' : Real.log 2 ≤ u := (min_eq_left hab) ▸ hu.1
    exact ne_of_gt (lt_of_lt_of_le ha hu')
  have hg : ContinuousOn (fun t : ℝ => 1 / (Real.log t) ^ 2)
      (Real.exp '' Set.uIcc (Real.log 2) (Real.log x)) := by
    exact continuousOn_const.div (hlog.pow 2) (fun t ht => pow_ne_zero _ (hlog_ne t ht))
  unfold li2
  conv_lhs => rw [← he2, ← hex]
  symm
  calc
    (∫ u in Real.log 2..Real.log x, Real.exp u / u ^ 2) =
      ∫ u in Real.log 2..Real.log x,
        ((fun t : ℝ => 1 / (Real.log t) ^ 2) ∘ Real.exp) u * Real.exp u := by
        apply intervalIntegral.integral_congr
        intro u hu
        change Real.exp u / u ^ 2 =
          (1 / (Real.log (Real.exp u)) ^ 2) * Real.exp u
        rw [Real.log_exp]
        have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le ha ((min_eq_left hab) ▸ hu.1))
        field_simp
    _ = ∫ t in Real.exp (Real.log 2)..Real.exp (Real.log x),
        1 / (Real.log t) ^ 2 := by
        exact intervalIntegral.integral_comp_mul_deriv' hderiv hcont hg

noncomputable def li2TaylorTerm (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun u => u ^ n / (Nat.factorial (n + 2) : ℝ), by fun_prop⟩

theorem li2TaylorTerm_summableOn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Summable fun n : ℕ =>
      ‖(li2TaylorTerm n).restrict
        (⟨Set.uIcc a b, isCompact_uIcc⟩ : Compacts ℝ)‖ := by
  let R := max a b
  have hR : 0 ≤ R := le_max_of_le_left ha
  have hmajor : Summable fun n : ℕ => R ^ n / (Nat.factorial n : ℝ) :=
    Real.summable_pow_div_factorial R
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  apply (ContinuousMap.norm_le
    (f := (li2TaylorTerm n).restrict
      (⟨Set.uIcc a b, isCompact_uIcc⟩ : Compacts ℝ)) (by positivity)).2
  intro u
  change ‖u.1 ^ n / (Nat.factorial (n + 2) : ℝ)‖ ≤
    R ^ n / (Nat.factorial n : ℝ)
  have hu : u.1 ∈ Set.uIcc a b := u.2
  have hu0 : 0 ≤ u.1 := le_trans (le_min ha hb) hu.1
  have huR : u.1 ≤ R := hu.2
  have hpow : u.1 ^ n ≤ R ^ n := pow_le_pow_left₀ hu0 huR n
  have hfact : (Nat.factorial n : ℝ) ≤ (Nat.factorial (n + 2) : ℝ) := by
    exact_mod_cast (Nat.factorial_le (by omega : n ≤ n + 2))
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hu0 _), abs_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_right hpow (by positivity)).trans
    (div_le_div_of_nonneg_left (pow_nonneg hR _) (by positivity) hfact)

theorem li2TaylorSeries_eq {u : ℝ} (hu : 0 < u) :
    ∑' n : ℕ, li2TaylorTerm n u = (Real.exp u - 1 - u) / u ^ 2 := by
  have hsum := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) u
  have htail := hsum.summable.sum_add_tsum_nat_add 2
  have htail' : ∑' n : ℕ, u ^ (n + 2) / (Nat.factorial (n + 2) : ℝ) =
      Real.exp u - 1 - u := by
    rw [hsum.tsum_eq] at htail
    have hsmall : ∑ i ∈ Finset.range 2, u ^ i / (Nat.factorial i : ℝ) = 1 + u := by
      norm_num [Finset.sum_range_succ, Nat.factorial_zero, Nat.factorial_one]
    rw [hsmall] at htail
    rw [← Real.exp_eq_exp_ℝ] at htail
    linarith
  have hfactor :
      (∑' n : ℕ, u ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)) =
        u ^ 2 * ∑' n : ℕ, li2TaylorTerm n u := by
    calc
      _ = ∑' n : ℕ, u ^ 2 * li2TaylorTerm n u := by
        apply tsum_congr
        intro n
        simp [li2TaylorTerm, pow_add, mul_div_assoc]
        <;> ring
      _ = _ := tsum_mul_left
  calc
    ∑' n : ℕ, li2TaylorTerm n u = (u ^ 2)⁻¹ *
        (∑' n : ℕ, u ^ (n + 2) / (Nat.factorial (n + 2) : ℝ)) := by
      rw [hfactor]
      field_simp
    _ = (u ^ 2)⁻¹ * (Real.exp u - 1 - u) := by rw [htail']
    _ = (Real.exp u - 1 - u) / u ^ 2 := by ring

theorem li2TaylorTerm_integral (n : ℕ) (a b : ℝ) :
    (∫ u in a..b, li2TaylorTerm n u) =
      (b ^ (n + 1) - a ^ (n + 1)) /
        ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ)) := by
  let F : ℝ → ℝ := fun u => u ^ (n + 1) /
    ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ))
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt F (li2TaylorTerm n u) u := by
    intro u hu
    have hp := (hasDerivAt_pow (n + 1) u).div_const
      ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ))
    have heq : ((n + 1 : ℝ) * u ^ (n + 1 - 1) /
        ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ))) = li2TaylorTerm n u := by
      simp only [li2TaylorTerm, ContinuousMap.coe_mk, Nat.add_sub_cancel]
      field_simp
    have hp' : HasDerivAt F
        (((n + 1 : ℝ) * u ^ (n + 1 - 1)) /
          ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ))) u := by
      simpa [F] using hp
    rw [← heq]
    exact hp'
  have hint : IntervalIntegrable (li2TaylorTerm n) MeasureTheory.volume a b :=
    (li2TaylorTerm n).continuous.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F]
  ring

noncomputable def li2IntegratedSeriesTerm (a b : ℝ) (n : ℕ) : ℝ :=
  ((b ^ (n + 1) - a ^ (n + 1)) /
    ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ)))

theorem li2_eq_log_series {x : ℝ} (hx : 2 ≤ x) :
    li2 x = (Real.log 2)⁻¹ - (Real.log x)⁻¹ +
      (Real.log (Real.log x) - Real.log (Real.log 2)) +
        ∑' n : ℕ,
          ((Real.log x) ^ (n + 1) - (Real.log 2) ^ (n + 1)) /
            ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ)) := by
  let a := Real.log 2
  let b := Real.log x
  have ha : 0 < a := Real.log_pos (by norm_num)
  have hb : 0 < b := lt_of_lt_of_le ha (Real.log_le_log (by norm_num) hx)
  have hab : a ≤ b := Real.log_le_log (by norm_num) hx
  have hinv : ContinuousOn (fun u : ℝ => u⁻¹) (Set.uIcc a b) := by
    exact continuousOn_id.inv₀ (fun u hu =>
      ne_of_gt (lt_of_lt_of_le ha ((min_eq_left hab) ▸ hu.1)))
  have hinsq : ContinuousOn (fun u : ℝ => (u⁻¹) ^ 2) (Set.uIcc a b) :=
    hinv.pow 2
  have hexp : ContinuousOn Real.exp (Set.uIcc a b) := Real.continuous_exp.continuousOn
  have hresCont : ContinuousOn
      (fun u : ℝ => Real.exp u / u ^ 2 - (u⁻¹) ^ 2 - u⁻¹) (Set.uIcc a b) := by
    convert (hexp.mul (by simpa [inv_pow] using hinsq) |>.sub hinsq |>.sub hinv) using 1
    funext u
    simp [div_eq_mul_inv]
  have hseriesInt : IntervalIntegrable (fun u : ℝ => ∑' n : ℕ, li2TaylorTerm n u)
      MeasureTheory.volume a b := by
    apply hresCont.intervalIntegrable.congr
    intro u hu
    have hu' : 0 < u := lt_of_lt_of_le ha (le_of_lt ((min_eq_left hab) ▸ hu.1))
    have hs := li2TaylorSeries_eq hu'
    change Real.exp u / u ^ 2 - (u⁻¹) ^ 2 - u⁻¹ =
      (∑' n : ℕ, li2TaylorTerm n u)
    rw [li2TaylorSeries_eq hu']
    field_simp
    <;> ring
  have htermBounds := li2TaylorTerm_summableOn (le_of_lt ha) (le_of_lt hb)
  have hinter := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
    (a := a) (b := b) htermBounds
  have hinvInt : IntervalIntegrable (fun u : ℝ => u⁻¹) MeasureTheory.volume a b :=
    hinv.intervalIntegrable
  have hinsqInt : IntervalIntegrable (fun u : ℝ => (u⁻¹) ^ 2) MeasureTheory.volume a b :=
    hinsq.intervalIntegrable
  have hInvSq : (∫ u in a..b, (u⁻¹) ^ 2) = a⁻¹ - b⁻¹ := by
    let F : ℝ → ℝ := -fun v : ℝ => v⁻¹
    have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt F ((u⁻¹) ^ 2) u := by
      intro u hu
      have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le ha ((min_eq_left hab) ▸ hu.1))
      have h := (hasDerivAt_inv hu0).neg
      simpa [F, inv_pow] using h
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinsqInt
    calc
      (∫ u in a..b, (u⁻¹) ^ 2) = -b⁻¹ + a⁻¹ := by simpa [F] using h
      _ = a⁻¹ - b⁻¹ := by ring
  have hInv : (∫ u in a..b, u⁻¹) = Real.log b - Real.log a := by
    have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt Real.log (u⁻¹) u := by
      intro u hu
      exact Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le ha ((min_eq_left hab) ▸ hu.1)))
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hinvInt
  have hfun : ∫ u in a..b, Real.exp u / u ^ 2 =
      ∫ u in a..b, (u⁻¹) ^ 2 + u⁻¹ + ∑' n : ℕ, li2TaylorTerm n u := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : 0 < u := lt_of_lt_of_le ha ((min_eq_left hab) ▸ hu.1)
    change Real.exp u / u ^ 2 = (u⁻¹) ^ 2 + u⁻¹ + ∑' n : ℕ, li2TaylorTerm n u
    rw [li2TaylorSeries_eq hu']
    field_simp
    <;> ring
  have hsplit := hfun
  rw [intervalIntegral.integral_add (hinsqInt.add hinvInt) hseriesInt,
      intervalIntegral.integral_add hinsqInt hinvInt] at hsplit
  have hseries : (∫ u in a..b, ∑' n : ℕ, li2TaylorTerm n u) =
      ∑' n : ℕ,
        ((b ^ (n + 1) - a ^ (n + 1)) /
          ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ))) := by
    rw [← hinter]
    apply tsum_congr
    intro n
    exact li2TaylorTerm_integral n a b
  rw [li2_integral_log_subst hx, hsplit, hInvSq, hInv, hseries]

theorem li2IntegratedSeriesTerm_tail_bound {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (N : ℕ) :
    Summable (fun k : ℕ => li2IntegratedSeriesTerm a b (N + k)) ∧
      0 ≤ ∑' k : ℕ, li2IntegratedSeriesTerm a b (N + k) ∧
      ∑' k : ℕ, li2IntegratedSeriesTerm a b (N + k) ≤
        (b ^ (N + 1) / (Nat.factorial (N + 2) : ℝ)) * Real.exp b := by
  have hb : 0 ≤ b := le_trans ha hab
  let major : ℕ → ℝ := fun k =>
    (b ^ (N + 1) / (Nat.factorial (N + 2) : ℝ)) *
      (b ^ k / (Nat.factorial k : ℝ))
  have hmajor : Summable major := by
    simpa [major, mul_div_assoc] using
      (Real.summable_pow_div_factorial b).mul_left
        (b ^ (N + 1) / (Nat.factorial (N + 2) : ℝ))
  have hterm : ∀ k : ℕ, 0 ≤ li2IntegratedSeriesTerm a b (N + k) ∧
      li2IntegratedSeriesTerm a b (N + k) ≤ major k := by
    intro k
    let m := N + k
    have hpow : a ^ (m + 1) ≤ b ^ (m + 1) := pow_le_pow_left₀ ha hab _
    have hnum0 : 0 ≤ b ^ (m + 1) - a ^ (m + 1) := sub_nonneg.mpr hpow
    have hden0 : 0 < (m + 1 : ℝ) * (Nat.factorial (m + 2) : ℝ) := by positivity
    have hfactNat : (N + 2).factorial * k.factorial ≤ (N + k + 2).factorial := by
      apply Nat.le_of_dvd (Nat.factorial_pos _)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        (Nat.factorial_mul_factorial_dvd_factorial_add (N + 2) k)
    have hfact :
        (Nat.factorial (N + 2) : ℝ) * (Nat.factorial k : ℝ) ≤
          (Nat.factorial (N + k + 2) : ℝ) := by exact_mod_cast hfactNat
    have hden :
        (Nat.factorial (N + 2) : ℝ) * (Nat.factorial k : ℝ) ≤
          ((m + 1 : ℝ) * (Nat.factorial (m + 2) : ℝ)) := by
      have hfac' : (Nat.factorial (N + k + 2) : ℝ) =
          (Nat.factorial (m + 2) : ℝ) := by simp [m, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      rw [hfac'] at hfact
      calc
        (Nat.factorial (N + 2) : ℝ) * (Nat.factorial k : ℝ) ≤
            (Nat.factorial (m + 2) : ℝ) := hfact
        _ ≤ (m + 1 : ℝ) * (Nat.factorial (m + 2) : ℝ) := by
          apply le_mul_of_one_le_left (by positivity)
          exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m))
    have hpower : b ^ (m + 1) = b ^ (N + 1) * b ^ k := by
      dsimp [m]
      rw [← pow_add]
      congr 1
      omega
    constructor
    · dsimp [li2IntegratedSeriesTerm]
      exact div_nonneg hnum0 (le_of_lt hden0)
    · dsimp [li2IntegratedSeriesTerm, major]
      have hmajor0 : 0 ≤ b ^ (N + 1) * b ^ k := by positivity
      have hden0' : 0 < (Nat.factorial (N + 2) : ℝ) * (Nat.factorial k : ℝ) := by positivity
      rw [hpower]
      calc
        (b ^ (N + 1) * b ^ k - a ^ (m + 1)) /
            ((m + 1 : ℝ) * (Nat.factorial (m + 2) : ℝ))
            ≤ (b ^ (N + 1) * b ^ k) /
              ((m + 1 : ℝ) * (Nat.factorial (m + 2) : ℝ)) := by
                exact div_le_div_of_nonneg_right
                  (by nlinarith [pow_nonneg ha (m + 1)]) (le_of_lt hden0)
        _ ≤ (b ^ (N + 1) * b ^ k) /
              ((Nat.factorial (N + 2) : ℝ) * (Nat.factorial k : ℝ)) := by
                exact div_le_div_of_nonneg_left hmajor0 hden0' hden
        _ = (b ^ (N + 1) / (Nat.factorial (N + 2) : ℝ)) *
              (b ^ k / (Nat.factorial k : ℝ)) := by
                field_simp
  have hsum : Summable (fun k : ℕ => li2IntegratedSeriesTerm a b (N + k)) := by
    refine hmajor.of_norm_bounded ?_
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (hterm k).1]
    exact (hterm k).2
  have htsum := hsum.tsum_le_tsum (fun k => (hterm k).2) hmajor
  refine ⟨hsum, ?_, ?_⟩
  · exact tsum_nonneg fun k => (hterm k).1
  · calc
      (∑' k : ℕ, li2IntegratedSeriesTerm a b (N + k)) ≤ ∑' k : ℕ, major k := htsum
      _ = (b ^ (N + 1) / (Nat.factorial (N + 2) : ℝ)) * Real.exp b := by
        change (∑' k : ℕ,
          (b ^ (N + 1) / (Nat.factorial (N + 2) : ℝ)) *
            (b ^ k / (Nat.factorial k : ℝ))) = _
        rw [tsum_mul_left]
        congr 1
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem li2IntegratedSeries_finite_split {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (N : ℕ) :
    ∑' n : ℕ, li2IntegratedSeriesTerm a b n =
      (∑ n ∈ Finset.range N, li2IntegratedSeriesTerm a b n) +
        ∑' k : ℕ, li2IntegratedSeriesTerm a b (N + k) := by
  have hs := (li2IntegratedSeriesTerm_tail_bound ha hab 0).1
  simpa [Nat.add_comm] using (hs.sum_add_tsum_nat_add N).symm

theorem li2_eq_log_series_finite_remainder {x : ℝ} (hx : 2 ≤ x) (N : ℕ) :
    li2 x = (Real.log 2)⁻¹ - (Real.log x)⁻¹ +
      (Real.log (Real.log x) - Real.log (Real.log 2)) +
        (∑ n ∈ Finset.range N,
          li2IntegratedSeriesTerm (Real.log 2) (Real.log x) n) +
        ∑' k : ℕ,
          li2IntegratedSeriesTerm (Real.log 2) (Real.log x) (N + k) ∧
      0 ≤ ∑' k : ℕ,
          li2IntegratedSeriesTerm (Real.log 2) (Real.log x) (N + k) ∧
      ∑' k : ℕ,
          li2IntegratedSeriesTerm (Real.log 2) (Real.log x) (N + k) ≤
        ((Real.log x) ^ (N + 1) / (Nat.factorial (N + 2) : ℝ)) * Real.exp (Real.log x) := by
  have ha : 0 ≤ Real.log 2 := le_of_lt (Real.log_pos (by norm_num))
  have hab : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hs := li2IntegratedSeries_finite_split ha hab N
  have hs' :
      (∑' n : ℕ,
        ((Real.log x ^ (n + 1) - Real.log 2 ^ (n + 1)) /
          ((n + 1 : ℝ) * (Nat.factorial (n + 2) : ℝ)))) =
        (∑ n ∈ Finset.range N,
          li2IntegratedSeriesTerm (Real.log 2) (Real.log x) n) +
          ∑' k : ℕ,
            li2IntegratedSeriesTerm (Real.log 2) (Real.log x) (N + k) := by
    simpa [li2IntegratedSeriesTerm] using hs
  have hbnd := li2IntegratedSeriesTerm_tail_bound ha hab N
  have hseries := li2_eq_log_series hx
  rw [hs'] at hseries
  refine ⟨?_, hbnd.2.1, hbnd.2.2⟩
  simpa [li2IntegratedSeriesTerm, add_assoc] using hseries

#print axioms li2_integral_log_subst
#print axioms li2TaylorSeries_eq
#print axioms li2_eq_log_series
#print axioms li2IntegratedSeriesTerm_tail_bound
#print axioms li2_eq_log_series_finite_remainder

end Gap6
