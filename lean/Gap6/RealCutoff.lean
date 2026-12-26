import Gap6.FirstCrossing
import Gap6.HCalculus

namespace Gap6

open MeasureTheory Set

/-- The real inequality remains part of membership; the floor only bounds the search. -/
theorem mem_realPairSet_iff {h p : ℕ} {x : ℝ} (_hx : 0 ≤ x) :
    p ∈ realPairSet h x ↔ (p : ℝ) ≤ x ∧ Pair h p := by
  constructor
  · intro hp
    exact (Finset.mem_filter.mp hp).2
  · rintro ⟨hpx, hpair⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range_succ_iff.mpr (Nat.le_floor hpx), hpx, hpair⟩

theorem pairCountReal_eq_pairCount_floor {h : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    pairCountReal h x = pairCount h ⌊x⌋₊ := by
  unfold pairCountReal realPairSet pairCount
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p hp
  have hple : p ≤ ⌊x⌋₊ := Finset.mem_range_succ_iff.mp hp
  have hpx : (p : ℝ) ≤ x :=
    (Nat.cast_le.mpr hple).trans (Nat.floor_le hx)
  simp [hpx]

theorem pairCountReal_nat {h n : ℕ} :
    pairCountReal h (n : ℝ) = pairCount h n := by
  rw [pairCountReal_eq_pairCount_floor (by positivity)]
  norm_num

theorem DReal_nat {h n : ℕ} : DReal h (n : ℝ) = D h n := by
  simp [DReal, D, pairCountReal_nat]

theorem pairCountReal_eq_pairCount_of_greatest {h p : ℕ} {x : ℝ}
    (hp : p ∈ realPairSet h x)
    (hgreatest : ∀ q : ℕ, q ∈ realPairSet h x → q ≤ p) :
    pairCountReal h x = pairCount h p := by
  apply congrArg Finset.card
  apply Finset.ext
  intro q
  constructor
  · intro hq
    have hqSem := (Finset.mem_filter.mp hq).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range_succ_iff.mpr (hgreatest q hq), hqSem.2⟩
  · intro hq
    rcases Finset.mem_filter.mp hq with ⟨hqle, hqpair⟩
    have hpSem := (Finset.mem_filter.mp hp).2
    exact (mem_realPairSet_iff (show 0 ≤ x by
      exact le_trans (by positivity : (0 : ℝ) ≤ p) hpSem.1)).mpr
      ⟨(Nat.cast_le.mpr (Finset.mem_range_succ_iff.mp hqle)).trans hpSem.1, hqpair⟩

private noncomputable def cutoffIntegrand (t : ℝ) : ℝ := 1 / (Real.log t) ^ 2

private theorem cutoffIntegrand_nonneg {t : ℝ} (_ht : 2 ≤ t) :
    0 ≤ cutoffIntegrand t := by
  unfold cutoffIntegrand
  positivity

private theorem cutoffIntegrand_continuousOn :
    ContinuousOn cutoffIntegrand (Ici (2 : ℝ)) := by
  intro t ht
  have ht2 : 2 ≤ t := ht
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  have hcont : ContinuousAt cutoffIntegrand t := by
    unfold cutoffIntegrand
    exact continuousAt_const.div
      ((Real.continuousAt_log (by linarith)).pow 2)
      (pow_ne_zero 2 hlog.ne')
  exact hcont.continuousWithinAt

private theorem cutoffIntegrand_intervalIntegrable {a b : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable cutoffIntegrand volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact cutoffIntegrand_continuousOn.mono fun _ hx => ha.trans hx.1

theorem li2_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ li2 x := by
  change 0 ≤ ∫ t in (2 : ℝ)..x, cutoffIntegrand t
  exact intervalIntegral.integral_nonneg hx fun t ht => cutoffIntegrand_nonneg ht.1

theorem li2_monotoneOn : MonotoneOn li2 (Ici 2) := by
  intro x hx y hy hxy
  have h2x : 2 ≤ x := hx
  have hxyInt := cutoffIntegrand_intervalIntegrable h2x hxy
  have h2xInt := cutoffIntegrand_intervalIntegrable le_rfl h2x
  have hadd := intervalIntegral.integral_add_adjacent_intervals h2xInt hxyInt
  change (∫ t in (2 : ℝ)..x, cutoffIntegrand t) ≤
    ∫ t in (2 : ℝ)..y, cutoffIntegrand t
  rw [← hadd]
  exact le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hxy fun t ht =>
      cutoffIntegrand_nonneg (h2x.trans ht.1))

/-- At the greatest pair lower member below `x`, the count is constant. -/
theorem pair_point_sufficiency {h s : ℕ}
    (hC : 0 < C h)
    (hpairs : ∀ p < s, Pair h p → D h p ≤ 0) :
    ∀ x : ℝ, 2 ≤ x → x < s → DReal h x ≤ 0 := by
  intro x hx2 hxs
  by_cases hnonempty : (realPairSet h x).Nonempty
  · let p := (realPairSet h x).max' hnonempty
    have hpMem : p ∈ realPairSet h x := Finset.max'_mem _ _
    have hpSem := (mem_realPairSet_iff (by linarith : 0 ≤ x)).mp hpMem
    have hpLtReal : (p : ℝ) < (s : ℝ) := hpSem.1.trans_lt hxs
    have hpLt : p < s := by exact_mod_cast hpLtReal
    have hcount : pairCountReal h x = pairCount h p :=
      pairCountReal_eq_pairCount_of_greatest hpMem (fun q hq => Finset.le_max' _ q hq)
    have hli2 : li2 (p : ℝ) ≤ li2 x :=
      li2_monotoneOn (show (p : ℝ) ∈ Ici 2 by
        change (2 : ℝ) ≤ (p : ℝ)
        exact_mod_cast hpSem.2.1.two_le)
        (show x ∈ Ici 2 from hx2) hpSem.1
    have hbenchmark : C h * li2 (p : ℝ) ≤ C h * li2 x :=
      mul_le_mul_of_nonneg_left hli2 hC.le
    calc
      DReal h x = (pairCount h p : ℝ) - C h * li2 x := by rw [DReal, hcount]
      _ ≤ (pairCount h p : ℝ) - C h * li2 (p : ℝ) := sub_le_sub_left hbenchmark _
      _ = D h p := rfl
      _ ≤ 0 := hpairs p hpLt hpSem.2
  · have hempty : realPairSet h x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnonempty
    have hcount : pairCountReal h x = 0 := by simp [pairCountReal, hempty]
    rw [DReal, hcount]
    simp only [Nat.cast_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hC.le (li2_nonneg hx2))

theorem IsFirstCrossing.toIsFirstRealCrossing {h s : ℕ}
    (hfirst : IsFirstCrossing h s) (hC : 0 < C h) :
    IsFirstRealCrossing h s := by
  refine ⟨hfirst.1, ?_, pair_point_sufficiency hC hfirst.2.2⟩
  rw [DReal_nat]
  exact hfirst.2.1

theorem gap6_first_real_crossing : IsFirstRealCrossing 6 349018493647 := by
  exact gap6_first_crossing_with_count.1.toIsFirstRealCrossing C_six_pos

end Gap6
