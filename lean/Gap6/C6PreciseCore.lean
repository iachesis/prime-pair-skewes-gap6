import Gap6.C6ProductBridge
import Gap6.C6Tail

namespace Gap6

/-- Adjacent equal-width residual ranges compose without rechecking any range. -/
theorem residualRangeProduct_eq_uniform_blocks (a width count : ℕ) :
    residualRangeProduct a (a + count * width) =
      ∏ i ∈ Finset.range count,
        residualRangeProduct (a + i * width) (a + (i + 1) * width) := by
  induction count with
  | zero =>
      simp [residualRangeProduct]
  | succ n ih =>
      have hsplit := residualRangeProduct_split
        (a := a) (b := a + n * width) (c := a + (n + 1) * width)
        (by omega)
        (Nat.add_le_add_left (Nat.mul_le_mul_right width (Nat.le_succ n)) a)
      calc
        residualRangeProduct a (a + (n + 1) * width) =
            residualRangeProduct a (a + n * width) *
              residualRangeProduct (a + n * width) (a + (n + 1) * width) :=
          hsplit
        _ = ∏ i ∈ Finset.range (n + 1),
            residualRangeProduct (a + i * width) (a + (i + 1) * width) := by
          rw [Finset.prod_range_succ, ← ih]

/-- A sum of checked block deficits gives a rigorous lower product bound.
This is useful when every residual factor is close to one: it avoids a large
numeric product while retaining all checked block inequalities. -/
theorem residualRangeProduct_lower_of_uniform_blocks
    (a width count : ℕ) (lower : ℕ → ℕ)
    (hle : ∀ i < count, lower i ≤ residualScale)
    (hblock : ∀ i < count,
      ((lower i : ℕ) : ℝ) / residualScale ≤
        residualRangeProduct (a + i * width) (a + (i + 1) * width)) :
    1 - ∑ i ∈ Finset.range count,
      (1 - ((lower i : ℕ) : ℝ) / residualScale) ≤
        residualRangeProduct a (a + count * width) := by
  rw [residualRangeProduct_eq_uniform_blocks]
  calc
    1 - ∑ i ∈ Finset.range count,
        (1 - ((lower i : ℕ) : ℝ) / residualScale) ≤
      ∏ i ∈ Finset.range count, ((lower i : ℕ) : ℝ) / residualScale := by
        convert one_sub_sum_le_prod_one_sub
          (Finset.range count)
          (fun i => 1 - ((lower i : ℕ) : ℝ) / residualScale)
          (fun i hi => by
            have hli : lower i ≤ residualScale := hle i (Finset.mem_range.mp hi)
            have hs : (0 : ℝ) < residualScale := by
              unfold residualScale residualBits
              positivity
            have hliR : ((lower i : ℕ) : ℝ) ≤ residualScale := by exact_mod_cast hli
            exact sub_nonneg.mpr ((div_le_one hs).2 hliR))
          (fun i hi => by
            have hs : (0 : ℝ) < residualScale := by
              unfold residualScale residualBits
              positivity
            have hnonneg : 0 ≤ ((lower i : ℕ) : ℝ) / residualScale := by positivity
            linarith) using 1
        apply Finset.prod_congr rfl
        intro i hi
        ring
    _ ≤ ∏ i ∈ Finset.range count,
        residualRangeProduct (a + i * width) (a + (i + 1) * width) := by
      apply Finset.prod_le_prod
      · intro i hi
        positivity
      · intro i hi
        exact hblock i (Finset.mem_range.mp hi)

/-- Convert checked natural deficit data to the real sum in the product bound. -/
theorem residualDeficitRealSum_eq (count : ℕ) (lower : ℕ → ℕ)
    (hle : ∀ i < count, lower i ≤ residualScale) :
    (∑ i ∈ Finset.range count,
        (1 - ((lower i : ℕ) : ℝ) / residualScale)) =
      ((∑ i ∈ Finset.range count, (residualScale - lower i) : ℕ) : ℝ) /
        residualScale := by
  have hs : (residualScale : ℝ) ≠ 0 := by
    unfold residualScale residualBits
    positivity
  calc
    (∑ i ∈ Finset.range count,
        (1 - ((lower i : ℕ) : ℝ) / residualScale)) =
      ∑ i ∈ Finset.range count,
        (((residualScale - lower i : ℕ) : ℝ) / residualScale) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Nat.cast_sub (hle i (Finset.mem_range.mp hi))]
          field_simp
          <;> ring
    _ = ((∑ i ∈ Finset.range count, (residualScale - lower i) : ℕ) : ℝ) /
          residualScale := by
      have hsum : ∀ s : Finset ℕ,
          (∑ i ∈ s, (((residualScale - lower i : ℕ) : ℝ) / residualScale)) =
            ((∑ i ∈ s, (residualScale - lower i) : ℕ) : ℝ) / residualScale := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s his ih =>
            simp [Finset.sum_insert his, Nat.cast_add, add_div, ih]
      exact hsum (Finset.range count)

end Gap6
