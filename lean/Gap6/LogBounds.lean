import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace Gap6

/-- The `k`th term in the logarithmic series used for the logarithm bound. -/
noncomputable def logSeriesTerm (r : ℝ) (k : ℕ) : ℝ :=
  2 * (1 / (2 * k + 1)) * r ^ (2 * k + 1)

/-- The finite logarithmic series prefix, with exactly `N` terms. -/
noncomputable def logSeriesPrefix (r : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, logSeriesTerm r k

theorem logSeriesTerm_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    0 ≤ logSeriesTerm r k := by
  unfold logSeriesTerm
  positivity

theorem logSeriesTerm_le_geometric {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    logSeriesTerm r k ≤ 2 * r * (r ^ 2) ^ k := by
  unfold logSeriesTerm
  have hden : (1 : ℝ) ≤ 2 * (k : ℝ) + 1 := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hinv : (1 / (2 * (k : ℝ) + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hden
  have hpow : (2 * k + 1 : ℕ) = 2 * k + 1 := rfl
  rw [hpow, pow_succ, pow_mul]
  calc
    2 * (1 / (2 * (k : ℝ) + 1)) * ((r ^ 2) ^ k * r) ≤
        2 * 1 * ((r ^ 2) ^ k * r) := by gcongr
    _ = 2 * r * (r ^ 2) ^ k := by ring

theorem summable_logSeriesTerm {r : ℝ} (hr : 0 ≤ r) (hrr : r < 1) :
    Summable (logSeriesTerm r) := by
  have hgeom : Summable (fun k : ℕ => (r ^ 2) ^ k) := by
    apply summable_geometric_of_lt_one
    · positivity
    · nlinarith [sq_nonneg (r - 1), sq_nonneg (r + 1)]
  have hmajor : Summable (fun k : ℕ => 2 * r * (r ^ 2) ^ k) :=
    hgeom.mul_left (2 * r)
  exact hmajor.of_nonneg_of_le (fun k => logSeriesTerm_nonneg hr k) (fun k => by
    simpa [mul_assoc] using logSeriesTerm_le_geometric hr k)

/-- Exact ordinary-series expansion of `log (1 + a)`. -/
theorem hasSum_logSeriesTerm {a : ℝ} (ha : 0 ≤ a) :
    HasSum (logSeriesTerm (a / (a + 2))) (Real.log (1 + a)) := by
  convert Real.hasSum_log_one_add ha using 1
  ext k
  simp [logSeriesTerm, Nat.mul_comm, div_eq_mul_inv]

private theorem logSeriesTail_le {r : ℝ} (hr : 0 ≤ r) (hrr : r ≤ 1 / 3) (N : ℕ) :
    (∑' k : ℕ, logSeriesTerm r (k + N)) ≤
      2 * r * (r ^ 2) ^ N / (1 - r ^ 2) := by
  have hgeom_lt : r ^ 2 < 1 := by nlinarith [sq_nonneg r]
  have hgeom_nonneg : 0 ≤ r ^ 2 := sq_nonneg r
  have hgeom := summable_geometric_of_lt_one hgeom_nonneg hgeom_lt
  have hshift_inj : Function.Injective (fun k : ℕ => k + N) := by
    intro i j hij
    exact Nat.add_right_cancel hij
  have htail : Summable (fun k : ℕ => logSeriesTerm r (k + N)) :=
    (summable_logSeriesTerm hr (by linarith [hrr])).comp_injective hshift_inj
  have hmajor : Summable (fun k : ℕ => 2 * r * (r ^ 2) ^ (k + N)) :=
    (hgeom.mul_left (2 * r)).comp_injective hshift_inj
  calc
    _ ≤ ∑' k : ℕ, 2 * r * (r ^ 2) ^ (k + N) :=
      htail.tsum_le_tsum (fun k => logSeriesTerm_le_geometric hr (k + N)) hmajor
    _ = 2 * r * (r ^ 2) ^ N * ∑' k : ℕ, (r ^ 2) ^ k := by
      calc
        (∑' k : ℕ, 2 * r * (r ^ 2) ^ (k + N)) =
            ∑' k : ℕ, (2 * r * (r ^ 2) ^ N) * (r ^ 2) ^ k := by
          apply tsum_congr
          intro k
          rw [pow_add]
          ring
        _ = 2 * r * (r ^ 2) ^ N * ∑' k : ℕ, (r ^ 2) ^ k := by rw [tsum_mul_left]
    _ = 2 * r * (r ^ 2) ^ N / (1 - r ^ 2) := by
      rw [tsum_geometric_of_lt_one hgeom_nonneg hgeom_lt]
      field_simp

/-- A lower/upper enclosure for `log (1+a)` on `0 ≤ a ≤ 1`.

The lower endpoint is the first `N` exact terms. The upper endpoint adds the
geometric bound for the omitted tail; throughout this domain the series ratio
`a/(a+2)` is at most `1/3`.
-/
theorem log_one_add_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (N : ℕ) :
    logSeriesPrefix (a / (a + 2)) N ≤ Real.log (1 + a) ∧
      Real.log (1 + a) ≤ logSeriesPrefix (a / (a + 2)) N +
        2 * (a / (a + 2)) * ((a / (a + 2)) ^ 2) ^ N /
          (1 - (a / (a + 2)) ^ 2) := by
  let r : ℝ := a / (a + 2)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hrr : r ≤ 1 / 3 := by
    dsimp [r]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < a + 2)]
    nlinarith
  have hseries := hasSum_logSeriesTerm ha0
  have hsum := hseries.summable
  have hpartial : logSeriesPrefix r N ≤ Real.log (1 + a) := by
    calc
      logSeriesPrefix r N ≤ ∑' k : ℕ, logSeriesTerm r k := by
        unfold logSeriesPrefix
        exact hsum.sum_le_tsum (Finset.range N) (fun k _ => logSeriesTerm_nonneg hr k)
      _ = Real.log (1 + a) := hseries.tsum_eq
  have hdecomp := hsum.sum_add_tsum_nat_add N
  have htail := logSeriesTail_le hr hrr N
  constructor
  · simpa [r] using hpartial
  · have hrewrite : Real.log (1 + a) = logSeriesPrefix r N +
        ∑' k : ℕ, logSeriesTerm r (k + N) := by
      calc
        Real.log (1 + a) = ∑' k : ℕ, logSeriesTerm r k := hseries.tsum_eq.symm
        _ = logSeriesPrefix r N + ∑' k : ℕ, logSeriesTerm r (k + N) := by
          unfold logSeriesPrefix
          simpa [logSeriesTerm, Nat.add_comm] using hdecomp.symm
    have hup : Real.log (1 + a) ≤ logSeriesPrefix r N +
        2 * r * (r ^ 2) ^ N / (1 - r ^ 2) := by
      rw [hrewrite]
      exact add_le_add_right htail _
    simpa [r] using hup

/-- Range-reduced enclosure for the logarithm of a natural number.

Given a proved bracket `2^k ≤ n ≤ 2^(k+1)`, this reduces `log n` to the
unit-interval theorem at `a = n / 2^k - 1`; all factors of `log 2` are kept
symbolic for exact rational checking downstream.
-/
theorem log_nat_range_bounds {n k : ℕ} (hnlo : 2 ^ k ≤ n)
    (hnhi : n ≤ 2 ^ (k + 1)) (N : ℕ) :
    (k : ℝ) * Real.log 2 +
        logSeriesPrefix (((n : ℝ) / (2 : ℝ) ^ k - 1) /
          (((n : ℝ) / (2 : ℝ) ^ k - 1) + 2)) N ≤ Real.log n ∧
      Real.log n ≤ (k : ℝ) * Real.log 2 +
        logSeriesPrefix (((n : ℝ) / (2 : ℝ) ^ k - 1) /
          (((n : ℝ) / (2 : ℝ) ^ k - 1) + 2)) N +
        2 * (((n : ℝ) / (2 : ℝ) ^ k - 1) /
          (((n : ℝ) / (2 : ℝ) ^ k - 1) + 2)) *
          ((((n : ℝ) / (2 : ℝ) ^ k - 1) /
            (((n : ℝ) / (2 : ℝ) ^ k - 1) + 2)) ^ 2) ^ N /
          (1 - (((n : ℝ) / (2 : ℝ) ^ k - 1) /
            (((n : ℝ) / (2 : ℝ) ^ k - 1) + 2)) ^ 2) := by
  let z : ℝ := (n : ℝ) / (2 : ℝ) ^ k
  let a : ℝ := z - 1
  have hpowpos : 0 < (2 : ℝ) ^ k := pow_pos (by norm_num) _
  have hzlo : 1 ≤ z := by
    dsimp [z]
    rw [le_div_iff₀ hpowpos]
    rw [one_mul]
    exact_mod_cast hnlo
  have hzhi : z ≤ 2 := by
    dsimp [z]
    rw [div_le_iff₀ hpowpos]
    have hnhiR : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hnhi
    rw [pow_succ] at hnhiR
    nlinarith [hnhiR]
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hfactor : (n : ℝ) = (2 : ℝ) ^ k * z := by
    dsimp [z]
    field_simp
  have hlog : Real.log (n : ℝ) = (k : ℝ) * Real.log 2 + Real.log (1 + a) := by
    rw [hfactor, Real.log_mul (ne_of_gt hpowpos) (ne_of_gt (by
      have : (0 : ℝ) < z := by dsimp [z]; positivity
      exact this))]
    rw [Real.log_pow]
    have harg : 1 + a = z := by dsimp [a]; ring
    rw [harg]
  have hlocal := log_one_add_bounds ha0 ha1 N
  constructor
  · rw [hlog]
    simpa [a, z] using hlocal.1
  · rw [hlog]
    have hlocalR : Real.log ((n : ℝ) / (2 : ℝ) ^ k) ≤
        logSeriesPrefix (((n : ℝ) / (2 : ℝ) ^ k - 1) /
          (((n : ℝ) / (2 : ℝ) ^ k - 1) + 2)) N +
        2 * (((n : ℝ) / (2 : ℝ) ^ k - 1) /
          (((n : ℝ) / (2 : ℝ) ^ k - 1) + 2)) *
          ((((n : ℝ) / (2 : ℝ) ^ k - 1) /
            (((n : ℝ) / (2 : ℝ) ^ k - 1) + 2)) ^ 2) ^ N /
          (1 - (((n : ℝ) / (2 : ℝ) ^ k - 1) /
            (((n : ℝ) / (2 : ℝ) ^ k - 1) + 2)) ^ 2) := by
      simpa [a, z] using hlocal.2
    linarith

end Gap6
