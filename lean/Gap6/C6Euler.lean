import Gap6.Coefficients
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.SumPrimeReciprocals

namespace Gap6

/-- The cubic correction left after removing the zeta Euler factor. -/
noncomputable def residualCorrection (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then
    (2 * (n : ℝ) - 1) / (((n : ℝ) - 1) ^ 3 * ((n : ℝ) + 1))
  else 0

noncomputable def residualFactor (n : ℕ) : ℝ := 1 - residualCorrection n

noncomputable def residualProduct : ℝ := ∏' n : ℕ, residualFactor n

/-- The reciprocal-zeta Euler factor, with the prime 2 omitted. -/
private noncomputable def zetaOddFactor (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then 1 - 1 / (n : ℝ) ^ 2 else 1

private noncomputable def zetaInverseFactor (n : ℕ) : ℝ :=
  if n.Prime then (1 - 1 / (n : ℝ) ^ 2)⁻¹ else 1

private noncomputable def zetaInverseOddFactor (n : ℕ) : ℝ :=
  if n.Prime ∧ 2 < n then (1 - 1 / (n : ℝ) ^ 2)⁻¹ else 1

private theorem ctpFactor_eq_zetaOdd_mul_residual (n : ℕ) :
    ctpFactor n = zetaOddFactor n * residualFactor n := by
  unfold ctpFactor zetaOddFactor residualFactor residualCorrection
  split_ifs with hn
  · have hnR : (2 : ℝ) < n := by exact_mod_cast hn.2
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (n : ℝ) ≠ 0 := by linarith
    have h3 : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp
    ring
  · ring

/- The next three lemmas adapt the real/complex Euler-product transfer in
   AxiomMath/PrimeGapsLib, PrimeGapsTheory/Arithmetic/EulerProducts.lean,
   commit 1faa7b14e82ddebc2772dfb9153922f01b106477 (Apache-2.0). -/
private theorem hasProd_ofReal {ι : Type*} {f : ι → ℝ} {a : ℝ} :
    HasProd (fun i => (f i : ℂ)) (a : ℂ) ↔ HasProd f a := by
  have hemb : Topology.IsEmbedding ((↑) : ℝ → ℂ) := Complex.isometry_ofReal.isEmbedding
  unfold HasProd
  rw [hemb.tendsto_nhds_iff]
  constructor <;> exact fun h => h.congr fun s => by simp [Complex.ofReal_prod]

private theorem cpow_neg_two (p : ℂ) : p ^ (-(2 : ℂ)) = 1 / p ^ 2 := by
  rw [Complex.cpow_neg, Complex.cpow_two]
  simp

private theorem riemannZeta_two_ofReal :
    riemannZeta 2 = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by
  rw [riemannZeta_two]
  push_cast
  ring

private theorem zetaInversePrime_hasProd :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ) ^ 2)⁻¹)
      (Real.pi ^ 2 / 6) := by
  have hcomplex := riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)
  have hterm : (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-(2 : ℂ)))⁻¹) =
      (fun p : Nat.Primes => (((1 - 1 / (p : ℝ) ^ 2)⁻¹ : ℝ) : ℂ)) := by
    funext p
    rw [cpow_neg_two]
    push_cast
    ring
  rw [riemannZeta_two_ofReal, hterm] at hcomplex
  exact hasProd_ofReal.mp hcomplex

private theorem zetaInverseFactor_hasProd :
    HasProd zetaInverseFactor (Real.pi ^ 2 / 6) := by
  have hnat := (Nat.Primes.hasProd_iff_hasProd_ite
    (f := fun n : ℕ => (1 - 1 / (n : ℝ) ^ 2)⁻¹)).mp zetaInversePrime_hasProd
  change HasProd (fun n : ℕ => if n.Prime then (1 - 1 / (n : ℝ) ^ 2)⁻¹ else 1)
    (Real.pi ^ 2 / 6)
  exact hnat

private theorem zetaInverseOddFactor_hasProd :
    HasProd zetaInverseOddFactor (Real.pi ^ 2 / 8) := by
  have htwo : HasProd (fun n : ℕ => if n = 2 then (3 / 4 : ℝ) else 1) (3 / 4 : ℝ) :=
    hasProd_ite_eq 2 (3 / 4 : ℝ)
  have hprod := htwo.mul zetaInverseFactor_hasProd
  have hfun : (fun n : ℕ => (if n = 2 then (3 / 4 : ℝ) else 1) *
      zetaInverseFactor n) = zetaInverseOddFactor := by
    funext n
    by_cases h2 : n = 2
    · subst n
      norm_num [zetaInverseFactor, zetaInverseOddFactor]
    · have hprime : n.Prime → 2 < n := by
        intro hp
        have hp2 := hp.two_le
        omega
      by_cases hp : n.Prime
      · simp [zetaInverseFactor, zetaInverseOddFactor, h2, hp, hprime hp]
      · simp [zetaInverseFactor, zetaInverseOddFactor, h2, hp]
  rw [hfun] at hprod
  have hvalue : (3 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 8 := by ring
  rw [hvalue] at hprod
  exact hprod

private theorem residualFactor_eq_ctp_mul_zetaInverseOddFactor (n : ℕ) :
    residualFactor n = ctpFactor n * zetaInverseOddFactor n := by
  by_cases hn : n.Prime ∧ 2 < n
  · have hnR : (2 : ℝ) < n := by exact_mod_cast hn.2
    have hbase : (1 : ℝ) - 1 / (n : ℝ) ^ 2 ≠ 0 := by
      have hp : (1 : ℝ) < (n : ℝ) ^ 2 := by nlinarith
      have hq : 1 / (n : ℝ) ^ 2 < 1 :=
        (div_lt_one₀ (sq_pos_of_pos (by linarith))).mpr hp
      exact ne_of_gt (sub_pos.mpr hq)
    have hf : ctpFactor n =
        (1 - 1 / (n : ℝ) ^ 2) * residualFactor n := by
      simpa only [zetaOddFactor, if_pos hn] using ctpFactor_eq_zetaOdd_mul_residual n
    rw [hf]
    simp only [zetaInverseOddFactor, if_pos hn]
    calc
      residualFactor n = residualFactor n *
          ((1 - 1 / (n : ℝ) ^ 2) * (1 - 1 / (n : ℝ) ^ 2)⁻¹) := by
        rw [mul_inv_cancel₀ hbase, mul_one]
      _ = (1 - 1 / (n : ℝ) ^ 2) * residualFactor n *
          (1 - 1 / (n : ℝ) ^ 2)⁻¹ := by ring
  · simp [residualFactor, residualCorrection, ctpFactor,
      zetaInverseOddFactor, hn]

theorem residualFactor_hasProd :
    HasProd residualFactor (Ctp * (Real.pi ^ 2 / 8)) := by
  have hctp : HasProd ctpFactor Ctp := by
    simpa only [Ctp] using ctpFactor_multipliable.hasProd
  exact (hctp.mul zetaInverseOddFactor_hasProd).congr_fun
    residualFactor_eq_ctp_mul_zetaInverseOddFactor

theorem residualFactor_multipliable : Multipliable residualFactor :=
  residualFactor_hasProd.multipliable

/-- Exact reciprocal-Euler reduction of the accepted gap-six coefficient. -/
theorem C_six_eq_euler : C 6 = (32 / Real.pi ^ 2) * residualProduct := by
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hprod : residualProduct = Ctp * (Real.pi ^ 2 / 8) := by
    exact residualFactor_hasProd.tprod_eq
  rw [C_six, hprod]
  field_simp
  ring

end Gap6
