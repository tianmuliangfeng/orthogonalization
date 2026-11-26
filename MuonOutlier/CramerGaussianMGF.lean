import MuonOutlier.QuadraticSign
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Independence.Integration

/-! The extended nonnegative Gaussian quadratic MGF, including its divergence. -/
namespace MuonOutlier.Cramer
open MeasureTheory ProbabilityTheory Real Set Matrix
open scoped ENNReal
noncomputable section

def scalarMGF (a : ℝ) := ∫⁻ x : ℝ,ENNReal.ofReal (exp (a*x^2)) ∂gaussianReal 0 1

theorem scalar_integral (a : ℝ) : scalarMGF a=ENNReal.ofReal (sqrt (2*π))⁻¹ *
    ∫⁻ x : ℝ,ENNReal.ofReal (exp (-((1-2*a)/2)*x^2)) := by
  rw [scalarMGF,gaussianReal_of_var_ne_zero _ one_ne_zero,lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  rw [←lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro x
  unfold gaussianPDF gaussianPDFReal
  simp only [NNReal.coe_one,mul_one,sub_zero,Pi.mul_apply]
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (sqrt_nonneg _)),mul_assoc,
    ←ENNReal.ofReal_mul (exp_pos _).le,←exp_add]
  congr 3
  ring

theorem scalar_finite {a : ℝ} (ha : 0<1-2*a) :
    scalarMGF a=ENNReal.ofReal ((sqrt (1-2*a))⁻¹) := by
  rw [scalar_integral,← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (half_pos ha))
    (ae_of_all _ fun x=>(exp_pos _).le),integral_gaussian,
    ←ENNReal.ofReal_mul (inv_nonneg.mpr (sqrt_nonneg _))]
  congr 1
  apply (sq_eq_sq₀ (mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (sqrt_nonneg _)) (inv_nonneg.mpr (sqrt_nonneg _))).mp
  rw [mul_pow,inv_pow,inv_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),sq_sqrt ha.le]
  field_simp [ha.ne',pi_pos.ne']

theorem scalar_infinite {a : ℝ} (ha : 1-2*a≤0) : scalarMGF a=⊤ := by
  rw [scalar_integral]
  have hh : (∫⁻ x : ℝ,ENNReal.ofReal (exp (-((1-2*a)/2)*x^2)))=⊤ := by
    apply eq_top_iff.mpr
    calc
      ⊤ = ∫⁻ _x : ℝ,(1:ENNReal) := by simp
      _ ≤ _ := lintegral_mono (fun x=>by
        rw [←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_exp (mul_nonneg (by linarith) (sq_nonneg x))))
  rw [hh,ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sqrt_pos.mpr (by positivity)))).ne'

theorem scalar_ne_zero (a : ℝ) : scalarMGF a≠0 := by
  by_cases h : 0<1-2*a
  · rw [scalar_finite h]; exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (sqrt_pos.mpr h))).ne'
  · rw [scalar_infinite (not_lt.mp h)]; exact ENNReal.top_ne_zero

def gaussianMGF {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) :=
  ∫⁻ g : EuclideanSpace ℝ (Fin n),ENNReal.ofReal (exp (dotProduct g.ofLp (H.mulVec g.ofLp))) ∂stdGaussian _

theorem gaussianMGF_product {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsHermitian) :
    gaussianMGF H=∏ i,scalarMGF (hH.eigenvalues i) := by
  let μ := fun _ : Fin n=>gaussianReal 0 1
  let F := fun (i : Fin n) (x:ℝ)=>ENNReal.ofReal (exp (hH.eigenvalues i*x^2))
  have hm i : Measurable (F i) := by unfold F; fun_prop
  rw [gaussianMGF,stdGaussian_eq_map_pi_orthonormalBasis hH.eigenvectorBasis,lintegral_map (by
    unfold dotProduct Matrix.mulVec; fun_prop) (by fun_prop)]
  have he (x : Fin n→ℝ) : ENNReal.ofReal (exp (∑ i,hH.eigenvalues i*(x i)^2))=∏ i,F i (x i) := by
    rw [Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun i _=>(exp_pos _).le)]
  simp_rw [QuadraticSign.gaussian_eigenbasis_quadratic H hH,he]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ (iIndepFun_pi (μ:=μ) fun i=>(hm i).aemeasurable)
    (fun i=>(hm i).comp (measurable_pi_apply i))]
  exact Finset.prod_congr rfl fun i _=>(measurePreserving_eval μ i).lintegral_comp (hm i)

end
end MuonOutlier.Cramer
