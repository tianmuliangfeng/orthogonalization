import Mathlib.Probability.Distributions.Gamma
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Squared independent standard normal coordinates in Appendix G. -/
namespace MuonOutlier.GaussianSquares
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section

/-- On the positive half-line the absolute Gaussian integral has the
Jacobian of x² and the density of Gamma(shape=1/2, rate=1/2). -/
theorem square_jacobian {x : ℝ} (hx : 0 < x) :
    x * gammaPDFReal (1/2) (1/2) (x^2) = gaussianPDFReal 0 1 x := by
  have hpow : (x^2)^((1/2:ℝ)-1) = x⁻¹ := by
    rw [show (1/2:ℝ)-1 = -(1/2) by norm_num, rpow_neg (sq_nonneg x),
      ← sqrt_eq_rpow, Real.sqrt_sq hx.le]
  rw [gammaPDFReal, ite_eq_left (sq_nonneg _), hpow, Gamma_one_half_eq, ← sqrt_eq_rpow,
      Real.sqrt_div (by norm_num), Real.sqrt_one, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have hs : 0 < Real.sqrt 2 := by positivity
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  rw [show -(1/2 * x^2) = -(x^2)/2 by ring]
  field_simp

/-- Squaring a standard Gaussian changes the integral of any real-valued
test function to that under a Gamma(1/2,1/2) law. The change of variables
does not require smoothness of the test. -/
theorem square_test (f : ℝ → ℝ) :
    (∫ x, f (x^2) ∂gaussianReal 0 1) =
      ∫ y, f y ∂gammaMeasure (1/2) (1/2) := by
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have hp := integral_fun_norm_addHaar (volume : Measure ℝ)
    (fun x => gaussianPDFReal 0 1 x * f (x^2))
  have even (x : ℝ) : gaussianPDFReal 0 1 |x| = gaussianPDFReal 0 1 x := by
    simp [gaussianPDFReal]
  simp only [even, Real.norm_eq_abs, sq_abs, Module.finrank_self, Nat.sub_self, pow_zero,
    one_smul, Real.volume_real_ball (a := 0) (by norm_num : (0:ℝ) ≤ 1), mul_one,
    smul_eq_mul, one_mul] at hp
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  simp only [smul_eq_mul]
  rw [hp, ← integral_const_mul]
  let g := fun y => gammaPDFReal (1/2) (1/2) y * f y
  have hsub := integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0:ℝ) < 2)
  norm_num only [Real.rpow_two, show (2:ℝ)-1 = 1 by norm_num, rpow_one, smul_eq_mul] at hsub
  have hpos : (∫ x in Ioi 0, 2 * (gaussianPDFReal 0 1 x * f (x^2))) = ∫ y in Ioi 0, g y := by
    rw [← hsub]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change 2 * (gaussianPDFReal 0 1 x * f (x^2)) = (2*x) * (gammaPDFReal _ _ (x^2) * f (x^2))
    rw [← square_jacobian hx]
    ring
  rw [hpos, ← integral_Ici_eq_integral_Ioi]
  have hzero y (hy : y ∉ Ici (0:ℝ)) : g y = 0 := by
    change ¬0 ≤ y at hy
    simp [g, gammaPDFReal, hy]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero, gammaMeasure]
  unfold gammaPDF
  rw [
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_gammaPDFReal _ _).ennreal_ofReal)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
  simp only [g, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hhalf hhalf _), smul_eq_mul]

/-- Equality of the full pushforward measures, including the boundary at zero. -/
theorem square_standard_normal :
    (gaussianReal 0 1).map (fun x : ℝ => x^2) = gammaMeasure (1/2) (1/2) := by
  have := isProbabilityMeasure_gammaMeasure (a := 1/2) (r := 1/2) (by norm_num) (by norm_num)
  apply Measure.ext
  intro s hs
  have H := square_test (s.indicator (fun _ => (1:ℝ)))
  rw [← integral_map (by fun_prop : AEMeasurable (fun x : ℝ => x^2) (gaussianReal 0 1))
    (aestronglyMeasurable_const.indicator hs),
    integral_indicator hs, integral_indicator hs, setIntegral_const, setIntegral_const] at H
  simp only [smul_eq_mul, mul_one] at H
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp H

/-- Independent standard Gaussian coordinates have a joint vector of
squares whose law is the product of the rate-one-half Gamma laws. -/
theorem independent_squares_law {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 1) :
    μ.map (fun ω i => (X i ω)^2) = Measure.pi (fun _ : ι => gammaMeasure (1/2) (1/2)) := by
  let g := fun _ : ι => fun x : ℝ => x^2
  have hg (i : ι) : Measurable (g i) := by unfold g; fun_prop
  have h := hind.comp g hg
  have hp := h.map_fun_eq_pi_map (fun i => ((hg i).comp (hX i)).aemeasurable)
  have hi (i : ι) : μ.map (g i ∘ X i) = gammaMeasure (1/2) (1/2) := by
    rw [← Measure.map_map (hg i) (hX i), hlaw i]
    exact square_standard_normal
  simp only [hi] at hp
  simpa [g, Function.comp_apply] using hp

/-- Exact expectation for any measurable function of the vector of squares.
The test can first sum and rescale blocks of coordinates, so this expression
already integrates over the underlying independent gamma coordinates. -/
theorem independent_squares_test {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hlaw : ∀ i, μ.map (X i) = gaussianReal 0 1)
    (f : (ι → ℝ) → ℝ) (hf : Measurable f) :
    (∫ ω, f (fun i => (X i ω)^2) ∂μ) =
      ∫ y, f y ∂Measure.pi (fun _ : ι => gammaMeasure (1/2) (1/2)) := by
  have hm : Measurable (fun ω i => (X i ω)^2) := Measurable.of_eval (fun i => (hX i).pow_const 2)
  rw [← independent_squares_law μ X hX hind hlaw, integral_map hm.aemeasurable hf.aestronglyMeasurable]

end
end MuonOutlier.GaussianSquares
