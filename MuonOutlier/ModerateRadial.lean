import MuonOutlier.MatchedMatrixInputs
import MuonOutlier.ModerateTails

/-! The exact radial Jensen comparison required by the E.3 finite-width bounds. -/
namespace MuonOutlier.Moderate
open MeasureTheory ProbabilityTheory Real MatrixBlockObjective MatchedMatrix GaussianDirection
open scoped BigOperators
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem gaussian_radial_mean (n : ℕ) : (∫ r, r ∂gaussianRadialLaw n) = meanRadius n := by
  rw [gaussianRadialLaw_eq, integral_map
    (show Measurable (@RadialMoments.gaussianRadius n) by unfold RadialMoments.gaussianRadius; fun_prop).aemeasurable
    (by fun_prop)]
  rfl

/-- The convex positive part transfers normalized Gaussian hinge bounds to
a Haar sphere with amplitude scaled by the mean chi radius. -/
theorem sphere_hinge_le_gaussian {m : ℕ} (q : Space m →L[ℝ] F) (D : ℝ) :
    (∫ x, max (meanRadius (m+1)*‖q x‖-D) 0 ∂ambientSphere (m+1)) ≤
    ∫ g, max ((sqrt (m+1:ℕ))⁻¹*‖q g‖-D) 0 ∂stdGaussian (Space m) := by
  let ρ := gaussianRadialLaw (m+1)
  let μ := ambientSphere (m+1)
  have hrm : Measurable (@normalRadius (m+1)) := by unfold normalRadius; fun_prop
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).mpr inferInstance
  have hri : Integrable id ρ := by
    change Integrable id ((stdGaussian _).map normalRadius)
    rw [integrable_map_measure aestronglyMeasurable_id hrm.aemeasurable]
    exact (IsGaussian.integrable_id (μ:=stdGaussian (Space m))).norm.div_const _
  have hr0 : ∀ᵐ r ∂ρ, 0 ≤ r := by
    change ∀ᵐ r ∂(stdGaussian _).map normalRadius, 0 ≤ r
    rw [ae_map_iff hrm.aemeasurable measurableSet_Ici]
    exact ae_of_all _ (fun x => div_nonneg (norm_nonneg _) (sqrt_nonneg _))
  have hμq : Integrable (fun x : Space m => ‖q x‖) μ := q.integrable_comp ambientSphere_integrable |>.norm
  let G := fun p : ℝ × Space m => max (‖q (p.1 • p.2)‖-D) 0
  have hG : Integrable G (ρ.prod μ) := by
    have hh := hri.norm.mul_prod hμq
    convert! (hh.sub (integrable_const D)).sup (integrable_const 0) using 1
    ext x
    simp [G,norm_smul]
  have hh (x : Space m) : max (meanRadius (m+1)*‖q x‖-D) 0 ≤ ∫ r, G (r,x) ∂ρ := by
    have hi : Integrable (fun r => G (r,x)) ρ := by
      convert! ((hri.norm.mul_const ‖q x‖).sub (integrable_const D)).sup (integrable_const 0) using 1
      ext r
      simp [G,norm_smul]
    apply max_le _ (integral_nonneg fun _ => le_max_right _ _)
    have hlin : (∫ r, r*‖q x‖-D ∂ρ) = meanRadius (m+1)*‖q x‖-D := by
      have hir : Integrable (fun r : ℝ => r*‖q x‖) ρ := hri.mul_const _
      rw [integral_sub hir (integrable_const (μ:=ρ) D),integral_mul_const]
      simp only [integral_const,probReal_univ,one_smul]
      rw [show (∫ r, r ∂ρ) = _ from gaussian_radial_mean (m+1)]
    rw [← hlin]
    apply integral_mono_ae ((hri.mul_const _).sub (integrable_const _)) hi
    filter_upwards [hr0] with r hr
    change r*‖q x‖-D ≤ max (‖q (r • x)‖-D) 0
    rw [map_smul,norm_smul,Real.norm_of_nonneg hr]
    exact le_max_left _ _
  have h := integral_mono (((hμq.const_mul _).sub (integrable_const D)).sup (integrable_const 0))
    hG.integral_prod_right hh
  rw [← integral_prod_symm _ hG] at h
  let cost := fun x : Space m => max (‖q x‖-D) 0
  have hm : Measurable cost := ((q.continuous.norm.sub continuous_const).max continuous_const).measurable
  have hlaw := congrArg (fun ν : Measure (Space m) => ∫ x, cost x ∂ν) (independent_product_reconstruction m)
  change (∫ x, cost x ∂Measure.map _ _) = (∫ x, cost x ∂Measure.map _ _) at hlaw
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable,integral_map (by fun_prop) hm.aestronglyMeasurable] at hlaw
  change (∫ p, G p ∂ρ.prod μ) = _ at hlaw
  change (∫ x, max (meanRadius (m+1)*‖q x‖-D) 0 ∂μ) ≤ ∫ p, G p ∂ρ.prod μ at h
  rw [hlaw] at h
  simpa only [cost,map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))] using h

end
end MuonOutlier.Moderate
