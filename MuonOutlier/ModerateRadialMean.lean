import MuonOutlier.ModerateRadial

namespace MuonOutlier.Moderate
open MeasureTheory ProbabilityTheory Real MatrixBlockObjective MatchedMatrix GaussianDirection
open scoped BigOperators
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The mean norm of every linear image of the normalized Gaussian factors
into the mean chi radius and the Haar-sphere mean norm. -/
theorem gaussian_norm_mean_eq {m : ℕ} (q : Space m →L[ℝ] F) :
    (∫ g, (sqrt (m+1:ℕ))⁻¹*‖q g‖ ∂stdGaussian (Space m)) =
      meanRadius (m+1)*(∫ x, ‖q x‖ ∂ambientSphere (m+1)) := by
  let ρ := gaussianRadialLaw (m+1)
  let μ := ambientSphere (m+1)
  have hrm : Measurable (@normalRadius (m+1)) := by unfold normalRadius; fun_prop
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).mpr inferInstance
  have hr0 : ∀ᵐ r ∂ρ, 0 ≤ r := by
    change ∀ᵐ r ∂(stdGaussian _).map normalRadius, 0 ≤ r
    rw [ae_map_iff hrm.aemeasurable measurableSet_Ici]
    exact ae_of_all _ (fun x => div_nonneg (norm_nonneg _) (sqrt_nonneg _))
  have h := congrArg (fun ν : Measure (Space m) => ∫ x, ‖q x‖ ∂ν) (independent_product_reconstruction m)
  change (∫ x, ‖q x‖ ∂Measure.map _ _) = (∫ x, ‖q x‖ ∂Measure.map _ _) at h
  rw [integral_map (by fun_prop) q.continuous.norm.aestronglyMeasurable,
    integral_map (by fun_prop) q.continuous.norm.aestronglyMeasurable] at h
  simp only [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (sqrt_nonneg _))] at h
  rw [← h,integral_prod_mul (fun r : ℝ => ‖r‖) (fun x : Space m => ‖q x‖)]
  congr 1
  calc
    _ = ∫ r, r ∂ρ := integral_congr_ae (hr0.mono (fun _ hr => Real.norm_of_nonneg hr))
    _ = _ := gaussian_radial_mean _

end
end MuonOutlier.Moderate
