import MuonOutlier.QuadraticSign
import MuonOutlier.GaussianDirection

/-! The quadratic halfspace estimate on normalized Haar surface measure. -/
namespace MuonOutlier.QuadraticSign
open MeasureTheory ProbabilityTheory SphereGain GaussianDirection
open scoped ENNReal NNReal BigOperators Matrix
noncomputable section

/-- Normalizing the Gaussian radius preserves the sign of every homogeneous
quadratic form. This gives the spherical probability in the proof of B.2. -/
theorem sphere_matrix_sign {m : ℕ} (H : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hH : H.IsHermitian) (ht : 0 ≤ H.trace) :
    ENNReal.ofReal (1/60) ≤ uniformSphere (m+1)
      {z | 0 ≤ dotProduct (fun i => coord i z) (H.mulVec (fun i => coord i z))} := by
  let S := {x : Space m | 0 ≤ dotProduct x.ofLp (H.mulVec x.ofLp)}
  have hS : MeasurableSet S := by
    apply measurableSet_le measurable_const
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have h := congrArg (fun μ : Measure (Space m) => μ S) (standard_direction_uniform m)
  change ((stdGaussian (Space m)).map direction) S =
      ((uniformSphere (m+1)).map (fun z => z.val)) S at h
  rw [Measure.map_apply (direction_measurable m) hS, Measure.map_apply measurable_subtype_coe hS] at h
  change _ ≤ uniformSphere (m+1) (Subtype.val ⁻¹' S)
  rw [← h]
  apply (gaussian_matrix_sign H hH ht).trans (measure_mono _)
  intro x hx
  change 0 ≤ dotProduct (‖x‖⁻¹ • x.ofLp) (H.mulVec (‖x‖⁻¹ • x.ofLp))
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hx)

end
end MuonOutlier.QuadraticSign
