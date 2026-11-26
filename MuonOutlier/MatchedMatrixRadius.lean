import MuonOutlier.MatchedMatrixDistribution
import MuonOutlier.GammaSums

/-! The exact gamma-ratio expression for the mean in Appendix H. -/
namespace MuonOutlier.MatchedMatrix
open MeasureTheory ProbabilityTheory RadialMoments GammaSums Real WithLp
noncomputable section

theorem gamma_sqrt_mean {a r : ℝ} (ha : 0<a) (hr : 0<r) :
    (∫ x, Real.sqrt x ∂gammaMeasure a r) =
      Real.Gamma (a+1/2)/(Real.Gamma a * Real.sqrt r) := by
  have ha' : 0 < a+1/2 := by linarith
  have := isProbabilityMeasure_gammaMeasure ha' hr
  let c := Real.Gamma (a+1/2)/(Real.Gamma a * Real.sqrt r)
  have hpdf : (∫ x, gammaPDFReal (a+1/2) r x) = 1 := by
    have h := gamma_integral ha' hr (fun _ => 1)
    simpa only [integral_const,probReal_univ,smul_eq_mul,mul_one,one_mul] using h.symm
  have he : ∀ᵐ x : ℝ ∂volume, gammaPDFReal a r x * Real.sqrt x =
      c * gammaPDFReal (a+1/2) r x := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with x hx
    by_cases h : 0<x
    · rw [gammaPDFReal,gammaPDFReal,ite_eq_left h.le,ite_eq_left h.le,
        show a+1/2-1 = (a-1)+(1/2) by ring,Real.rpow_add h,Real.rpow_add hr,
        ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
      unfold c
      field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos ha').ne', (Real.sqrt_pos.mpr hr).ne']
    · have hn := lt_of_le_of_ne (le_of_not_gt h) hx
      simp [gammaPDFReal,not_le_of_gt hn]
  rw [gamma_integral ha hr,integral_congr_ae he,integral_const_mul,hpdf,mul_one]

/-- With μ_n defined as the actual expectation of ‖g‖/√n, the exact
gamma ratio equals the manuscript's specified interval center. -/
theorem meanRadius_gamma {n : ℕ} (hn : 0<n) :
    meanRadius n = Real.sqrt (2/n) * Real.Gamma (((n:ℝ)+1)/2) / Real.Gamma ((n:ℝ)/2) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let μ := RadialMoments.standardProduct n
  let E := fun x : Fin n → ℝ => ∑ i, (x i)^2
  have hm : Measurable E := by unfold E; fun_prop
  have hs : μ.map E = gammaMeasure ((n:ℝ)/2) (1/2) := by
    have h := sum_standard_normal_squares μ (fun i (x : Fin n → ℝ) => x i)
      (fun i => measurable_pi_apply i) (iIndepFun_pi (X:=fun _ : Fin n => id) (fun _ => aemeasurable_id))
      (fun i => (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq)
    simpa [E] using h
  have hnorm (x : Fin n → ℝ) : ‖(toLp 2 x : EuclideanSpace ℝ (Fin n))‖ = Real.sqrt (E x) := by
    change _ = Real.sqrt (∑ i, ((toLp 2 x : EuclideanSpace ℝ (Fin n)) i)^2)
    rw [← EuclideanSpace.real_norm_sq_eq (toLp 2 x),Real.sqrt_sq (norm_nonneg _)]
  unfold meanRadius RadialMoments.gaussianRadius
  simp_rw [hnorm]
  change (∫ x, Real.sqrt (E x)/Real.sqrt n ∂μ) = _
  rw [integral_div,← integral_map hm.aemeasurable Real.continuous_sqrt.aestronglyMeasurable,hs,
    gamma_sqrt_mean (by positivity) (by norm_num)]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [show (n:ℝ)/2+1/2=((n:ℝ)+1)/2 by ring,Real.sqrt_div (by norm_num),Real.sqrt_div (by norm_num),
    Real.sqrt_one]
  field_simp [(Real.sqrt_pos.mpr hn').ne', (Real.Gamma_pos_of_pos (half_pos hn')).ne', (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']

end
end MuonOutlier.MatchedMatrix

