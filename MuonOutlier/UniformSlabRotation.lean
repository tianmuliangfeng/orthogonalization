import MuonOutlier.UniformSlabSpeed

/-! Fubini's theorem along Gaussian rotations, applied to a bounded
smooth transition of a quadratic form. -/
namespace MuonOutlier.UniformSlab
open MeasureTheory ProbabilityTheory Real Set Filter
open QuadraticSmallBall QuadraticSign
open scoped ENNReal
noncomputable section
variable {ι : Type*} [Fintype ι]

abbrev Pair (ι : Type*) := (ι → ℝ) × (ι → ℝ)

def speed (a : ι → ℝ) (p : Pair ι) := kernel (halfQuad a p.1) / area * |mixedQuad a p|

theorem speed_cont (a : ι → ℝ) : Continuous (speed a) := by
  unfold speed
  apply Continuous.mul
  · exact (kernel_cont.comp (by unfold halfQuad; fun_prop)).div_const _
  · unfold mixedQuad
    fun_prop

theorem speed_nonneg (a : ι → ℝ) (p : Pair ι) : 0 ≤ speed a p :=
  mul_nonneg (div_nonneg (kernel_nonneg _) (by linarith [area_lower])) (abs_nonneg _)

theorem speed_int (a : ι → ℝ) : Integrable (speed a) ((white ι).prod (white ι)) := by
  have hcoord (i : ι) : Integrable (fun g : ι → ℝ => g i) (white ι) :=
    ((memLp_id_gaussianReal (μ:=0) (v:=1) 2).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)).integrable one_le_two
  have hmix : Integrable (mixedQuad a) ((white ι).prod (white ι)) := by
    unfold mixedQuad
    apply integrable_finsetSum
    intro i _
    exact ((hcoord i).const_mul (a i)).mul_prod (hcoord i)
  apply (hmix.abs.div_const area).mono' (speed_cont a).aestronglyMeasurable
  apply ae_of_all
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg (speed_nonneg a p)]
  unfold speed
  have hdiv : kernel (halfQuad a p.1)/area ≤ 1/area :=
    div_le_div_of_nonneg_right (kernel_le _) (by linarith [area_lower])
  simpa only [one_div,div_eq_inv_mul,mul_one] using! mul_le_mul_of_nonneg_right hdiv (abs_nonneg (mixedQuad a p))

theorem mean_rotation (a : ι → ℝ) :
    let μ := (white ι).prod (white ι)
    (∫ p, |ramp (halfQuad a p.2)-ramp (halfQuad a p.1)| ∂μ)
      ≤ (π/2) * ∫ p, speed a p ∂μ := by
  let μ := (white ι).prod (white ι)
  let T := π/2
  let ν := volume.restrict (Ioc 0 T)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let W := fun (t : ℝ) (p : Pair ι) => speed a (rotatePair t p)
  have hW : Measurable (Function.uncurry W) := by
    apply (speed_cont a).measurable.comp
    unfold rotatePair
    fun_prop
  have hrow (t) : Integrable (W t) μ :=
    (rotatePair_preserves t).integrable_comp_of_integrable (speed_int a)
  have he (t) : (∫ p, W t p ∂μ) = ∫ p, speed a p ∂μ := by
    have h := rotatePair_preserves (ι:=ι) t
    change (∫ p, speed a (rotatePair t p) ∂μ) = _
    rw [← integral_map h.measurable.aemeasurable (speed_cont a).aestronglyMeasurable,h.map_eq]
  have hi : Integrable (Function.uncurry W) (ν.prod μ) := by
    apply (integrable_prod_iff hW.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hrow, ?_⟩
    have hr (t p) : ‖W t p‖ = W t p := abs_of_nonneg (speed_nonneg a _)
    simp only [Function.uncurry_apply_pair, hr,he]
    exact integrable_const _
  have hD : Integrable (fun p : Pair ι => |ramp (halfQuad a p.2)-ramp (halfQuad a p.1)|) μ := by
    have hc : Continuous ramp := continuous_iff_continuousAt.mpr (fun t => (ramp_deriv t).continuousAt)
    apply (integrable_const (μ:=μ) (1:ℝ)).mono'
    · unfold halfQuad
      fun_prop
    · apply ae_of_all
      intro p
      rw [Real.norm_eq_abs,abs_abs,abs_le]
      constructor <;> linarith [(ramp_mem (halfQuad a p.2)).1,(ramp_mem (halfQuad a p.2)).2,
        (ramp_mem (halfQuad a p.1)).1,(ramp_mem (halfQuad a p.1)).2]
  have hbound (p : Pair ι) : |ramp (halfQuad a p.2)-ramp (halfQuad a p.1)| ≤ ∫ t, W t p ∂ν := by
    have h := path_bound hT (rotated_quad_deriv a p)
      (show Continuous (fun t => mixedQuad a (rotatePair t p)) by unfold mixedQuad rotatePair; fun_prop)
    rw [intervalIntegral.integral_of_le hT] at h
    simpa only [ν,W,speed,T,rotatePair,cos_pi_div_two,sin_pi_div_two,cos_zero,sin_zero,zero_mul,
      one_mul,zero_add,add_zero] using h
  have h := integral_mono hD hi.integral_prod_right hbound
  change _ ≤ ∫ p, ∫ t, W t p ∂ν ∂μ at h
  rw [← integral_integral_swap hi] at h
  simp only [he,ν,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hT,sub_zero] at h
  exact h

theorem sign_to_speed (a : ι → ℝ) (hne : ∃ i, a i ≠ 0) (htrace : ∑ i, a i = 0) :
    1/60 - (white ι).real {g | halfQuad a g ∈ Ioo 0 1} ≤
      (π/2) * ∫ p, speed a p ∂(white ι).prod (white ι) := by
  have hc (x : ι → ℝ) : (∑ i, (a i/2)*(x i^2-1)) = halfQuad a x := by
    simp [halfQuad, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_div, htrace]
  have hne' := hne.imp (fun _ hi => div_ne_zero hi (by norm_num : (2:ℝ) ≠ 0))
  have hp := diagonal_positive (fun i => a i/2) hne'
  have hn := diagonal_negative (fun i => a i/2) hne'
  simp_rw [hc] at hp hn
  have h := independent_ramp_lower (white ι) (Z:=halfQuad a) (by unfold halfQuad; fun_prop)
    ramp (continuous_iff_continuousAt.mpr (fun t => (ramp_deriv t).continuousAt)).measurable
    ramp_mem ramp_low ramp_high hp hn
  let D := fun p : Pair ι => |ramp (halfQuad a p.2)-ramp (halfQuad a p.1)|
  have hi : Integrable D ((white ι).prod (white ι)) := by
    have hc' : Continuous ramp := continuous_iff_continuousAt.mpr (fun t => (ramp_deriv t).continuousAt)
    apply (integrable_const (μ:=(white ι).prod (white ι)) (1:ℝ)).mono'
    · unfold D halfQuad; fun_prop
    · apply ae_of_all
      intro p
      unfold D
      rw [Real.norm_eq_abs,abs_abs,abs_le]
      constructor <;> linarith [(ramp_mem (halfQuad a p.2)).1,(ramp_mem (halfQuad a p.2)).2,
        (ramp_mem (halfQuad a p.1)).1,(ramp_mem (halfQuad a p.1)).2]
  change _ ≤ ∫ x, ∫ y, D (x,y) ∂white ι ∂white ι at h
  rw [← integral_prod D hi] at h
  exact h.trans (mean_rotation a)

end
end MuonOutlier.UniformSlab
