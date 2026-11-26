import MuonOutlier.ShellMatrix
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The derivative at a scaled full polar factor for any radial profile
differentiable at its common radius. -/
namespace MuonOutlier.SmoothPolar
open MeasureTheory Filter Set Real SphereGain ShellMatrix
open scoped Topology BigOperators
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "U" => E n →L[ℝ] F
local instance (priority := 2000) : TopologicalSpace (U →L[ℝ] ℝ) :=
  (inferInstance : PseudoMetricSpace (U →L[ℝ] ℝ)).toUniformSpace.toTopologicalSpace
local instance (priority := 2000) : ContinuousENorm (U →L[ℝ] ℝ) :=
  @SeminormedAddGroup.toContinuousENorm (U →L[ℝ] ℝ) inferInstance

def pairing (P : E n →ₗᵢ[ℝ] F) (z : Direction n) : U →L[ℝ] ℝ :=
  (innerSL ℝ (P z.val)).comp (ContinuousLinearMap.apply ℝ F z.val)

theorem sample_derivative (P : E n →ₗᵢ[ℝ] F) (z : Direction n) {c : ℝ} (hc : 0<c)
    {H : ℝ → ℝ} {h : ℝ} (hd : HasDerivAt H h c) :
    HasFDerivAt (fun Q : U => H ‖Q z.val‖) (h • pairing P z) (c • P.toContinuousLinearMap) := by
  let Q := c • P.toContinuousLinearMap
  let ev := ContinuousLinearMap.apply ℝ F z.val
  have hn : ‖Q z.val‖=c := by
    simp [Q,norm_smul,abs_of_pos hc,P.norm_map,mem_sphere_zero_iff_norm.mp z.property]
  have hd2 := (ev.hasFDerivAt (x:=Q)).norm_sq.sqrt (show ‖ev Q‖^2≠0 by change ‖Q z.val‖^2≠0; rw [hn]; positivity)
  have hn' : HasFDerivAt (fun A : U => ‖A z.val‖) (pairing P z) Q := by
    convert hd2 using 1
    · funext A; exact (sqrt_sq (norm_nonneg _)).symm
    · ext D
      simp only [sqrt_sq (norm_nonneg _),smul_apply,smul_eq_mul,add_apply,
        ContinuousLinearMap.comp_apply,innerSL_apply_apply,ev,ContinuousLinearMap.apply_apply,two_smul,pairing]
      rw [hn]
      simp only [Q,smul_apply,LinearIsometry.coe_toContinuousLinearMap,real_inner_smul_left]
      field_simp [hc.ne']
      ring
  rw [←hn] at hd
  exact hd.comp_hasFDerivAt Q hn'

theorem radius_lip (Q A : U) (z : Direction n) :
    |‖Q z.val‖-‖A z.val‖| ≤ ‖Q-A‖ := by
  apply (abs_norm_sub_norm_le _ _).trans
  exact ((Q-A).le_opNorm z.val).trans_eq (by rw [mem_sphere_zero_iff_norm.mp z.property,mul_one])

variable [FiniteDimensional ℝ F]

theorem expected_derivative [NeZero n] (P : E n →ₗᵢ[ℝ] F) {c : ℝ} (hc : 0<c)
    {H : ℝ → ℝ} (hcont : Continuous H) {h : ℝ} (hd : HasDerivAt H h c) :
    ∃ L : U →L[ℝ] ℝ,
      HasFDerivAt (fun Q : U => ∫ z, H ‖Q z.val‖ ∂uniformSphere n) L (c • P.toContinuousLinearMap) ∧
      ∀ D, L D = (h/n)*∑ i, inner ℝ (cols P.toContinuousLinearMap i) (cols D i) := by
  let Q := c • P.toContinuousLinearMap
  have hn (z : Direction n) : ‖Q z.val‖=c := by
    simp [Q,norm_smul,abs_of_pos hc,P.norm_map,mem_sphere_zero_iff_norm.mp z.property]
  obtain ⟨K,hK⟩ := Asymptotics.isBigO_iff.mp hd.isBigO_sub
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hK
  let f := fun (A : U) (z : Direction n) => H ‖A z.val‖
  let df := fun z : Direction n => h • pairing P z
  have hF A : Continuous (f A) := hcont.comp ((A.continuous.comp continuous_subtype_val).norm)
  have hpair : Continuous (pairing P) := by
    exact (ContinuousLinearMap.compL ℝ U F ℝ).continuous₂.comp
      (((innerSL ℝ).continuous.comp (P.continuous.comp continuous_subtype_val)).prodMk
      ((ContinuousLinearMap.apply ℝ F).continuous.comp continuous_subtype_val))
  have hDF : Continuous df := hpair.const_smul h
  have hb : ∀ᵐ z ∂uniformSphere n, ∀ A ∈ Metric.ball Q ε, ‖f A z-f Q z‖ ≤ |K| * ‖A-Q‖ := by
    filter_upwards with z
    intro A hq
    have hr := radius_lip A Q z
    rw [hn] at hr
    have hh : ‖A z.val‖ ∈ Metric.ball c ε := hr.trans_lt (by simpa [Metric.mem_ball,dist_eq_norm] using hq)
    have hh' := hball hh
    change ‖H ‖A z.val‖-H c‖ ≤ K*‖‖A z.val‖-c‖ at hh'
    change ‖H ‖A z.val‖-H ‖Q z.val‖‖ ≤ _
    rw [hn]
    exact hh'.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hr (abs_nonneg _)))
  obtain ⟨hi,hder⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip' (μ:=uniformSphere n)
    (𝕜:=ℝ) (F:=f) (F':=df) (bound:=fun _=>|K|) (Metric.ball_mem_nhds Q hε)
    (fun A _ => (hF A).aestronglyMeasurable)
    ((hF Q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hDF.aestronglyMeasurable hb (integrable_const _)
    (ae_of_all _ fun z => sample_derivative P z hc hd)
  refine ⟨_,hder,?_⟩
  intro D
  rw [ContinuousLinearMap.integral_apply hi]
  change (∫ z, h*inner ℝ (P z.val) (D z.val) ∂uniformSphere n) = _
  rw [integral_const_mul]
  have he (A : U) (z : Direction n) : A z.val = action (cols A) z := by
    calc _ = update (cols A) z.val := by rw [update_cols]
         _ = _ := update_apply _ _
  simp_rw [show ∀ z : Direction n, P z.val = action (cols P.toContinuousLinearMap) z from he P.toContinuousLinearMap,he D]
  rw [mean_inner_action _ (isotropic_of_rotationInvariant _ uniformSphere_rotationInvariant)]
  ring

end
end MuonOutlier.SmoothPolar
