import MuonOutlier.RankDeficient
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! Differentiation and global support of the spherical matrix hinge
at every scale with zero mass on its kink. -/
namespace MuonOutlier.RankDerivative
open MeasureTheory Filter Set Real RankDeficient SphereGain
open scoped Topology
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
local notation "U" => Update n F
local instance (priority := 2000) : TopologicalSpace (U →L[ℝ] ℝ) :=
  (inferInstance : PseudoMetricSpace (U →L[ℝ] ℝ)).toUniformSpace.toTopologicalSpace
local instance (priority := 2000) : ContinuousENorm (U →L[ℝ] ℝ) :=
  @SeminormedAddGroup.toContinuousENorm (U →L[ℝ] ℝ) inferInstance

def sample (c : ℝ) (P : U) (z : Direction n) : U →L[ℝ] ℝ :=
  if c<‖P z.val‖ then (‖P z.val‖)⁻¹ •
    (innerSL ℝ (P z.val)).comp (ContinuousLinearMap.apply ℝ F z.val) else 0

theorem sample_apply (c : ℝ) (P D : U) (z : Direction n) : sample c P z D =
    if c<‖P z.val‖ then (‖P z.val‖)⁻¹*inner ℝ (P z.val) (D z.val) else 0 := by
  unfold sample
  by_cases h : c<‖P z.val‖ <;> simp [h]

theorem sample_derivative {c : ℝ} (hc : 0<c) (P : U) (z : Direction n)
    (h : ‖P z.val‖≠c) : HasFDerivAt (fun Q : U => hinge c Q z) (sample c P z) P := by
  have cont : Continuous (fun Q : U => ‖Q z.val‖) := by fun_prop
  rcases lt_or_gt_of_ne h with hl | hg
  · rw [sample,ite_eq_right hl.not_gt]
    apply (hasFDerivAt_const (0:ℝ) P).congr_of_eventuallyEq
    filter_upwards [cont.continuousAt.eventually (gt_mem_nhds hl)] with Q hQ
    exact max_eq_right (sub_nonpos.mpr hQ.le)
  let ev := ContinuousLinearMap.apply ℝ F z.val
  have hpos : 0<‖P z.val‖ := hc.trans hg
  have hd := (ev.hasFDerivAt (x:=P)).norm_sq.sqrt (pow_ne_zero 2 hpos.ne')
  have hn : HasFDerivAt (fun Q : U => ‖Q z.val‖) ((‖P z.val‖)⁻¹ • (innerSL ℝ (P z.val)).comp ev) P := by
    convert hd using 1
    · funext Q; exact (sqrt_sq (norm_nonneg _)).symm
    · ext D
      simp only [sqrt_sq (norm_nonneg _),smul_apply,smul_eq_mul,add_apply,
        ContinuousLinearMap.comp_apply,innerSL_apply_apply,ev,ContinuousLinearMap.apply_apply,two_smul]
      field_simp [hpos.ne'];ring
  rw [sample,ite_eq_left hg]
  apply (hn.sub_const c).congr_of_eventuallyEq
  filter_upwards [cont.continuousAt.eventually (lt_mem_nhds hg)] with Q hQ
  exact max_eq_left (sub_nonneg.mpr hQ.le)

variable [FiniteDimensional ℝ F]

theorem sample_measurable (c : ℝ) (P : U) : Measurable (sample c P) := by
  unfold sample
  have hP : Continuous (fun z : Direction n => P z.val) := P.continuous.comp continuous_subtype_val
  apply Measurable.ite (measurableSet_lt measurable_const hP.norm.measurable) _ measurable_const
  have hcomp := ((ContinuousLinearMap.compL ℝ U F ℝ).continuous₂.comp
    (((innerSL ℝ).continuous.comp hP).prodMk
      ((ContinuousLinearMap.apply ℝ F).continuous.comp continuous_subtype_val))).measurable
  exact hP.norm.measurable.inv.smul hcomp

omit [FiniteDimensional ℝ F] in
theorem hinge_integrable [NeZero n] (c : ℝ) (P : U) : Integrable (hinge c P) (uniformSphere n) :=
  (show Continuous (hinge c P) by unfold hinge;fun_prop).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem hinge_derivative [NeZero n] {c : ℝ} (hc : 0<c) (P : U)
    (hk : ∀ᵐ z ∂uniformSphere n, ‖P z.val‖≠c) :
    Integrable (sample c P) (uniformSphere n) ∧ HasFDerivAt (expectedHinge (Y:=F) c)
      (∫ z, sample c P z ∂uniformSphere n) P := by
  exact hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := uniformSphere n) (𝕜 := ℝ) (s := univ) (x₀ := P)
    (F := hinge c) (F' := sample c P) (bound := fun _ => (1:ℝ)) Filter.univ_mem
    (Eventually.of_forall fun Q => (hinge_integrable c Q).1) (hinge_integrable c P)
    (sample_measurable c P).aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa using ((hinge_lipschitz (Y := F) c z).lipschitzOnWith (s:=univ)))
    (integrable_const _) (hk.mono fun z hz => sample_derivative hc P z hz)

omit [FiniteDimensional ℝ F] in
theorem sample_support {c : ℝ} (hc : 0<c) (P Q : U) (z : Direction n) :
    hinge c P z+sample c P z (Q-P) ≤ hinge c Q z := by
  rw [sample_apply]
  by_cases h : c<‖P z.val‖
  · rw [ite_eq_left h]
    have hp := hc.trans h
    have hin := real_inner_le_norm (P z.val) (Q z.val)
    have hpair := (inv_mul_le_iff₀ hp).2 hin
    have hself : ‖P z.val‖⁻¹ * ‖P z.val‖^2 = ‖P z.val‖ := by field_simp
    simp only [sub_apply,inner_sub_right,real_inner_self_eq_norm_sq,mul_sub,hself]
    unfold hinge
    rw [max_eq_left (sub_nonneg.mpr h.le)]
    exact (by linarith : ‖P z.val‖-c + (‖P z.val‖⁻¹*inner ℝ (P z.val) (Q z.val)-‖P z.val‖) ≤ ‖Q z.val‖-c).trans (le_max_left _ _)
  · simp only [ite_eq_right h,hinge,max_eq_right (sub_nonpos.mpr (le_of_not_gt h)),zero_add]
    exact le_max_right _ _

theorem optimal_iff [NeZero n] {c B : ℝ} (hc : 0<c) (hB : 0≤B) (P : U)
    (hk : ∀ᵐ z ∂uniformSphere n, ‖P z.val‖≠c) (G : U →L[ℝ] ℝ) :
    (∀ Q : U, objective G B c P ≤ objective G B c Q) ↔ G=B • (∫ z, sample c P z ∂uniformSphere n) := by
  have hd := hinge_derivative hc P hk
  constructor
  · intro hm
    have H : IsLocalMin (objective G B c) P := Eventually.of_forall hm
    have h := H.hasFDerivAt_eq_zero ((hd.2.const_smul B).sub G.hasFDerivAt)
    exact (sub_eq_zero.mp h).symm
  · intro he Q
    have hi : Integrable (fun z => sample c P z (Q-P)) (uniformSphere n) :=
      hd.1.apply_continuousLinearMap (Q-P)
    have H := integral_mono ((hinge_integrable c P).add hi) (hinge_integrable c Q) (sample_support hc P Q)
    change (∫ z, hinge c P z+sample c P z (Q-P) ∂uniformSphere n) ≤ _ at H
    rw [integral_add (hinge_integrable c P) hi, ←ContinuousLinearMap.integral_apply hd.1] at H
    unfold objective expectedHinge
    rw [he];simp only [smul_apply,smul_eq_mul,map_sub] at *
    linarith [mul_le_mul_of_nonneg_left H hB]
end
end MuonOutlier.RankDerivative
