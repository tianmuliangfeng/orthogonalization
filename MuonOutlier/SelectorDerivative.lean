import MuonOutlier.SelectorKink
import MuonOutlier.SphereCap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Interchanging the one-sided derivative with the Haar sphere integral. -/
namespace MuonOutlier.Selector
open Set Real MeasureTheory Filter SphereGain
open scoped Topology
noncomputable section

theorem abs_extension {H : ℝ→ℝ} (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0)) :
    ConvexOn ℝ univ (fun r:ℝ=>H |r|) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have hle : |a*x+b*y|≤a*|x|+b*|y| := by
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  have hm₁ : |a*x+b*y|∈Ici (0:ℝ) := Set.mem_Ici.mpr (abs_nonneg (a*x+b*y))
  have hm₂ : a*|x|+b*|y|∈Ici (0:ℝ) := add_nonneg (mul_nonneg ha (abs_nonneg _)) (mul_nonneg hb (abs_nonneg _))
  have hx : |x|∈Ici (0:ℝ) := Set.mem_Ici.mpr (abs_nonneg x)
  have hy : |y|∈Ici (0:ℝ) := Set.mem_Ici.mpr (abs_nonneg y)
  exact (hm hm₁ hm₂ hle).trans (hH.2 hx hy ha hb hab)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {n : ℕ} [NeZero n]
local notation "μ" => uniformSphere n

omit [InnerProductSpace ℝ F] in
theorem displacement_continuous {X : Type*} [TopologicalSpace X] {q : X→F} (hq : Continuous q)
    {H : ℝ→ℝ} (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0)) :
    Continuous (fun z=>H ‖q z‖) := by
  have hh : Continuous (fun r:ℝ=>H |r|) := (abs_extension hH hm).locallyLipschitz.continuous
  simpa only [Function.comp_def,abs_of_nonneg (norm_nonneg _)] using hh.comp hq.norm

theorem expected_integrable {H : ℝ→ℝ} (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0))
    (Q : Fin n→F) : Integrable (fun z=>H ‖action Q z‖) μ :=
  (displacement_continuous (action_continuous Q) hH hm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem expected_right_derivative {H : ℝ→ℝ} (hH : ConvexOn ℝ (Ici 0) H)
    (hm : MonotoneOn H (Ici 0)) {c : ℝ} (hc : 0<c)
    (P D : Fin n→F) (hP : Orthonormal ℝ P) :
    Tendsto (fun t:ℝ=>((∫ z,H ‖c • action P z+t • action D z‖ ∂μ)-H c)/t) (𝓝[>] 0)
      (𝓝 (∫ z,max (leftSlope H c*inner ℝ (action P z) (action D z))
        (rightSlope H c*inner ℝ (action P z) (action D z)) ∂μ)) := by
  let R := fun (t:ℝ) (z:Direction n)=> ‖c • action P z+t • action D z‖
  let V := fun (t:ℝ) z=>(H (R t z)-H c)/t
  have hct (t:ℝ) : Continuous (fun z=>H (R t z)) := displacement_continuous (by fun_prop) hH hm
  have hzi (t:ℝ) : Integrable (fun z=>H (R t z)) μ := (hct t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq (t:ℝ) : (∫ z,V t z ∂μ)=((∫ z,H (R t z) ∂μ)-H c)/t := by
    rw [show (∫ z,V t z ∂μ)=(∫ z,H (R t z)-H c ∂μ)/t from integral_div t (fun z=>H (R t z)-H c),
      integral_sub (hzi _) (integrable_const _)]
    simp
  simp_rw [←show ∀ t, (∫ z,V t z ∂μ)=((∫ z,H ‖c • action P z+t • action D z‖ ∂μ)-H c)/t from heq]
  apply tendsto_integral_filter_of_norm_le_const
  · exact Eventually.of_forall fun t=>(((hct t).sub continuous_const).div_const t).aestronglyMeasurable
  · obtain ⟨K,U,hU,hLip⟩ := (abs_extension hH hm).locallyLipschitz c
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image (action_continuous D).norm.continuousOn
    let L := max 1 M
    have hL : 0<L := zero_lt_one.trans_le (le_max_left ..)
    have hDL (z : Direction n) : ‖action D z‖≤L := (hM ⟨z,Set.mem_univ _,rfl⟩).trans (le_max_right ..)
    refine ⟨(K:ℝ)*L,?_⟩
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi 0),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (div_pos hε hL))] with t ht htε
    exact ae_of_all _ fun z=>by
      have ht0 : 0<t := ht
      have hunit := frame_action_norm P hP z
      have hbase : ‖c • action P z‖=c := by simp [norm_smul,hunit,abs_of_pos hc]
      have hdist : dist (R t z) c≤t*L := by
        rw [←hbase,Real.dist_eq]
        apply le_trans (abs_norm_sub_norm_le ..)
        simpa only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht0] using
          mul_le_mul_of_nonneg_left (hDL z) ht0.le
      have hzu : R t z∈U := hball (hdist.trans_lt ((lt_div_iff₀ hL).mp htε))
      have hcu : c∈U := mem_of_mem_nhds hU
      have hbound := hLip.dist_le_mul (x:=R t z) (y:=c) hzu hcu
      simp only [abs_of_nonneg (show 0≤R t z from norm_nonneg _),abs_of_pos hc] at hbound
      change ‖(H (R t z)-H c)/t‖≤_
      rw [Real.norm_eq_abs,abs_div,abs_of_pos ht0,div_le_iff₀ ht0]
      calc
        |H (R t z)-H c|≤(K:ℝ)*dist (R t z) c := by simpa [Real.dist_eq,R] using hbound
        _ ≤ (K:ℝ)*(t*L) := mul_le_mul_of_nonneg_left hdist K.coe_nonneg
        _ = _ := by ring
  · exact ae_of_all _ fun z=>kink_ray_derivative hH _ _ hc (frame_action_norm P hP z)

end
end MuonOutlier.Selector
