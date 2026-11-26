import MuonOutlier.Selector
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Continuous

/-! One-sided differentiation through a genuine scalar kink and the Euclidean norm. -/
namespace MuonOutlier.Selector
open Set Real Filter
open scoped Topology
noncomputable section

def leftSlope (H : ℝ→ℝ) (c : ℝ) := derivWithin H (Iio c) c
def rightSlope (H : ℝ→ℝ) (c : ℝ) := derivWithin H (Ioi c) c

theorem kink_order {H : ℝ→ℝ} (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0))
    {c : ℝ} (hc : 0<c) : 0≤leftSlope H c ∧ leftSlope H c≤rightSlope H c := by
  have hi : c∈interior (Ici (0:ℝ)) := by simpa using hc
  have hm0 : (0:ℝ)∈Ici (0:ℝ) := by simp
  have hs := hH.slope_le_leftDeriv_of_mem_interior hm0 hi hc
  rw [slope_def_field,sub_zero] at hs
  exact ⟨(div_nonneg (sub_nonneg.mpr (hm hm0 hc.le hc.le)) hc.le).trans hs,
    hH.leftDeriv_le_rightDeriv_of_mem_interior hi⟩

theorem kink_remainder {H : ℝ→ℝ} (hH : ConvexOn ℝ (Ici 0) H) {c : ℝ} (hc : 0<c) :
    let a:=leftSlope H c; let b:=rightSlope H c
    HasDerivAt (fun r=>H r-max (a*(r-c)) (b*(r-c))) 0 c := by
  let a:=leftSlope H c
  let b:=rightSlope H c
  let G:=fun r=>H r-max (a*(r-c)) (b*(r-c))
  have hi : c∈interior (Ici (0:ℝ)) := by simpa using hc
  have hab : a≤b := hH.leftDeriv_le_rightDeriv_of_mem_interior hi
  have hlin (k:ℝ) : HasDerivAt (fun r=>k*(r-c)) k c := by
    simpa using ((hasDerivAt_id c).sub_const c).const_mul k
  apply hasDerivAt_iff_tendsto_slope_left_right.mpr
  constructor
  · apply (hasDerivWithinAt_iff_tendsto_slope' (show c∉Iio c by simp)).mp
    have hd := (hH.hasDerivWithinAt_leftDeriv_of_mem_interior hi).sub (hlin a).hasDerivWithinAt
    change HasDerivWithinAt _ (a-a) (Iio c) c at hd
    rw [sub_self] at hd
    apply hd.congr (fun r hr=>?_) (by simp)
    change H r-max (a*(r-c)) (b*(r-c))=H r-a*(r-c)
    rw [max_eq_left (mul_le_mul_of_nonpos_right hab (sub_nonpos.mpr (le_of_lt hr)))]
  · apply (hasDerivWithinAt_iff_tendsto_slope' (show c∉Ioi c by simp)).mp
    have hd := (hH.hasDerivWithinAt_rightDeriv_of_mem_interior hi).sub (hlin b).hasDerivWithinAt
    change HasDerivWithinAt _ (b-b) (Ioi c) c at hd
    rw [sub_self] at hd
    apply hd.congr (fun r hr=>?_) (by simp)
    change H r-max (a*(r-c)) (b*(r-c))=H r-b*(r-c)
    rw [max_eq_right (mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr (le_of_lt hr)))]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_ray_deriv (u v : F) {c : ℝ} (hc : 0<c) (hu : ‖u‖=1) :
    HasDerivAt (fun t:ℝ=>‖c • u+t • v‖) (inner ℝ u v) 0 := by
  have h : HasDerivAt (fun t:ℝ=>c • u+t • v) v 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const v).const_add (c • u))
  have h₁ := h.norm_sq.sqrt (by simp [norm_smul,hu,hc.ne'])
  simp only [zero_smul,add_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hc,hu,mul_one,
    sqrt_sq hc.le,sqrt_sq (norm_nonneg _),real_inner_smul_left] at h₁
  convert h₁ using 1
  field_simp [hc.ne']

theorem kink_ray_derivative {H : ℝ→ℝ} (hH : ConvexOn ℝ (Ici 0) H) (u v : F) {c : ℝ}
    (hc : 0<c) (hu : ‖u‖=1) :
    Tendsto (fun t:ℝ=>(H ‖c • u+t • v‖-H c)/t) (𝓝[>] 0)
      (𝓝 (max (leftSlope H c*inner ℝ u v) (rightSlope H c*inner ℝ u v))) := by
  let a:=leftSlope H c
  let b:=rightSlope H c
  let r:=fun t:ℝ=>‖c • u+t • v‖
  let G:=fun x=>H x-max (a*(x-c)) (b*(x-c))
  have hr : HasDerivAt r (inner ℝ u v) 0 := norm_ray_deriv u v hc hu
  have he : r 0=c := by simp [r,norm_smul,hu,abs_of_pos hc]
  have hg : HasDerivAt G 0 (r 0) := he ▸ kink_remainder hH hc
  have hgr := (hg.comp 0 hr).tendsto_slope_zero_right
  have hh : Tendsto (fun t=>(G (r t)-H c)/t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def,zero_add,he,G,sub_self,mul_zero,max_self,sub_zero,
      zero_mul,smul_eq_mul,div_eq_inv_mul] using hgr
  have hv : Tendsto (fun t=>(r t-c)/t) (𝓝[>] 0) (𝓝 (inner ℝ u v)) := by
    simpa only [zero_add,he,smul_eq_mul,div_eq_inv_mul] using hr.tendsto_slope_zero_right
  have Hlim := hh.add ((hv.const_mul a).max (hv.const_mul b))
  rw [zero_add] at Hlim
  apply Hlim.congr'
  filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi 0)] with t ht
  have ht' : 0<t := ht
  dsimp only [G]
  rw [←mul_div_assoc,←mul_div_assoc,max_div_div_right ht'.le]
  dsimp only [r]
  ring

end
end MuonOutlier.Selector
