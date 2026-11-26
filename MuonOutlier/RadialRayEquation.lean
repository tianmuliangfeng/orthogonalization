import MuonOutlier.FiniteStationarity

namespace MuonOutlier.FiniteStationarity
open MeasureTheory Real Filter Set
open scoped Topology
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω]

def rayGain (μ : Measure Ω) (R : Ω → ℝ) (B t : ℝ) :=
  t-B*∫ z, max (R z*t-1) 0 ∂μ

theorem ray_equation (μ : Measure Ω) [IsProbabilityMeasure μ] (R : Ω → ℝ)
    (hR : Measurable R) (hi : Integrable R μ) (hr : ∀ᵐ z ∂μ, 0≤R z)
    {B t : ℝ} (ht : 0<t) (hk : ∀ᵐ z ∂μ, R z*t ≠ 1) (hm : IsLocalMax (rayGain μ R B) t) :
    1 = B*∫ z in {z | 1<R z*t}, R z ∂μ ∧
      rayGain μ R B t = B*μ.real {z | 1<R z*t} := by
  let T := {z | 1<R z*t}
  have hmT : MeasurableSet T := measurableSet_lt measurable_const (hR.mul_const t)
  let A := fun z => t*R z
  have hh : ∀ᵐ z ∂μ, ‖A z‖≠1 := by
    filter_upwards [hr,hk] with z hz hkz
    simpa [A,abs_of_nonneg ht.le,abs_of_nonneg hz,mul_comm] using hkz
  have H := (expected_derivative μ A R (hR.const_mul _) hR (hi.const_mul t).norm hi.norm hh).2
  have he : (∫ z, slope (A z) (R z) ∂μ) = ∫ z in T, R z ∂μ := by
    rw [←integral_indicator hmT]
    apply integral_congr_ae
    filter_upwards [hr] with z hz
    have hn : ‖A z‖=R z*t := by simp [A,abs_of_nonneg ht.le,abs_of_nonneg hz,mul_comm]
    by_cases h : z∈T
    · have hact : 1<R z*t := h
      rw [indicator_of_mem h,slope,hn,ite_eq_left hact]
      have hpos : R z≠0 := by intro he; rw [he,zero_mul] at hact; linarith
      change R z*(t*R z)/(R z*t)=R z
      field_simp
    · rw [indicator_of_notMem h,slope,hn,ite_eq_right (show ¬1<R z*t from h)]
  have hd := (((hasDerivAt_id (0:ℝ)).const_add t).sub (H.const_mul B))
  have heq : (fun u => t+u-B*∫ z, hingeLine (A z) (R z) u ∂μ) =ᶠ[𝓝 0] fun u => rayGain μ R B (t+u) := by
    have hc : ContinuousAt (fun u : ℝ => t+u) 0 := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds (show 0<t+0 by simpa using ht))] with u hu
    unfold rayGain
    congr 2
    apply integral_congr_ae
    filter_upwards [hr] with z hz
    unfold hingeLine A
    rw [smul_eq_mul,←add_mul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hu.le hz),mul_comm]
  have hloc : IsLocalMax (fun u => rayGain μ R B (t+u)) 0 :=
    (show IsLocalMax (rayGain μ R B) (t+0) by simpa using hm).comp_continuous (by fun_prop)
  have hh' : HasDerivAt (fun u => t+u-B*∫ z, hingeLine (A z) (R z) u ∂μ)
      (1-B*∫ z, slope (A z) (R z) ∂μ) 0 := by simpa [Pi.sub_def] using hd
  have h := (hloc.congr heq.symm).hasDerivAt_eq_zero hh'
  rw [he] at h
  refine ⟨sub_eq_zero.mp h,?_⟩
  apply gain_from_radial_stationarity μ (fun z=>R z*t) (hR.mul_const _) (hi.mul_const _)
  rw [integral_mul_const]
  linarith [show B*(∫ z in T,R z ∂μ)*t = t by rw [← sub_eq_zero.mp h,one_mul]]

end
end MuonOutlier.FiniteStationarity
