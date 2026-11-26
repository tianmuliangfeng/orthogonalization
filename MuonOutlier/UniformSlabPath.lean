import MuonOutlier.QuadraticSmallBallPath
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A continuously differentiable test for the unit positive slab. Its
derivative vanishes at both boundaries, so the path estimate includes
paths that touch a boundary or remain there. -/
namespace MuonOutlier.UniformSlab
open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

def kernel (x : ℝ) : ℝ := min 1 (max 0 (min (64*x) (64*(1-x))))

theorem kernel_cont : Continuous kernel := by unfold kernel; fun_prop

theorem kernel_nonneg (x : ℝ) : 0 ≤ kernel x :=
  le_min (by norm_num) (le_max_left _ _)

theorem kernel_le (x : ℝ) : kernel x ≤ 1 := min_le_left _ _

theorem kernel_out {x : ℝ} (h : x ∉ Ioo 0 1) : kernel x = 0 := by
  have h' : min (64*x) (64*(1-x)) ≤ 0 := by
    by_cases h0 : 0 < x
    · have h1 : 1 ≤ x := le_of_not_gt (fun hx => h ⟨h0,hx⟩)
      exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  simp [kernel, max_eq_left h']

def area : ℝ := ∫ x in (0:ℝ)..1, kernel x

theorem area_lower : 31/32 ≤ area := by
  have h := intervalIntegral.integral_mono_interval (f:=kernel) (μ:=volume)
    (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num : (1:ℝ)/64 ≤ 63/64)
    (by norm_num : (63:ℝ)/64 ≤ 1) (ae_of_all _ kernel_nonneg) (kernel_cont.intervalIntegrable _ _)
  have he : (∫ x in (1:ℝ)/64..63/64, kernel x) = ∫ _ in (1:ℝ)/64..63/64, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ)/64 ≤ 63/64)]
    intro x hx
    exact min_eq_left ((le_min (by linarith [hx.1]) (by linarith [hx.2]) :
      (1:ℝ) ≤ min (64*x) (64*(1-x))).trans (le_max_right _ _))
  rw [he] at h
  norm_num [area] at h ⊢
  linarith

def ramp (x : ℝ) : ℝ := (∫ s in (0:ℝ)..x, kernel s) / area

theorem ramp_deriv (x : ℝ) : HasDerivAt ramp (kernel x / area) x :=
  (intervalIntegral.integral_hasDerivAt_right (kernel_cont.intervalIntegrable 0 x)
    kernel_cont.aestronglyMeasurable.stronglyMeasurableAtFilter kernel_cont.continuousAt).div_const _

theorem ramp_mono : Monotone ramp := by
  apply monotone_of_deriv_nonneg (fun x => (ramp_deriv x).differentiableAt)
  intro x
  rw [(ramp_deriv x).deriv]
  exact div_nonneg (kernel_nonneg x) (by linarith [area_lower])

theorem ramp_low {x : ℝ} (hx : x ≤ 0) : ramp x = 0 := by
  have hz : (∫ t in (0:ℝ)..x, kernel t) = ∫ _ in (0:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_comm, uIcc_of_le hx]
    exact fun t ht => kernel_out (fun h => (not_lt_of_ge ht.2) h.1)
  simp [ramp,hz]

theorem ramp_high {x : ℝ} (hx : 1 ≤ x) : ramp x = 1 := by
  have hz : (∫ t in (1:ℝ)..x, kernel t) = ∫ _ in (1:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    exact fun t ht => kernel_out (fun h => (not_lt_of_ge ht.1) h.2)
  have h := intervalIntegral.integral_add_adjacent_intervals (kernel_cont.intervalIntegrable 0 1)
    (kernel_cont.intervalIntegrable 1 x) (μ:=volume)
  rw [hz] at h
  simp only [intervalIntegral.integral_zero, add_zero] at h
  unfold ramp
  rw [← h]
  exact div_self (by linarith [area_lower] : area ≠ 0)

theorem ramp_mem (x : ℝ) : ramp x ∈ Icc 0 1 := by
  constructor
  · rcases le_total x 0 with h | h
    · simp [ramp_low h]
    · exact (ramp_low le_rfl).ge.trans (ramp_mono h)
  · rcases le_total 1 x with h | h
    · simp [ramp_high h]
    · exact (ramp_mono h).trans (ramp_high le_rfl).le

theorem path_bound {f v : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t, HasDerivAt f (v t) t) (hv : Continuous v) :
    |ramp (f T)-ramp (f 0)| ≤
      ∫ t in (0:ℝ)..T, (kernel (f t) / area) * |v t| := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  have hcont := ((kernel_cont.comp hf).div_const area).mul hv
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=T) (fun t _ => (ramp_deriv (f t)).comp t (hd t)) (hcont.intervalIntegrable _ _)
  simp only [Function.comp_apply] at hid
  rw [← hid]
  have hh := intervalIntegral.norm_integral_le_integral_norm
    (μ:=volume) (f:=fun t => kernel (f t) / area * v t) hT
  simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg (kernel_nonneg _) (by linarith [area_lower] : 0 ≤ area))] using hh

end
end MuonOutlier.UniformSlab
