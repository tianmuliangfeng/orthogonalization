import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Supporting lines at the prescribed kink and the sufficient (global)
direction of the moment criterion. Integrability and the linear-functional
moment identity are explicit in the integral formulation. -/
namespace MuonOutlier.Selector
open MeasureTheory Set

theorem kink_support {H : ℝ → ℝ} (hH : ConvexOn ℝ (Ici 0) H)
    {c r h : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hl : derivWithin H (Iio c) c ≤ h) (hu : h ≤ derivWithin H (Ioi c) c) :
    H c + h*(r-c) ≤ H r := by
  have hci : c ∈ interior (Ici (0:ℝ)) := by simpa using hc
  rcases lt_trichotomy r c with hlt | rfl | hgt
  · have hs := hH.slope_le_leftDeriv_of_mem_interior hr hci hlt
    rw [slope_def_field] at hs
    have h := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hs.trans hl)
    nlinarith
  · simp
  · have hs := hH.rightDeriv_le_slope_of_mem_interior hci hr hgt
    rw [slope_def_field] at hs
    have h := (le_div_iff₀ (sub_pos.mpr hgt)).mp (hu.trans hs)
    nlinarith

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem displacement_support {H : ℝ → ℝ} (hH : ConvexOn ℝ (Ici 0) H)
    {c h : ℝ} (hc : 0 < c) (hn : 0 ≤ h)
    (hl : derivWithin H (Iio c) c ≤ h) (hu : h ≤ derivWithin H (Ioi c) c)
    (u y : Y) (hunit : ‖u‖ = 1) :
    H c + h*(inner ℝ u y - c) ≤ H ‖y‖ := by
  have hinner := real_inner_le_norm u y
  rw [hunit, one_mul] at hinner
  linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right hinner c) hn,
    kink_support hH hc (norm_nonneg y) hl hu]

theorem selector_sufficient {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {H : ℝ → ℝ} (hH : ConvexOn ℝ (Ici 0) H)
    {c : ℝ} (hc : 0 < c) (h : Ω → ℝ) (u y : Ω → Y) (Lq Lp : ℝ)
    (hsel : ∀ᵐ z ∂μ, 0 ≤ h z ∧ derivWithin H (Iio c) c ≤ h z ∧
      h z ≤ derivWithin H (Ioi c) c ∧ ‖u z‖ = 1)
    (hg : Integrable (fun z => h z * (inner ℝ (u z) (y z) - c)) μ)
    (hcost : Integrable (fun z => H ‖y z‖) μ)
    (hmoment : (∫ z, h z * (inner ℝ (u z) (y z) - c) ∂μ) = Lq-Lp) :
    -Lp + H c ≤ -Lq + ∫ z, H ‖y z‖ ∂μ := by
  have hpoint : ∀ᵐ z ∂μ, H c + h z * (inner ℝ (u z) (y z) - c) ≤ H ‖y z‖ := by
    filter_upwards [hsel] with z hz
    exact displacement_support hH hc hz.1 hz.2.1 hz.2.2.1 _ _ hz.2.2.2
  have hint := integral_mono_ae ((integrable_const (H c)).add hg) hcost hpoint
  change (∫ z, H c + h z * (inner ℝ (u z) (y z) - c) ∂μ) ≤ _ at hint
  rw [integral_add (integrable_const (H c)) hg, integral_const, hmoment] at hint
  have hmass : μ.real univ = 1 := by simp
  rw [hmass, one_smul] at hint
  linarith

end MuonOutlier.Selector
