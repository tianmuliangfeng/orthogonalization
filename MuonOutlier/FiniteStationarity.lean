import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Differentiate expected hinges at samples off the kink, and recover
the value from stationarity in the common scaling direction. -/
namespace MuonOutlier.FiniteStationarity
open MeasureTheory Filter Set Real
open scoped Topology
noncomputable section
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

def hingeLine (a v : E) (t : ℝ) := max (‖a+t • v‖-1) 0
def slope (a v : E) := if 1<‖a‖ then inner ℝ a v/‖a‖ else 0

theorem line_lipschitz (a v : E) : LipschitzWith ‖v‖₊ (hingeLine a v) := by
  apply LipschitzWith.max_const
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro t s
  rw [sub_sub_sub_cancel_right,Real.norm_eq_abs]
  apply (abs_norm_sub_norm_le _ _).trans
  simp only [add_sub_add_left_eq_sub,←sub_smul,norm_smul]
  exact le_of_eq (mul_comm _ _)

theorem line_derivative (a v : E) (ha : ‖a‖ ≠ 1) :
    HasDerivAt (hingeLine a v) (slope a v) 0 := by
  let f := fun t : ℝ => a+t • v
  have h0 : f 0=a := by simp [f]
  have hf : HasDerivAt f v 0 := by
    simpa [f] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add a
  have hc : ContinuousAt (fun t => ‖f t‖) 0 := hf.continuousAt.norm
  by_cases h : 1<‖a‖
  · have hn : ‖f 0‖^2≠0 := by rw [h0]; positivity
    have hp := hf.norm_sq.sqrt hn
    simp only [Real.sqrt_sq (norm_nonneg _),h0] at hp
    have hval : (2*inner ℝ a v)/(2*‖a‖)=inner ℝ a v/‖a‖ := by ring
    rw [hval] at hp
    rw [slope,ite_eq_left h]
    apply (hp.sub_const 1).congr_of_eventuallyEq
    filter_upwards [hc.eventually (lt_mem_nhds (show 1<‖f 0‖ by rwa [h0]))] with t ht
    exact max_eq_left (sub_nonneg.mpr ht.le)
  · rw [slope,ite_eq_right h]
    apply (hasDerivAt_const (0:ℝ) 0).congr_of_eventuallyEq
    have hh : ‖f 0‖<1 := by rw [h0]; exact lt_of_le_of_ne (not_lt.mp h) ha
    filter_upwards [hc.eventually (gt_mem_nhds hh)] with t ht
    exact max_eq_right (sub_nonpos.mpr ht.le)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem expected_derivative (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A V : Ω → E) (hA : Measurable A) (hV : Measurable V)
    (hi : Integrable (fun z => ‖A z‖) μ) (hv : Integrable (fun z => ‖V z‖) μ)
    (hk : ∀ᵐ z ∂μ, ‖A z‖ ≠ 1) :
    Integrable (fun z => slope (A z) (V z)) μ ∧
    HasDerivAt (fun t => ∫ z, hingeLine (A z) (V z) t ∂μ) (∫ z, slope (A z) (V z) ∂μ) 0 := by
  apply hasDerivAt_integral_of_dominated_loc_of_lip (s:=univ) (bound:=fun z=> ‖V z‖) univ_mem
  · apply Eventually.of_forall
    intro t
    unfold hingeLine
    fun_prop
  · simp only [hingeLine,zero_smul,add_zero]
    exact (hi.sub (integrable_const 1)).sup (integrable_const 0)
  · unfold slope
    exact (Measurable.ite (measurableSet_lt measurable_const hA.norm) (by fun_prop) measurable_const).aestronglyMeasurable
  · filter_upwards with z
    rw [show Real.nnabs ‖V z‖ = ‖V z‖₊ by ext; exact abs_of_nonneg (norm_nonneg _)]
    exact (line_lipschitz (A z) (V z)).lipschitzOnWith
  · exact hv
  · exact hk.mono (fun z hz => line_derivative (A z) (V z) hz)

theorem gain_from_radial_stationarity (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Ω → ℝ) (hr : Measurable r) (hi : Integrable r μ) {B lin : ℝ}
    (hstationary : lin = B*∫ z in {z | 1<r z}, r z ∂μ) :
    lin-B*(∫ z, max (r z-1) 0 ∂μ) = B*μ.real {z | 1<r z} := by
  let S := {z | 1<r z}
  have hm : MeasurableSet S := measurableSet_lt measurable_const hr
  have he z : max (r z-1) 0 = S.indicator (fun z => r z-1) z := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz,max_eq_left (sub_nonneg.mpr (le_of_lt hz))]
    · rw [indicator_of_notMem hz,max_eq_right (sub_nonpos.mpr (not_lt.mp hz))]
  rw [hstationary]
  simp_rw [he]
  rw [integral_indicator hm,integral_sub hi.restrict (integrable_const 1),setIntegral_const]
  simp only [smul_eq_mul,mul_one,S]
  ring

end
end MuonOutlier.FiniteStationarity
