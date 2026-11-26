import MuonOutlier.FiniteStationarity

/-! For an expected hinge of a linear displacement, the component equations
certify a global optimum and determine its objective value. -/
namespace MuonOutlier.FiniteStationarity
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
variable {E Ω J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω] [Fintype J]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem supporting (a b : E) :
    slope a b - slope a a ≤ max (‖b‖-1) 0 - max (‖a‖-1) 0 := by
  by_cases h : 1<‖a‖
  · simp only [slope,ite_eq_left h,real_inner_self_eq_norm_sq,max_eq_left (sub_nonneg.mpr h.le)]
    have hv : 0<‖a‖ := by linarith
    have hi := (div_le_iff₀ hv).mpr ((real_inner_le_norm a b).trans_eq (mul_comm _ _))
    rw [show ‖a‖^2/‖a‖=‖a‖ by field_simp]
    linarith [le_max_left (‖b‖-1) 0]
  · simp [slope,h,max_eq_right (sub_nonpos.mpr (not_lt.mp h))]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem slope_sum (a : E) (v : J → E) (x : J → ℝ) :
    slope a (∑ i, x i • v i) = ∑ i, x i*slope a (v i) := by
  by_cases h : 1<‖a‖
  · simp only [slope,ite_eq_left h,inner_sum,real_inner_smul_right,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp [slope,h]

theorem slope_integrable (μ : Measure Ω) (A V : Ω → E) (hA : Measurable A) (hV : Measurable V)
    (hi : Integrable V μ) : Integrable (fun z => slope (A z) (V z)) μ := by
  have hm : Measurable (fun z => slope (A z) (V z)) :=
    Measurable.ite (measurableSet_lt measurable_const hA.norm) (by fun_prop) measurable_const
  apply hi.norm.mono' hm.aestronglyMeasurable
  filter_upwards with z
  by_cases h : 1<‖A z‖
  · have hh : 0<‖A z‖ := by linarith
    simp only [slope,ite_eq_left h,Real.norm_eq_abs,abs_div,abs_of_pos hh]
    exact (div_le_iff₀ hh).mpr ((abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _))
  · simp [slope,h]

def response (W : Ω → J → E) (x : J → ℝ) (z : Ω) := ∑ j, x j • W z j

def gain (μ : Measure Ω) (W : Ω → J → E) (s : J → ℝ) (B : ℝ) (x : J → ℝ) :=
  ∑ j, s j*x j - B*∫ z, max (‖response W x z‖-1) 0 ∂μ

theorem global_of_stationary (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → J → E)
    (hw : ∀ j, Measurable (fun z => W z j)) (hi : ∀ j, Integrable (fun z => W z j) μ)
    (x s : J → ℝ) {B : ℝ} (hB : 0≤B)
    (h : ∀ j, s j=B*∫ z, slope (response W x z) (W z j) ∂μ) :
    (∀ y, gain μ W s B y ≤ gain μ W s B x) ∧
      gain μ W s B x = B*μ.real {z | 1 < ‖response W x z‖} := by
  let A := response W x
  have hA : Measurable A := Finset.measurable_sum _ (fun j _ => measurable_const.smul (hw j))
  have hiR y : Integrable (response W y) μ :=
    integrable_finsetSum _ (fun j _ => (hi j).smul (y j))
  have hiS j := slope_integrable μ A (fun z => W z j) hA (hw j) (hi j)
  have hiL y : Integrable (fun z => slope (A z) (response W y z)) μ := by
    simp only [response,slope_sum]
    exact integrable_finsetSum _ (fun j _ => (hiS j).const_mul (y j))
  have hl y : ∑ j, s j*y j = B*∫ z, slope (A z) (response W y z) ∂μ := by
    simp only [response,slope_sum,integral_finsetSum _ (fun j _ => (hiS j).const_mul (y j)),integral_const_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [h j]; ring)
  have hiH y : Integrable (fun z => max (‖response W y z‖-1) 0) μ :=
    ((hiR y).norm.sub (integrable_const 1)).sup (integrable_const 0)
  constructor
  · intro y
    have hm := integral_mono ((hiL y).sub (hiL x)) ((hiH y).sub (hiH x))
      (fun z => supporting (A z) (response W y z))
    simp only [Pi.sub_apply,integral_sub (hiL y) (hiL x),integral_sub (hiH y) (hiH x)] at hm
    rw [gain,gain,hl x,hl y]
    linarith [mul_le_mul_of_nonneg_left hm hB]
  · apply gain_from_radial_stationarity μ (fun z => ‖A z‖) hA.norm (hiR x).norm
    rw [hl x,←integral_indicator (measurableSet_lt measurable_const hA.norm)]
    congr 1
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : 1 < ‖A z‖
    · rw [indicator_of_mem (show z ∈ {a | 1 < ‖A a‖} from hz)]
      change slope (A z) (A z) = _
      simp only [slope,ite_eq_left hz,real_inner_self_eq_norm_sq]
      field_simp [show ‖A z‖ ≠ 0 by linarith]
    · rw [indicator_of_notMem (show z ∉ {a | 1 < ‖A a‖} from hz)]
      exact ite_eq_right hz

end
end MuonOutlier.FiniteStationarity
