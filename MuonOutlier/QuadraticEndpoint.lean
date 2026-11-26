import MuonOutlier.QuadraticIntervalSlices

/-! The excluded singular endpoint in the discussion preceding Lemma C.2. -/
namespace MuonOutlier.QuadraticInterval
open Set Real MeasureTheory ProbabilityTheory
noncomputable section

/-- For one positive coefficient the unit interval at the lower endpoint
corresponds exactly to the centered Gaussian interval of radius 1/√a. -/
theorem endpoint_event {a : ℝ} (ha : 0 < a) :
    {g : ℝ | a*(g^2-1) ∈ Icc (-a) (-a+1)} =
      Icc (-(1/sqrt a)) (1/sqrt a) := by
  let r := 1/sqrt a
  have hr : 0<r := one_div_pos.mpr (sqrt_pos.mpr ha)
  have hid : a*r^2=1 := by
    dsimp only [r]
    rw [div_pow,one_pow,sq_sqrt ha.le]
    field_simp
  ext g
  change (-a ≤ a*(g^2-1) ∧ a*(g^2-1) ≤ -a+1) ↔ -r≤g ∧ g≤r
  rw [←abs_le,←sq_abs g,show |g|≤r ↔ |g|^2≤r^2 from (sq_le_sq₀ (abs_nonneg g) hr.le).symm]
  have h : a*|g|^2 ≤ a*r^2 ↔ |g|^2 ≤ r^2 := mul_le_mul_iff_right₀ ha
  constructor
  · intro hg
    apply h.mp
    linarith [hg.2]
  · intro hg
    constructor
    · nlinarith [mul_nonneg ha.le (sq_nonneg |g|)]
    · linarith [h.mpr hg]

/-- Explicit two-sided order a⁻¹ᐟ² for the Gaussian interval probability,
with positive constants given by the standard normal density. -/
theorem endpoint_probability_order {a : ℝ} (ha : 1 ≤ a) :
    let P := (gaussianReal 0 1).real {g : ℝ | a*(g^2-1) ∈ Icc (-a) (-a+1)}
    0 < gaussianPDFReal 0 1 1 ∧
      (2*gaussianPDFReal 0 1 1)/sqrt a ≤ P ∧
      P ≤ (2*gaussianPDFReal 0 1 0)/sqrt a := by
  have ha' := zero_lt_one.trans_le ha
  let r := 1/sqrt a
  have hr : 0<r := one_div_pos.mpr (sqrt_pos.mpr ha')
  have hra : r≤1 := by
    have h : 1≤sqrt a := by simpa using sqrt_le_sqrt ha
    simpa [r] using one_div_le_one_div_of_le zero_lt_one h
  have hI : -r≤r := by linarith
  have hpdf (x : ℝ) (hx : x∈Icc (-r) r) :
      gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 x ∧
      gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 0 := by
    have hx' : |x|≤1 := (abs_le.mpr hx).trans hra
    have hsq : x^2≤1 := by
      simpa using (sq_le_sq₀ (abs_nonneg x) (zero_le_one' ℝ)).mpr hx'
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    constructor <;> apply mul_le_mul_of_nonneg_left _ (by positivity) <;>
      apply exp_le_exp.mpr <;> nlinarith [sq_nonneg x]
  have hconst (c:ℝ) : (∫ (_:ℝ) in Icc (-r) r,c) = 2*r*c := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le hI,smul_eq_mul]
    ring
  have hl := setIntegral_mono_on (μ:=volume)
    (integrableOn_const (C:=gaussianPDFReal 0 1 1) (hs:=by simp))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc (fun x hx=>(hpdf x hx).1)
  have hu := setIntegral_mono_on (μ:=volume) (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const (C:=gaussianPDFReal 0 1 0) (hs:=by simp))
    measurableSet_Icc (fun x hx=>(hpdf x hx).2)
  rw [hconst] at hl hu
  dsimp only
  rw [endpoint_event ha',Measure.real,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine ⟨?_,(le_of_eq (by dsimp only [r];ring)).trans hl,hu.trans_eq (by dsimp only [r];ring)⟩
  unfold gaussianPDFReal
  positivity

end
end MuonOutlier.QuadraticInterval
