import MuonOutlier.BetaCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact integration by parts for two-block beta upper tails. -/
namespace MuonOutlier.BetaTail
open MeasureTheory ProbabilityTheory Filter Set Real BetaCutoff
open scoped ENNReal Topology Interval
noncomputable section

def shape (a b : ℝ) := a/(a+b)
def smoothDensity (a b x : ℝ) := (1/beta a b)*x^(a-1)*(1-x)^(b-1)
def flux (a b x : ℝ) := (1/beta a b)*x^a*(1-x)^b

theorem smooth_eq {a b x : ℝ} (hb : 1<b) (hx : x∈Ioc 0 1) : smoothDensity a b x = betaPDFReal a b x := by
  rcases lt_or_eq_of_le hx.2 with h | rfl
  · simp [smoothDensity,betaPDFReal,h,hx.1]
  · simp [smoothDensity,betaPDFReal,Real.zero_rpow (sub_pos.mpr hb).ne']

theorem flux_eq {a b x : ℝ} (hx : x∈Ioo 0 1) : flux a b x = x*(1-x)*betaPDFReal a b x := by
  have pow1 (A y : ℝ) (hy : 0<y) : y^A = y^(A-1)*y := by
    rw [← Real.rpow_add_one hy.ne',sub_add_cancel]
  rw [flux,pow1 a x hx.1,pow1 b (1-x) (sub_pos.mpr hx.2),betaPDFReal,ite_eq_left (show 0<x ∧ x<1 from hx)]
  ring

theorem flux_deriv {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : x∈Ioo 0 1) :
    HasDerivAt (flux a b) (-(a+b)*(x-shape a b)*smoothDensity a b x) x := by
  have h := (((Real.hasDerivAt_rpow_const (p:=a) (Or.inl hx.1.ne')).const_mul (1/beta a b)).mul
    (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).rpow_const (p:=b) (Or.inl (sub_pos.mpr hx.2).ne')))
  have pow1 (A y : ℝ) (hy : 0<y) : y^A = y^(A-1)*y := by
    rw [← Real.rpow_add_one hy.ne',sub_add_cancel]
  convert h using 1 <;> try rfl
  dsimp
  rw [pow1 a x hx.1,pow1 b (1-x) (sub_pos.mpr hx.2)]
  unfold shape smoothDensity
  field_simp [(add_pos ha hb).ne']
  ring

theorem mass_change {a b q : ℝ} (ha : 1<a) (hb : 1<b) (hq : q∈Ioo 0 1) (g : ℝ → ℝ) :
    (∫ x in Ici q, g x ∂betaMeasure a b) = ∫ x in q..1, smoothDensity a b x*g x := by
  have : NullSingletonClass (betaMeasure a b) := by unfold betaMeasure; infer_instance
  have he : Ici q =ᵐ[betaMeasure a b] Ioc q 1 := by
    filter_upwards [support_ae a b,Measure.ae_ne (betaMeasure a b) q] with x hx hxq
    change (q≤x) = (q<x ∧ x≤1)
    exact propext ⟨fun h=>⟨lt_of_le_of_ne h hxq.symm,hx.2.le⟩,fun h=>h.1.le⟩
  rw [setIntegral_congr_set he,betaMeasure,setIntegral_withDensity_eq_setIntegral_toReal_smul
    (show Measurable (betaPDF a b) by unfold betaPDF; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g measurableSet_Ioc,
    intervalIntegral.integral_of_le hq.2.le]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change (betaPDF a b x).toReal • g x = smoothDensity a b x*g x
  rw [smooth_eq hb ⟨hq.1.trans hx.1,hx.2⟩,betaPDF,ENNReal.toReal_ofReal (density_nonneg (zero_lt_one.trans ha) (zero_lt_one.trans hb) x),smul_eq_mul]

/-- The endpoint flux is the integral of the signed derivative against the
beta density. A test function and its derivative only need to be regular
on the closed tail interval and its interior, respectively. -/
theorem integrate_flux {a b q : ℝ} (ha : 1<a) (hb : 1<b) (hq : q∈Ioo 0 1)
    (g d : ℝ → ℝ) (hg : ContinuousOn g (Icc q 1)) (hd : ContinuousOn d (Icc q 1))
    (hdg : ∀ x∈Ioo q 1, HasDerivAt g (d x) x) :
    (∫ x in Ici q, ((a+b)*(x-shape a b)*g x - x*(1-x)*d x) ∂betaMeasure a b) =
      flux a b q*g q := by
  let f := fun x => smoothDensity a b x*((a+b)*(x-shape a b)*g x-x*(1-x)*d x)
  have hs : Continuous (smoothDensity a b) := by
    unfold smoothDensity
    exact ((continuous_id.rpow_const fun _=> Or.inr (sub_nonneg.mpr ha.le)).const_mul _).mul
      ((continuous_const.sub continuous_id).rpow_const fun _=>Or.inr (sub_nonneg.mpr hb.le))
  have hflux : Continuous (flux a b) := by
    unfold flux
    exact ((continuous_id.rpow_const fun _=> Or.inr (zero_lt_one.trans ha).le).const_mul _).mul
      ((continuous_const.sub continuous_id).rpow_const fun _=>Or.inr (zero_lt_one.trans hb).le)
  have hf : ContinuousOn f (Icc q 1) := by dsimp only [f]; fun_prop
  have hder (x : ℝ) (hx : x∈Ioo q 1) : HasDerivAt (fun x => flux a b x*g x) (-f x) x := by
    have hi : x∈Ioo 0 1 := ⟨hq.1.trans hx.1,hx.2⟩
    convert (flux_deriv (zero_lt_one.trans ha) (zero_lt_one.trans hb) hi).mul (hdg x hx) using 1
    rw [flux_eq hi,← smooth_eq hb ⟨hi.1,hi.2.le⟩]
    dsimp only [f]
    ring
  have hi : IntervalIntegrable f volume q 1 := (uIcc_of_le hq.2.le ▸ hf).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq.2.le (hflux.continuousOn.mul hg)
    hder hi.neg
  simp only [Pi.mul_apply] at h
  rw [intervalIntegral.integral_neg,show flux a b 1=0 by simp [flux,Real.zero_rpow (zero_lt_one.trans hb).ne'],zero_mul,zero_sub,neg_inj] at h
  rw [mass_change ha hb hq]
  exact h

def cfun (θ x : ℝ) := x*(1-x)/(x-θ)^2

/-- At the cutoff q the probability and density are linked without an
asymptotic error. -/
theorem cutoff_tail_identity {a b q s : ℝ} (ha : 1<a) (hb : 1<b) (hq : q∈Ioo 0 1)
    (hroot : tailMean (betaMeasure a b) q=s) :
    (a+b)*(s-shape a b)*(betaMeasure a b).real (Ici q) = q*(1-q)*betaPDFReal a b q := by
  have ha' := zero_lt_one.trans ha
  have hb' := zero_lt_one.trans hb
  have := isProbabilityMeasureBeta ha' hb'
  have h := integrate_flux ha hb hq (fun _=>1) (fun _=>0) continuousOn_const continuousOn_const
    (fun x _=>hasDerivAt_const x _)
  have hp := tail_mass ha' hb' ⟨hq.1.le,hq.2⟩
  have hr := (div_eq_iff hp.ne').mp hroot
  change (∫ x in Ici q,x ∂betaMeasure a b)=s*_ at hr
  simp only [mul_one,mul_zero,sub_zero,integral_const_mul] at h
  rw [integral_sub (f:=fun x:ℝ=>x) (coordinate_integrable ha' hb').restrict (integrable_const _),
    setIntegral_const,smul_eq_mul,hr,flux_eq hq] at h
  linarith only [h]

/-- The mean excess is a conditional average of a bounded, smooth function
when the cutoff is a fixed distance above the block fraction. -/
theorem excess_identity {a b q : ℝ} (ha : 1<a) (hb : 1<b) (hq : q∈Ioo 0 1) (hθ : shape a b<q) :
    (a+b)*(∫ x in Ici q,x-q ∂betaMeasure a b) =
      (q-shape a b)*(∫ x in Ici q,cfun (shape a b) x ∂betaMeasure a b) := by
  let θ := shape a b
  let g := fun x:ℝ => (x-q)/(x-θ)
  let d := fun x:ℝ => (q-θ)/(x-θ)^2
  have hne (x:ℝ) (hx:x∈Icc q 1) : x-θ ≠0 := (sub_pos.mpr (hθ.trans_le hx.1)).ne'
  have hc : ContinuousOn g (Icc q 1) := by unfold g; fun_prop (disch := exact hne _ ‹_›)
  have hnn (x:ℝ) (hx:x∈Icc q 1) : (x-θ)^2 ≠0 := pow_ne_zero _ (hne x hx)
  have hd : ContinuousOn d (Icc q 1) := continuousOn_const.div (by fun_prop) hnn
  have hder (x : ℝ) (hx:x∈Ioo q 1) : HasDerivAt g (d x) x := by
    convert ((hasDerivAt_id x).sub_const q).div ((hasDerivAt_id x).sub_const θ) (hne x ⟨hx.1.le,hx.2.le⟩) using 1 <;> try rfl
    dsimp [d]; ring
  have h := integrate_flux ha hb hq g d hc hd hder
  have := isProbabilityMeasureBeta (zero_lt_one.trans ha) (zero_lt_one.trans hb)
  have hf (x:ℝ) (hx:q≤x) : ((a+b)*(x-shape a b)*g x-x*(1-x)*d x) =
    (a+b)*(x-q)-(q-θ)*cfun θ x := by
    dsimp [g,d,cfun,θ]
    field_simp [(sub_pos.mpr (hθ.trans_le hx)).ne']
  have hmem : Ici q =ᵐ[betaMeasure a b] Icc q 1 := by
    filter_upwards [support_ae a b] with x hx
    change (q≤x) = (q≤x ∧ x≤1); simp [hx.2.le]
  have hcfi : IntegrableOn (cfun θ) (Ici q) (betaMeasure a b) := by
    rw [IntegrableOn,Measure.restrict_congr_set hmem]
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact (show ContinuousOn (fun x:ℝ => x*(1-x)) (Icc q 1) by fun_prop).div (by fun_prop) hnn
  have hi : IntegrableOn (fun x:ℝ=>x-q) (Ici q) (betaMeasure a b) :=
    ((coordinate_integrable (zero_lt_one.trans ha) (zero_lt_one.trans hb)).sub (integrable_const q)).restrict
  rw [setIntegral_congr_fun measurableSet_Ici hf, integral_sub (hi.const_mul (a+b)) (hcfi.const_mul (q-θ)),
    integral_const_mul,integral_const_mul] at h
  simpa [g,θ] using sub_eq_zero.mp (show _=0 by simpa [g] using h)

end
end MuonOutlier.BetaTail

