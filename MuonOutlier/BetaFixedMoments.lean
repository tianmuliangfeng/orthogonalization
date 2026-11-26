import MuonOutlier.BetaExactTwo
import MuonOutlier.GammaSums

/-! First and second moments, including upper-tail moments, for the fixed-rank limit. -/
namespace MuonOutlier.BetaFixed
open Real ProbabilityTheory MeasureTheory Set Filter BetaCutoff
open scoped Topology ENNReal
noncomputable section

theorem beta_first_set {a b : ℝ} (ha : 0<a) (hb : 0<b) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ x in S,x ∂betaMeasure a b)=a/(a+b)*(betaMeasure (a+1) b).real S := by
  have h := BetaExactTwo.set_beta (by linarith : 0<a+1) hb S hS (fun _=>1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h
  rw [BetaExactTwo.set_beta ha hb S hS]
  simp only [shift ha hb,integral_const_mul,←h]

theorem beta_second {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ x,x^2 ∂betaMeasure a b)=a/(a+b)*((a+1)/(a+b+1)) := by
  have h := integral_beta (by linarith : 0<a+1) hb (fun x=>x)
  rw [mean (by linarith : 0<a+1) hb] at h
  rw [integral_beta ha hb]
  simp_rw [sq,←mul_assoc,shift ha hb, mul_assoc (a/(a+b)),integral_const_mul,←h]
  ring

theorem scaled_second {k n : ℝ} (hk : 0<k) (hkn : k<n) :
    (∫ x,(n*x)^2 ∂betaMeasure (k/2) ((n-k)/2))=n*k*(k+2)/(n+2) ∧
      n*k*(k+2)/(n+2)≤k*(k+2) := by
  have hn := hk.trans hkn
  constructor
  · simp_rw [mul_pow,integral_const_mul,beta_second (by positivity : 0<k/2) (by linarith : 0<(n-k)/2)]
    rw [show k/2+(n-k)/2=n/2 by ring]
    field_simp [hn.ne',show n+2≠0 by linarith,show n/2+1≠0 by linarith]
  · apply (div_le_iff₀ (by linarith : 0<n+2)).mpr
    nlinarith [sq_nonneg k]

theorem gamma_first_set {a r : ℝ} (ha : 0<a) (hr : 0<r) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫ x in S,x ∂gammaMeasure a r)=a/r*(gammaMeasure (a+1) r).real S := by
  have hs (v:ℝ) (hv:0<v) (f:ℝ→ℝ) :
      (∫ x in S,f x ∂gammaMeasure v r)=∫ x in S,gammaPDFReal v r x*f x := by
    rw [←integral_indicator hS,GammaSums.gamma_integral hv hr,←integral_indicator hS]
    apply integral_congr_ae (ae_of_all _ fun x=>?_ )
    by_cases h : x∈S <;> simp [h]
  have h := hs (a+1) (by linarith) (fun _=>1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at h
  rw [hs a ha, h,←integral_const_mul]
  apply setIntegral_congr_ae hS
  filter_upwards [Measure.ae_ne (volume:Measure ℝ) 0] with x hx _
  by_cases hp : 0≤x
  · simp only [gammaPDFReal,ite_eq_left hp, Gamma_add_one ha.ne',rpow_add_one hr.ne',
      show a+1-1=a by ring]
    rw [show x^a=x^(a-1)*x by rw [←rpow_add_one hx]; congr 1; ring]
    field_simp [ha.ne',hr.ne',(Gamma_pos_of_pos ha).ne']
  · simp [gammaPDFReal,hp]

theorem gamma_mean {a r : ℝ} (ha : 0<a) (hr : 0<r) : (∫ x,x ∂gammaMeasure a r)=a/r := by
  have := isProbabilityMeasure_gammaMeasure (by linarith : 0<a+1) hr
  simpa using gamma_first_set ha hr MeasurableSet.univ

theorem gamma_integrable {a r : ℝ} (ha : 0<a) (hr : 0<r) : Integrable id (gammaMeasure a r) := by
  by_contra hn
  exact (div_pos ha hr).ne' ((gamma_mean ha hr).symm.trans (integral_undef hn))

theorem gamma_interval_mass {a r l t : ℝ} (ha : 0<a) (hr : 0<r) (hl : 0≤l) (ht : l<t) :
    0<gammaMeasure a r (Ioo l t) := by
  apply pos_iff_ne_zero.mpr
  unfold gammaMeasure
  intro hz
  have hzero := (withDensity_apply_eq_zero (μ:=volume) (show Measurable (gammaPDF a r) by unfold gammaPDF; fun_prop)).mp hz
  have heq : {x | gammaPDF a r x ≠ 0} ∩ Ioo l t = Ioo l t := by
    apply inter_eq_right.mpr
    intro x hx
    exact (ENNReal.ofReal_pos.mpr (gammaPDFReal_pos ha hr (hl.trans_lt hx.1))).ne'
  rw [heq,Real.volume_Ioo] at hzero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne' hzero

end
end MuonOutlier.BetaFixed
