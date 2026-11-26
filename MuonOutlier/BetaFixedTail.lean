import MuonOutlier.BetaExactTwo
import MuonOutlier.BlockProbability
import MuonOutlier.GammaSums

/-! Fixed-shape Beta tails converge to chi-square tails as the other block grows. -/
namespace MuonOutlier.BetaFixed
open Real ProbabilityTheory MeasureTheory Set Filter BetaCutoff
open scoped Topology ENNReal
noncomputable section

theorem gamma_positive (a r:ℝ) : ∀ᵐ x ∂gammaMeasure a r,0<x := by
  have : NullSingletonClass (gammaMeasure a r) := by unfold gammaMeasure; infer_instance
  have h : ∀ᵐ x ∂gammaMeasure a r,0≤x := by
    rw [ae_iff]
    simp only [not_le] 
    change gammaMeasure a r (Iio 0)=0
    rw [gammaMeasure,withDensity_apply _ measurableSet_Iio,lintegral_gammaPDF_of_nonpos le_rfl]
  filter_upwards [h,Measure.ae_ne (gammaMeasure a r) 0] with x hx hn
  exact lt_of_le_of_ne hx hn.symm

theorem gamma_ratio_half {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ((gammaMeasure a (1/2)).prod (gammaMeasure b (1/2))).map (fun p=>p.1/(p.1+p.2)) =betaMeasure a b := by
  have := isProbabilityMeasure_gammaMeasure ha (by norm_num : (0:ℝ)<1/2)
  have := isProbabilityMeasure_gammaMeasure hb (by norm_num : (0:ℝ)<1/2)
  have hs (v:ℝ) (hv:0<v) : (gammaMeasure v (1/2)).map (fun x:ℝ=>x/2)=gammaMeasure v 1 := by
    simpa using GammaSums.gamma_div_law hv (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<2)
  rw [←BetaRatio.gamma_ratio ha hb,←hs a ha,←hs b hb,Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  change p.1/(p.1+p.2)=(p.1/2)/(p.1/2+p.2/2)
  rw [←add_div,div_div_div_cancel_right₀ (by norm_num : (2:ℝ)≠0)]

theorem beta_slice {a b q : ℝ} (ha : 0<a) (hb : 0<b) (hq : 0<q) :
    (betaMeasure a b).real (Ici q) =
      ∫ x,(gammaMeasure b (1/2)).real (Iic ((1/q-1)*x)) ∂gammaMeasure a (1/2) := by
  let μ:=gammaMeasure a (1/2)
  let ν:=gammaMeasure b (1/2)
  let :=isProbabilityMeasure_gammaMeasure ha (by norm_num : (0:ℝ)<1/2)
  let :=isProbabilityMeasure_gammaMeasure hb (by norm_num : (0:ℝ)<1/2)
  have hmono : Monotone (fun x=>ν (Iic x)) := fun _ _ h=>measure_mono (Iic_subset_Iic.mpr h)
  have hme := hmono.measurable
  have ht : Measurable (fun x:ℝ=>ν (Iic ((1/q-1)*x))) := hme.comp (by fun_prop)
  rw [measureReal_def,←gamma_ratio_half ha hb,Measure.map_apply (by fun_prop) measurableSet_Ici,
    Measure.prod_apply ((show Measurable (fun p:ℝ × ℝ=>p.1/(p.1+p.2)) by fun_prop) measurableSet_Ici)]
  change _=∫ x,(ν (Iic ((1/q-1)*x))).toReal ∂μ
  rw [integral_toReal ht.aemeasurable (ae_of_all _ fun x=>measure_lt_top _ _)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [gamma_positive a (1/2)] with x hx
  apply measure_congr
  filter_upwards [gamma_positive b (1/2)] with y hy
  change (q≤x/(x+y))=(y≤(1/q-1)*x)
  rw [le_div_iff₀ (add_pos hx hy)]
  apply propext
  rw [sub_mul,one_mul,one_div,←div_eq_inv_mul,le_sub_iff_add_le,le_div_iff₀ hq]
  constructor <;> intro h <;> linarith

theorem gamma_chernoff_zero {b : ℕ→ℝ} (hb : Tendsto b atTop atTop) {y:ℝ} (hy : 0<y) (hn:y≠1) :
    Tendsto (fun i=>exp (b i*(1+log y-y))) atTop (𝓝 0) := by
  have hneg : 1+log y-y<0 := by linarith [log_lt_sub_one_of_pos hy hn]
  exact tendsto_exp_atBot.comp (hb.atTop_mul_const_of_neg hneg)

theorem lower_cdf_limit {b u : ℕ→ℝ} (hb : Tendsto b atTop atTop) {t:ℝ} (ht : 0<t) (hu : Tendsto u atTop (𝓝 t))
    (hne : t≠1) : Tendsto (fun i=>(gammaMeasure (b i) (1/2)).real (Iic ((2*b i)*u i))) atTop
      (𝓝 (if t<1 then 0 else 1)) := by
  let y:=(t+1)/2
  have hy : 0<y := by unfold y; positivity
  rcases lt_or_gt_of_ne hne with ht'|ht'
  · rw [ite_eq_left ht']
    have hy' : y<1 := by dsimp [y]; linarith
    apply squeeze_zero' (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) _ (gamma_chernoff_zero hb hy hy'.ne)
    filter_upwards [hb.eventually_gt_atTop 0,hu.eventually_lt_const (show t<y by dsimp [y]; linarith)] with i hbi hui
    have := isProbabilityMeasure_gammaMeasure hbi (by norm_num : (0:ℝ)<1/2)
    have h := (BlockProbability.gamma_chernoff hbi (by norm_num : (0:ℝ)<1/2) hy).1 hy'.le
    have hm := measure_mono (Iic_subset_Iic.mpr (mul_le_mul_of_nonneg_left hui.le (by positivity : 0≤2*b i)))
      |>.trans (by simpa only [div_div_eq_mul_div,div_one,mul_comm (b i) 2] using h)
    simpa only [ENNReal.toReal_ofReal (exp_pos _).le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  · rw [ite_eq_right (not_lt.mpr ht'.le)]
    have hy' : 1<y := by dsimp [y]; linarith
    have he := (tendsto_const_nhds (x:=(1:ℝ))).sub (gamma_chernoff_zero hb hy hy'.ne')
    rw [sub_zero] at he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds _ _
    · filter_upwards [hb.eventually_gt_atTop 0,hu.eventually_const_lt (show y<t by dsimp [y]; linarith)] with i hbi hui
      have := isProbabilityMeasure_gammaMeasure hbi (by norm_num : (0:ℝ)<1/2)
      have h := (BlockProbability.gamma_chernoff hbi (by norm_num : (0:ℝ)<1/2) hy).2 hy'.le
      let ν:=gammaMeasure (b i) (1/2)
      have hm : ν (Ioi ((2*b i)*u i))≤ENNReal.ofReal (exp (b i*(1+log y-y))) := by
        apply (measure_mono (Ioi_subset_Ici (mul_le_mul_of_nonneg_left hui.le (by positivity : 0≤2*b i)))).trans
        simpa only [div_div_eq_mul_div,div_one,mul_comm (b i) 2] using h
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
      rw [ENNReal.toReal_ofReal (exp_pos _).le] at hh
      have hc := measureReal_compl (μ:=ν) (measurableSet_Iic (a:=(2*b i)*u i))
      simp only [compl_Iic,probReal_univ] at hc
      change ν.real _≤_ at hh
      change _≤ν.real _
      linarith
    · filter_upwards [hb.eventually_gt_atTop 0] with i hbi
      have := isProbabilityMeasure_gammaMeasure hbi (by norm_num : (0:ℝ)<1/2)
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

end
end MuonOutlier.BetaFixed
