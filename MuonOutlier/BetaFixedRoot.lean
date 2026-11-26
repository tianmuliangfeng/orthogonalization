import MuonOutlier.BetaFixedMoments
import MuonOutlier.BetaFixedTail

/-! Existence and strict bracketing of the limiting chi-square cutoff. -/
namespace MuonOutlier.BetaFixed
open Real ProbabilityTheory MeasureTheory Set Filter BetaCutoff
open scoped Topology Interval ENNReal
noncomputable section

def gammaBalance (a s t : ℝ) := 2*a-s-∫ x in 0..t,x-s ∂gammaMeasure a (1/2)

theorem gamma_balance_tail {a s t:ℝ} (ha : 0<a) (ht:0≤t) :
    gammaBalance a s t=(∫ x in Ici t,x ∂gammaMeasure a (1/2))-(gammaMeasure a (1/2)).real (Ici t)*s := by
  let μ:= gammaMeasure a (1/2)
  let :=isProbabilityMeasure_gammaMeasure ha (by norm_num : (0:ℝ)<1/2)
  have : NullSingletonClass μ := by dsimp [μ,gammaMeasure]; infer_instance
  have hi : Integrable (fun x:ℝ=>x-s) μ := (gamma_integrable ha (by norm_num)).sub (integrable_const s)
  have he : (Ioc 0 t)ᶜ=ᵐ[μ] Ici t := by
    filter_upwards [gamma_positive a (1/2),Measure.ae_ne μ t] with x hx hxt
    change (¬(0<x ∧ x≤t))=(t≤x)
    simp only [hx,true_and,not_le]
    exact propext ⟨le_of_lt,fun h=>lt_of_le_of_ne h hxt.symm⟩
  have heq := integral_add_compl (s:=Ioc 0 t) measurableSet_Ioc hi
  rw [Measure.restrict_congr_set he] at heq
  unfold gammaBalance
  change 2*a-s-(∫ x in 0..t,x-s ∂μ)=(∫ x in Ici t,x ∂μ)-μ.real (Ici t)*s
  rw [intervalIntegral.integral_of_le ht]
  rw [integral_sub (μ:=μ.restrict (Ici t)) (f:=fun x:ℝ=>x) (gamma_integrable ha (by norm_num)).restrict (integrable_const s),
      setIntegral_const,smul_eq_mul,integral_sub (f:=fun x:ℝ=>x) (gamma_integrable ha (by norm_num)) (integrable_const s),
      integral_const,probReal_univ,one_smul,gamma_mean ha (by norm_num)] at heq
  dsimp [μ] at *
  linarith

theorem gamma_balance_strict {a s : ℝ} (ha:0<a) : StrictMonoOn (gammaBalance a s) (Icc 0 s) := by
  let μ:= gammaMeasure a (1/2)
  let :=isProbabilityMeasure_gammaMeasure ha (by norm_num : (0:ℝ)<1/2)
  have hi : Integrable (fun x:ℝ=>x-s) μ := (gamma_integrable ha (by norm_num)).sub (integrable_const s)
  intro x hx y hy hxy
  have hpos : 0<∫ z in x..y,-(z-s) ∂μ := by
    apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' _ hi.neg.intervalIntegrable).mpr
    · refine ⟨hxy,(gamma_interval_mass ha (by norm_num) hx.1 hxy).trans_le (measure_mono ?_)⟩
      intro z hz
      exact ⟨(show 0< -(z-s) by linarith [hz.2,hy.2]).ne',hz.1,hz.2.le⟩
    · rw [uIoc_of_le hxy.le]
      exact (ae_restrict_mem measurableSet_Ioc).mono fun z hz=>by change 0≤ -(z-s); linarith [hz.2,hy.2]
  have had := intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=x) (c:=y) hi.intervalIntegrable hi.intervalIntegrable
  rw [intervalIntegral.integral_neg] at hpos
  change (∫ z in 0..x,z-s ∂μ)+(∫ z in x..y,z-s ∂μ)=∫ z in 0..y,z-s ∂μ at had
  change 2*a-s-(∫ z in 0..x,z-s ∂μ)<2*a-s-(∫ z in 0..y,z-s ∂μ)
  linarith

theorem gamma_tail_pos {a t:ℝ} (ha:0<a) (ht:0≤t) : 0<(gammaMeasure a (1/2)).real (Ici t) := by
  let :=isProbabilityMeasure_gammaMeasure ha (by norm_num : (0:ℝ)<1/2)
  exact ENNReal.toReal_pos ((gamma_interval_mass ha (by norm_num) ht (lt_add_one t)).trans_le
    (measure_mono (fun _ h=>h.1.le))).ne' (measure_ne_top _ _)

theorem gamma_cutoff {a s:ℝ} (ha:0<a) (hs:2*a<s) :
    ∃! t, t∈Ioo 0 s ∧ tailMean (gammaMeasure a (1/2)) t=s := by
  let μ:= gammaMeasure a (1/2)
  let :=isProbabilityMeasure_gammaMeasure ha (by norm_num : (0:ℝ)<1/2)
  have : NullSingletonClass μ := by dsimp [μ,gammaMeasure]; infer_instance
  have hi : Integrable (fun x:ℝ=>x-s) μ := (gamma_integrable ha (by norm_num)).sub (integrable_const s)
  have hcont : Continuous (gammaBalance a s) := continuous_const.sub (hi.continuous_primitive 0)
  have hstart : gammaBalance a s 0<0 := by simp [gammaBalance]; linarith
  have hspos : 0<s := by linarith
  have hend : 0<gammaBalance a s s := by
    rw [gamma_balance_tail ha hspos.le]
    change 0<(∫ x in Ici s,x ∂μ)-μ.real (Ici s)*s
    rw [←smul_eq_mul,←setIntegral_const,←integral_sub (f:=fun x:ℝ=>x) (gamma_integrable ha (by norm_num)).restrict (integrable_const s)]
    apply (integral_pos_iff_support_of_nonneg_ae _ hi.restrict).mpr
    · apply (gamma_interval_mass ha (by norm_num : (0:ℝ)<1/2) hspos.le (lt_add_one s)).trans_le
      rw [Measure.restrict_apply (measurableSet_support (show Measurable (fun x:ℝ=>x-s) by fun_prop))]
      apply measure_mono
      intro x hx
      exact ⟨(sub_pos.mpr hx.1).ne',hx.1.le⟩
    · exact (ae_restrict_mem measurableSet_Ici).mono fun x hx=>sub_nonneg.mpr hx
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo hspos.le hcont.continuousOn ⟨hstart,hend⟩
  have eqv (q:ℝ) (hq:0≤q) : gammaBalance a s q=0 ↔ tailMean μ q=s := by
    rw [gamma_balance_tail ha hq,sub_eq_zero,tailMean,div_eq_iff (gamma_tail_pos ha hq).ne',mul_comm]
  refine ⟨t,⟨ht,(eqv t ht.1.le).mp he⟩,?_⟩
  intro q hq
  exact (gamma_balance_strict ha).injOn ⟨hq.1.1.le,hq.1.2.le⟩ ⟨ht.1.le,ht.2.le⟩ (((eqv q hq.1.1.le).mpr hq.2).trans he.symm)

end
end MuonOutlier.BetaFixed
