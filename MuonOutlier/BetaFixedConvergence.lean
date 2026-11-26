import MuonOutlier.BetaFixedTail

/-! Convergence of the survival function at every positive moving continuity point. -/
namespace MuonOutlier.BetaFixed
open Real ProbabilityTheory MeasureTheory Set Filter BetaCutoff
open scoped Topology ENNReal
noncomputable section

theorem tail_limit {a : ℝ} (ha : 0<a) {b N Q : ℕ→ℝ} (hb : Tendsto b atTop atTop)
    (hscale : Tendsto (fun i=>N i/(2*b i)) atTop (𝓝 1)) (hN : Tendsto N atTop atTop)
    {T : ℝ} (hT : 0<T) (hQ : Tendsto Q atTop (𝓝 T)) :
    Tendsto (fun i=>(betaMeasure a (b i)).real (Ici (Q i/N i))) atTop
      (𝓝 ((gammaMeasure a (1/2)).real (Ici T))) := by
  let μ:=gammaMeasure a (1/2)
  let :=isProbabilityMeasure_gammaMeasure ha (by norm_num : (0:ℝ)<1/2)
  have : NullSingletonClass μ := by dsimp [μ,gammaMeasure]; infer_instance
  let u := fun i x=>(N i/(2*b i)/Q i-1/(2*b i))*x
  let F := fun i x=>(gammaMeasure (b i) (1/2)).real (Iic ((2*b i)*u i x))
  have heq : (fun i=> (betaMeasure a (b i)).real (Ici (Q i/N i))) =ᶠ[atTop]
      (fun i=>∫ x,F i x ∂μ) := by
    filter_upwards [hb.eventually_gt_atTop 0,hN.eventually_gt_atTop 0,hQ.eventually_const_lt hT] with i hi hn hq
    rw [beta_slice ha hi (div_pos hq hn)]
    apply integral_congr_ae (ae_of_all _ fun x=>?_)
    congr 2
    dsimp [u]
    field_simp [hn.ne',hq.ne',hi.ne']
  apply Tendsto.congr' heq.symm
  have hind : (∫ x,(Ici T).indicator (fun _:ℝ=> (1:ℝ)) x ∂μ)= μ.real (Ici T) := by
    rw [integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,mul_one]
  rw [←show (∫ x,(Ici T).indicator (fun _:ℝ=> (1:ℝ)) x ∂μ)= (gammaMeasure a (1/2)).real (Ici T) from hind]
  apply tendsto_integral_filter_of_norm_le_const
  · refine Eventually.of_forall fun i=>?_ 
    have hm : Monotone (fun t=>(gammaMeasure (b i) (1/2)) (Iic t)) := fun _ _ h=>measure_mono (Iic_subset_Iic.mpr h)
    exact (ENNReal.measurable_toReal.comp (hm.measurable.comp (by dsimp [u]; fun_prop))).aestronglyMeasurable
  · refine ⟨1,?_⟩
    filter_upwards [hb.eventually_gt_atTop 0] with i hi
    have :=isProbabilityMeasure_gammaMeasure hi (by norm_num : (0:ℝ)<1/2)
    exact ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (measureReal_nonneg : 0≤F i x)]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  · filter_upwards [gamma_positive a (1/2),Measure.ae_ne μ T] with x hx hxT
    have hdiv := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (hb.const_mul_atTop (by norm_num : (0:ℝ)<2))
    have hu : Tendsto (fun i=>u i x) atTop (𝓝 (x/T)) := by
      simpa [u,div_eq_inv_mul,mul_comm] using (((hscale.div hQ hT.ne').sub hdiv).mul_const x)
    have hn : x/T≠1 := by intro he; apply hxT; simpa using (div_eq_iff hT.ne').mp he
    have H := lower_cdf_limit hb (div_pos hx hT) hu hn
    by_cases h : x<T
    · simpa [F,div_lt_one hT,h,Set.indicator_of_notMem (show x∉Ici T from not_le.mpr h)] using H
    · simpa [F,div_lt_one hT,h,Set.indicator_of_mem (show x∈Ici T from le_of_not_gt h)] using H

end
end MuonOutlier.BetaFixed
