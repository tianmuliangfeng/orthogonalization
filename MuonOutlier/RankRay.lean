import MuonOutlier.BetaCutoff
/-! The positive scale on the compact polar ray in Appendix J. -/
namespace MuonOutlier.RankRay
open Set Filter MeasureTheory ProbabilityTheory Real BetaCutoff
open scoped Topology Interval ENNReal
noncomputable section

def cutoffMoment (a b q : ℝ) := ∫ u in q..1, sqrt u ∂betaMeasure a b

def rayMoment (a b c t : ℝ) := ∫ u, (if c<t*sqrt u then sqrt u else 0) ∂betaMeasure a b

theorem sqrt_integrable {a b : ℝ} (ha : 0<a) (hb : 0<b) : Integrable sqrt (betaMeasure a b) := by
  have := isProbabilityMeasureBeta ha hb
  apply (integrable_const (1:ℝ)).mono' continuous_sqrt.aestronglyMeasurable
  filter_upwards [support_ae a b] with u hu
  simpa only [norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] using (sqrt_le_one.mpr hu.2.le)

theorem cutoff_continuous {a b : ℝ} (ha : 0<a) (hb : 0<b) : Continuous (cutoffMoment a b) := by
  have := isProbabilityMeasureBeta ha hb
  have : NullSingletonClass (betaMeasure a b) := by unfold betaMeasure; infer_instance
  convert ((sqrt_integrable ha hb).continuous_primitive 1).neg using 1
  funext q; exact intervalIntegral.integral_symm (μ:=betaMeasure a b) (f:=sqrt) 1 q

theorem cutoff_strict {a b : ℝ} (ha : 0<a) (hb : 0<b) : StrictAntiOn (cutoffMoment a b) (Icc 0 1) := by
  intro x hx y hy hxy
  have hi := sqrt_integrable ha hb
  have hpos := positive_interval ha hb hx.1 hy.2 hxy hi.intervalIntegrable
    (fun _ _ => sqrt_nonneg _) (fun u hu => sqrt_pos.mpr (hx.1.trans_lt hu.1))
  have h := intervalIntegral.integral_add_adjacent_intervals (a:=x) (b:=y) (c:=1)
    hi.intervalIntegrable hi.intervalIntegrable
  unfold cutoffMoment
  linarith

theorem cutoff_zero (a b : ℝ) : cutoffMoment a b 0 = ∫ u, sqrt u ∂betaMeasure a b := by
  have hm : ∀ᵐ u ∂betaMeasure a b, u∈Ioc (0:ℝ) 1 := (support_ae a b).mono fun _ h => ⟨h.1,h.2.le⟩
  rw [cutoffMoment,intervalIntegral.integral_of_le (by norm_num),Measure.restrict_eq_self_of_ae_mem hm]

theorem ray_flat {a b c t : ℝ} (hc : 0<c) (ht : t≤c) : rayMoment a b c t=0 := by
  unfold rayMoment
  convert integral_congr_ae (g:=fun _ : ℝ => (0:ℝ)) _ using 1
  · simp
  filter_upwards [support_ae a b] with u hu
  have he : t*sqrt u ≤ c := (mul_le_mul_of_nonneg_right ht (sqrt_nonneg _)).trans
    (by simpa using mul_le_mul_of_nonneg_left (sqrt_le_one.mpr hu.2.le) hc.le)
  simp [not_lt.mpr he]

theorem ray_tail {a b c t : ℝ} (hc : 0<c) (ht : c<t) :
    rayMoment a b c t = cutoffMoment a b ((c/t)^2) := by
  have ht' := hc.trans ht
  have hq0 := div_pos hc ht'
  have hq1 := (div_lt_one ht').mpr ht
  have hq : (c/t)^2≤1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq1.le) hq0.le]
  rw [cutoffMoment,intervalIntegral.integral_of_le hq,←integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards [support_ae a b] with u hu
  have h : c<t*sqrt u ↔ (c/t)^2<u := by
    rw [mul_comm t,←div_lt_iff₀ ht']
    exact (sq_lt_sq₀ hq0.le (sqrt_nonneg _)).symm.trans (by rw [sq_sqrt hu.1.le])
  by_cases hx : c<t*sqrt u
  · simp [hx,Set.indicator_of_mem (show u∈Ioc ((c/t)^2) 1 from ⟨h.mp hx,hu.2.le⟩)]
  · simp [hx,Set.indicator_of_notMem (show u∉Ioc ((c/t)^2) 1 from fun k => hx (h.mpr k.1))]

theorem ray_continuous {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Continuous (rayMoment a b c) := by
  have he : rayMoment a b c = fun t => cutoffMoment a b ((c/max t c)^2) := by
    funext t
    rcases le_or_gt t c with ht | ht
    · rw [ray_flat hc ht,max_eq_right ht,div_self hc.ne'];simp [cutoffMoment]
    · rw [max_eq_left ht.le,ray_tail hc ht]
  rw [he]
  exact (cutoff_continuous ha hb).comp (((continuous_const.div (continuous_id.max continuous_const)
    (fun t => (hc.trans_le (le_max_right t c)).ne')).pow 2))

theorem ray_limit {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Tendsto (rayMoment a b c) atTop (𝓝 (∫ u, sqrt u ∂betaMeasure a b)) := by
  have hq := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul c).pow 2
  simp only [mul_zero,zero_pow (by decide : 2≠0)] at hq
  rw [←cutoff_zero a b]
  apply ((cutoff_continuous ha hb).continuousAt.tendsto.comp hq).congr'
  filter_upwards [eventually_gt_atTop c] with t ht
  simp only [Function.comp_apply,ray_tail hc ht,div_eq_mul_inv]

private theorem threshold_strict {c : ℝ} (hc : 0<c) :
    StrictAntiOn (fun t : ℝ => (c/t)^2) (Ioi c) := by
  intro x hx y hy hxy
  exact (sq_lt_sq₀ (div_pos hc (hc.trans hy)).le (div_pos hc (hc.trans hx)).le).mpr
    (div_lt_div_of_pos_left hc (hc.trans hx) hxy)

private theorem threshold_mem {c t : ℝ} (hc : 0<c) (ht : c<t) : (c/t)^2 ∈ Ioo 0 1 := by
  have h0 := div_pos hc (hc.trans ht)
  have h1 := (div_lt_one (hc.trans ht)).mpr ht
  exact ⟨sq_pos_of_pos h0,by nlinarith [mul_pos (sub_pos.mpr h1) h0]⟩

theorem ray_strict {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    StrictMonoOn (rayMoment a b c) (Ioi c) := by
  intro x hx y hy hxy
  rw [ray_tail hc hx,ray_tail hc hy]
  exact cutoff_strict ha hb (Ioo_subset_Icc_self (threshold_mem hc hy))
    (Ioo_subset_Icc_self (threshold_mem hc hx)) (threshold_strict hc hx hy hxy)

theorem ray_upper {a b c t : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    rayMoment a b c t < ∫ u, sqrt u ∂betaMeasure a b := by
  rw [←cutoff_zero]
  by_cases h : c<t
  · rw [ray_tail hc h]
    exact cutoff_strict ha hb (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self (threshold_mem hc h)) (threshold_mem hc h).1
  · rw [ray_flat hc (le_of_not_gt h)]
    have ht := cutoff_strict ha hb (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
    simpa [cutoffMoment] using ht

/-- A finite positive scale solves the true strict-hinge ray equation
exactly when the budget exceeds the limiting directional derivative. -/
theorem unique_scale {a b c B τ : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (hB : 0<B) (hτ : 0<τ) :
    (∃! t : ℝ, 0<t ∧ B*rayMoment a b c t=τ) ↔ τ<B*(∫ u, sqrt u ∂betaMeasure a b) := by
  constructor
  · rintro ⟨t,⟨_,ht⟩,_⟩
    exact ht ▸ mul_lt_mul_of_pos_left (ray_upper ha hb hc) hB
  intro h
  have hstart : τ/B<cutoffMoment a b 0 := by rw [cutoff_zero]; exact (div_lt_iff₀ hB).mpr (by linarith)
  have hend : cutoffMoment a b 1<τ/B := by simpa [cutoffMoment] using div_pos hτ hB
  obtain ⟨q,hq,he⟩ := intermediate_value_Ioo' zero_le_one (cutoff_continuous ha hb).continuousOn ⟨hend,hstart⟩
  let t := c/sqrt q
  have hp := sqrt_pos.mpr hq.1
  have hs : sqrt q<1 := by simpa using Real.sqrt_lt_sqrt hq.1.le hq.2
  have ht : c<t := (lt_div_iff₀ hp).mpr (by nlinarith [mul_pos hc (sub_pos.mpr hs)])
  have heq : (c/t)^2=q := by dsimp [t];rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hc.ne',sq_sqrt hq.1.le]
  have htm : B*rayMoment a b c t=τ := by rw [ray_tail hc ht,heq,he];field_simp
  refine ⟨t,⟨hc.trans ht,htm⟩,?_⟩
  rintro z ⟨_,hz⟩
  have hcz : c<z := by
    by_contra! hle
    rw [ray_flat hc hle,mul_zero] at hz;linarith
  exact (ray_strict ha hb hc).injOn hcz ht (mul_left_cancel₀ hB.ne' (hz.trans htm.symm))

end
end MuonOutlier.RankRay
