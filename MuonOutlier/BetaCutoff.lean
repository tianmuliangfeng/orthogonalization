import MuonOutlier.BetaRatio
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The unique upper-tail cutoff of the two-block projection law. -/
namespace MuonOutlier.BetaCutoff
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal Topology Interval
noncomputable section

theorem density_nonneg {a b : ℝ} (ha : 0<a) (hb : 0<b) (x : ℝ) :
    0 ≤ betaPDFReal a b x := by
  by_cases h : x∈Ioo 0 1
  · exact (betaPDFReal_pos h.1 h.2 ha hb).le
  · simp [betaPDFReal, show ¬(0<x ∧ x<1) from h]

theorem integral_beta {a b : ℝ} (ha : 0<a) (hb : 0<b) (f : ℝ → ℝ) :
    (∫ x, f x ∂betaMeasure a b) = ∫ x, betaPDFReal a b x*f x := by
  unfold betaMeasure betaPDF
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_betaPDFReal _ _).ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
  simp only [ENNReal.toReal_ofReal (density_nonneg ha hb _), smul_eq_mul]

theorem shift {a b : ℝ} (ha : 0<a) (hb : 0<b) (x : ℝ) :
    betaPDFReal a b x*x = a/(a+b)*betaPDFReal (a+1) b x := by
  by_cases hx : 0<x ∧ x<1
  · simp only [betaPDFReal, ite_eq_left hx, beta]
    rw [show a+1+b=a+b+1 by ring,Real.Gamma_add_one ha.ne',Real.Gamma_add_one (add_pos ha hb).ne',
      show a+1-1=a by ring]
    rw [show x^a = x^(a-1)*x by rw [← Real.rpow_add_one hx.1.ne']; congr 1; ring]
    field_simp [ha.ne',(add_pos ha hb).ne',(Gamma_pos_of_pos ha).ne',(Gamma_pos_of_pos hb).ne',
      (Gamma_pos_of_pos (add_pos ha hb)).ne']
  · simp [betaPDFReal,hx]

theorem mean {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ x, x ∂betaMeasure a b) = a/(a+b) := by
  have ha1 : 0<a+1 := by linarith
  have := isProbabilityMeasureBeta ha1 hb
  have hmass : (∫ x, betaPDFReal (a+1) b x) = 1 := by
    simpa using (integral_beta ha1 hb fun _ => 1).symm
  rw [integral_beta ha hb]
  simp only [shift ha hb,integral_const_mul,hmass,mul_one]

theorem support_ae (a b : ℝ) : ∀ᵐ x ∂betaMeasure a b, x∈Ioo 0 1 := by
  apply (ae_withDensity_iff (show Measurable (betaPDF a b) by unfold betaPDF; fun_prop)).mpr
  exact ae_of_all _ fun x hx => by
    by_contra hn
    apply hx
    simp [betaPDF,betaPDFReal, show ¬(0<x ∧ x<1) from hn]

theorem interval_mass {a b l r : ℝ} (ha : 0<a) (hb : 0<b) (hl : 0≤l) (hr : r≤1) (h : l<r) :
    0 < betaMeasure a b (Ioo l r) := by
  apply pos_iff_ne_zero.mpr
  unfold betaMeasure
  intro hz
  have hzero := (withDensity_apply_eq_zero (μ:=volume) (show Measurable (betaPDF a b) by unfold betaPDF; fun_prop)).mp hz
  have heq : {x | betaPDF a b x ≠ 0} ∩ Ioo l r = Ioo l r := by
    apply inter_eq_right.mpr
    intro x hx
    exact (ENNReal.ofReal_pos.mpr (betaPDFReal_pos (hl.trans_lt hx.1) (hx.2.trans_le hr) ha hb)).ne'
  rw [heq,Real.volume_Ioo] at hzero
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne' hzero

theorem coordinate_integrable {a b : ℝ} (ha : 0<a) (hb : 0<b) : Integrable id (betaMeasure a b) := by
  have := isProbabilityMeasureBeta ha hb
  apply Integrable.mono' (integrable_const (1:ℝ)) measurable_id.aestronglyMeasurable
  exact (support_ae a b).mono fun x hx => by simpa [abs_of_pos hx.1] using hx.2.le

def balance (a b s q : ℝ) := ∫ x in q..1, x-s ∂betaMeasure a b

theorem balance_continuous {a b : ℝ} (ha : 0<a) (hb : 0<b) (s : ℝ) : Continuous (balance a b s) := by
  have := isProbabilityMeasureBeta ha hb
  have : NullSingletonClass (betaMeasure a b) := by unfold betaMeasure; infer_instance
  have h := (coordinate_integrable ha hb).sub (integrable_const s)
  have hh := (h.continuous_primitive 1).neg
  convert hh using 1
  funext q
  exact intervalIntegral.integral_symm (μ:=betaMeasure a b) (f:=fun x:ℝ => x-s) 1 q

theorem positive_interval {a b l r : ℝ} (ha : 0<a) (hb : 0<b) (hl : 0≤l) (hr : r≤1) (h : l<r)
    {f : ℝ → ℝ} (hi : IntervalIntegrable f (betaMeasure a b) l r)
    (hn : ∀ x∈Ioc l r, 0≤ f x) (hp : ∀ x∈Ioo l r, 0< f x) :
    0 < ∫ x in l..r, f x ∂betaMeasure a b := by
  apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' _ hi).mpr
  · refine ⟨h,(interval_mass ha hb hl hr h).trans_le (measure_mono ?_)⟩
    intro x hx
    exact ⟨(hp x hx).ne',hx.1,hx.2.le⟩
  · rw [uIoc_of_le h.le]
    exact (ae_restrict_mem measurableSet_Ioc).mono hn

theorem balance_strict {a b s : ℝ} (ha : 0<a) (hb : 0<b) (hs : s<1) :
    StrictMonoOn (balance a b s) (Icc 0 s) := by
  have := isProbabilityMeasureBeta ha hb
  have hi := (coordinate_integrable ha hb).sub (integrable_const s)
  intro x hx y hy hxy
  have hpos := positive_interval ha hb hx.1 (hy.2.trans hs.le) hxy (hi.neg.intervalIntegrable)
    (fun z hz => by change 0 ≤ -(z-s); linarith [hz.2,hy.2])
    (fun z hz => by change 0 < -(z-s); linarith [hz.2,hy.2])
  have h := intervalIntegral.integral_add_adjacent_intervals (a:=x) (b:=y) (c:=1)
    hi.intervalIntegrable hi.intervalIntegrable
  unfold balance
  change 0 < ∫ z in x..y, -(z-s) ∂betaMeasure a b at hpos
  rw [intervalIntegral.integral_neg] at hpos
  change (∫ z in x..y,z-s ∂betaMeasure a b) + (∫ z in y..1,z-s ∂betaMeasure a b) =
    ∫ z in x..1,z-s ∂betaMeasure a b at h
  linarith

theorem cutoff_existsUnique {a b s : ℝ} (ha : 0<a) (hb : 0<b) (hmean : a/(a+b)<s) (hs : s<1) :
    ∃! q, q∈Ioo 0 s ∧ balance a b s q=0 := by
  have := isProbabilityMeasureBeta ha hb
  have h0 : 0<s := (div_pos ha (add_pos ha hb)).trans hmean
  have hi := (coordinate_integrable ha hb).sub (integrable_const s)
  have hstart : balance a b s 0 <0 := by
    have hmem : ∀ᵐ x ∂betaMeasure a b, x∈Ioc (0:ℝ) 1 :=
      (support_ae a b).mono fun _ h => ⟨h.1,h.2.le⟩
    rw [balance,intervalIntegral.integral_of_le (by norm_num), Measure.restrict_eq_self_of_ae_mem hmem,
      integral_sub (f:=fun x:ℝ => x) (coordinate_integrable ha hb) (integrable_const s),integral_const,probReal_univ,one_smul]
    linarith [mean ha hb]
  have hend : 0<balance a b s s := positive_interval ha hb h0.le le_rfl hs hi.intervalIntegrable
    (fun x hx => sub_nonneg.mpr hx.1.le) (fun x hx => sub_pos.mpr hx.1)
  obtain ⟨q,hq,heq⟩ := intermediate_value_Ioo h0.le (balance_continuous ha hb s).continuousOn ⟨hstart,hend⟩
  refine ⟨q,⟨hq,heq⟩,?_⟩
  intro x hx
  exact (balance_strict ha hb hs).injOn ⟨hx.1.1.le,hx.1.2.le⟩ ⟨hq.1.le,hq.2.le⟩ (hx.2.trans heq.symm)

def tailMean (μ : Measure ℝ) (q : ℝ) := (∫ x in Ici q, x ∂μ)/μ.real (Ici q)

theorem tail_mass {a b q : ℝ} (ha : 0<a) (hb : 0<b) (hq : q∈Ico 0 1) :
    0 < (betaMeasure a b).real (Ici q) := by
  have := isProbabilityMeasureBeta ha hb
  exact ENNReal.toReal_pos ((interval_mass ha hb hq.1 le_rfl hq.2).trans_le
    (measure_mono (fun _ h => h.1.le))).ne' (measure_ne_top _ _)

theorem balance_eq {a b s q : ℝ} (ha : 0<a) (hb : 0<b) (hq : q≤1) :
    balance a b s q = (∫ x in Ici q, x ∂betaMeasure a b) - (betaMeasure a b).real (Ici q)*s := by
  have := isProbabilityMeasureBeta ha hb
  have : NullSingletonClass (betaMeasure a b) := by unfold betaMeasure; infer_instance
  have he : Ioc q 1 =ᵐ[betaMeasure a b] Ici q := by
    filter_upwards [support_ae a b,Measure.ae_ne (betaMeasure a b) q] with x hx hxq
    change (q<x ∧ x≤1) = (q≤x)
    exact propext ⟨fun h => h.1.le,fun h => ⟨lt_of_le_of_ne h hxq.symm,hx.2.le⟩⟩
  rw [balance,intervalIntegral.integral_of_le hq,Measure.restrict_congr_set he,
    integral_sub (f:=fun x:ℝ => x) (coordinate_integrable ha hb).restrict (integrable_const s),
    setIntegral_const,smul_eq_mul]

/-- First assertion of D.1, stated with the actual conditional upper-tail mean. -/
theorem tailMean_cutoff {a b s : ℝ} (ha : 0<a) (hb : 0<b) (hmean : a/(a+b)<s) (hs : s<1) :
    ∃! q, q∈Ioo 0 s ∧ tailMean (betaMeasure a b) q=s := by
  have eqv (q:ℝ) (hq:q∈Ioo 0 s) : balance a b s q=0 ↔ tailMean (betaMeasure a b) q=s := by
    have hp := tail_mass ha hb ⟨hq.1.le,hq.2.trans hs⟩
    rw [balance_eq ha hb (hq.2.trans hs).le,sub_eq_zero,tailMean,div_eq_iff hp.ne',mul_comm]
  obtain ⟨q,⟨hq,h⟩,hu⟩ := cutoff_existsUnique ha hb hmean hs
  exact ⟨q,⟨hq,(eqv q hq).mp h⟩,fun x hx => hu x ⟨hx.1,(eqv x hx.1).mpr hx.2⟩⟩

end
end MuonOutlier.BetaCutoff

