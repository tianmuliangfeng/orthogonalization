import MuonOutlier.BetaProposition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The upper multiplicity two example in Appendix B. -/
namespace MuonOutlier.BetaExactTwo
open Real ProbabilityTheory MeasureTheory Filter Set BetaCutoff BetaMatrix
open scoped ENNReal Topology Interval
noncomputable section

theorem set_beta {a b : ℝ} (ha : 0<a) (hb : 0<b) (S : Set ℝ) (hS : MeasurableSet S) (f : ℝ→ℝ) :
    (∫ x in S,f x ∂betaMeasure a b)=∫ x in S,betaPDFReal a b x*f x := by
  rw [← integral_indicator hS,integral_beta ha hb,←integral_indicator hS]
  apply integral_congr_ae (ae_of_all _ fun x=>?_ )
  by_cases h : x∈S <;> simp [h]

theorem interval_formula {b q : ℝ} (hb : 0<b) (hq : q∈Ico 0 1) (f : ℝ→ℝ) :
    (∫ x in Ici q,f x ∂betaMeasure 1 b) =
      ∫ x in q..1,b*(1-x)^(b-1)*f x := by
  have : NullSingletonClass (betaMeasure 1 b) := by unfold betaMeasure; infer_instance
  have hs : Ici q=ᵐ[betaMeasure 1 b]Ioc q 1 := by
    filter_upwards [support_ae 1 b,Measure.ae_ne (betaMeasure 1 b) q] with x hx hn
    change (q≤x)=(q<x ∧ x≤1)
    exact propext ⟨fun h=>⟨lt_of_le_of_ne h hn.symm,hx.2.le⟩,fun h=>h.1.le⟩
  rw [Measure.restrict_congr_set hs,set_beta zero_lt_one hb _ measurableSet_Ioc,
    intervalIntegral.integral_of_le hq.2.le]
  apply setIntegral_congr_ae measurableSet_Ioc
  filter_upwards [Measure.ae_ne (volume:Measure ℝ) 1] with x hx
  intro h
  have hk : 0<x ∧ x<1 := ⟨hq.1.trans_lt h.1,lt_of_le_of_ne h.2 hx⟩
  simp [betaPDFReal,hk,beta,add_comm (1:ℝ) b,Gamma_add_one hb.ne',Real.Gamma_one,
    (Gamma_pos_of_pos hb).ne']

theorem reflected_power {b q : ℝ} (hb : 0<b) :
    (∫ x in q..1,(1-x)^(b-1))=(1-q)^b/b := by
  rw [intervalIntegral.integral_comp_sub_left (fun t:ℝ=>t^(b-1)) 1,sub_self,
    integral_rpow (Or.inl (by linarith : -1<b-1)),sub_add_cancel,zero_rpow hb.ne',sub_zero]

theorem tail_prob {b q : ℝ} (hb : 0<b) (hq : q∈Ico 0 1) :
    (betaMeasure 1 b).real (Ici q)=(1-q)^b := by
  have hi := interval_formula hb hq (fun _=>1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hi
  rw [hi,intervalIntegral.integral_const_mul,reflected_power hb]
  field_simp [hb.ne']

theorem tail_mean {b q : ℝ} (hb : 0<b) (hq : q∈Ico 0 1) :
    tailMean (betaMeasure 1 b) q = q+(1-q)/(b+1) := by
  have := isProbabilityMeasureBeta zero_lt_one hb
  have hb' : 0<b+1 := by linarith
  have hn : Integrable (fun x:ℝ=>x) (betaMeasure 1 b) := coordinate_integrable zero_lt_one hb
  have h := interval_formula hb hq (fun x=>1-x)
  have he : (∫ x in q..1,b*(1-x)^(b-1)*(1-x)) = b*(∫ x in q..1,(1-x)^((b+1)-1)) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne (volume:Measure ℝ) 1] with x hx hx'
    have hxq : x∈Ioc q 1 := by simpa only [uIoc_of_le hq.2.le] using hx'
    have h0 : x<1 := lt_of_le_of_ne hxq.2 hx
    rw [mul_assoc,←rpow_add_one (sub_pos.mpr h0).ne',sub_add_cancel,add_sub_cancel_right]
  rw [he,reflected_power hb',integral_sub (integrable_const _) hn.restrict,setIntegral_const,smul_eq_mul,mul_one,
    tail_prob hb hq,rpow_add_one (sub_pos.mpr hq.2).ne'] at h
  rw [tailMean,tail_prob hb hq]
  have hu := rpow_pos_of_pos (sub_pos.mpr hq.2) b
  apply (div_eq_iff hu.ne').mpr
  field_simp [hb'.ne'] at h ⊢
  linarith

end
end MuonOutlier.BetaExactTwo
