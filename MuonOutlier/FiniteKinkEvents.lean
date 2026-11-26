import MuonOutlier.BetaCutoff
import Mathlib.MeasureTheory.Measure.Prod

/-! Off-kink events used by the finite-width first-order equations. -/
namespace MuonOutlier.FiniteStationarity
open Set MeasureTheory ProbabilityTheory Real

theorem beta_no_kink (a b x y : ℝ) (hx : 0<x) (hy : 0<y) (hxy : x≠y) :
    ∀ᵐ u ∂betaMeasure a b, sqrt (u*x^2 + (1-u)*y^2) ≠ 1 := by
  have : NullSingletonClass (betaMeasure a b) := by unfold betaMeasure; infer_instance
  have hd : x^2-y^2 ≠ 0 := by
    intro h
    apply hxy
    exact (sq_eq_sq₀ hx.le hy.le).mp (sub_eq_zero.mp h)
  filter_upwards [BetaCutoff.support_ae a b,Measure.ae_ne (betaMeasure a b) ((1-y^2)/(x^2-y^2))]
    with u hu hue
  intro heq
  have hn : 0 ≤ u*x^2+(1-u)*y^2 := by
    have hu1 : 0≤1-u := by linarith [hu.2]
    exact add_nonneg (mul_nonneg hu.1.le (sq_nonneg _)) (mul_nonneg hu1 (sq_nonneg _))
  have H := Real.sq_sqrt hn
  rw [heq] at H
  apply hue
  apply (eq_div_iff hd).mpr
  nlinarith

theorem independent_radius_no_kink {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (s : Ω → ℝ) (hs : Measurable s) :
    ∀ᵐ p ∂μ.prod ν, p.1*s p.2 ≠ 1 := by
  rw [ae_iff]
  have hm : MeasurableSet {p : ℝ × Ω | ¬ p.1*s p.2 ≠ 1} :=
    (measurableSet_eq_fun (measurable_fst.mul (hs.comp measurable_snd)) measurable_const).compl.compl
  rw [Measure.prod_apply_symm hm]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards with z
  by_cases hz : s z=0
  · simp [hz]
  · apply measure_mono_null _ (measure_singleton (1/s z))
    intro r hr
    change r = 1/s z
    apply (eq_div_iff hz).mpr
    simpa using hr

end MuonOutlier.FiniteStationarity
