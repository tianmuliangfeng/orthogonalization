import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The rate-to-penalty step used in E.1 and G.3. The event can be any
measurable neighborhood on which the hinge cost stays uniformly positive.
The neighborhood probability estimate is an explicit input, not an LDP. -/
namespace MuonOutlier.PenaltyLimits
open Filter MeasureTheory
open scoped Topology

theorem event_cost_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {cost : Ω → ℝ} (hi : Integrable cost μ)
    (hn : 0 ≤ᵐ[μ] cost) {s : Set Ω} (hs : MeasurableSet s) {δ : ℝ}
    (hv : ∀ ω ∈ s, δ ≤ cost ω) : δ * μ.real s ≤ ∫ ω, cost ω ∂μ := by
  have h := setIntegral_mono_on (μ := μ) (integrableOn_const (measure_ne_top _ _))
    hi.integrableOn hs hv
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h.trans (setIntegral_le_integral hi hn)

theorem budget_times_lower_tail {B p : ℕ → ℝ} {b c : ℝ}
    (hpos : ∀ᶠ n in atTop, 0 < B n)
    (hlog : Tendsto (fun n => Real.log (B n) / n) atTop (𝓝 b)) (hc : c < b)
    (htail : ∀ᶠ (n : ℕ) in atTop, Real.exp (-c * n) ≤ p n) :
    Tendsto (fun n => B n * p n) atTop atTop := by
  let a := (b-c)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have hmid : c+a < b := by dsimp [a]; linarith
  have hl := hlog.eventually (lt_mem_nhds hmid)
  have hlim : Tendsto (fun n : ℕ => Real.exp (a*n)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  apply tendsto_atTop_mono' atTop _ hlim
  filter_upwards [hl, hpos, htail, eventually_gt_atTop (0 : ℕ)] with n hb hB hp hn
  change c+a < Real.log (B n) / n at hb
  have h := (lt_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hn)).1 hb
  calc Real.exp (a*n) ≤ Real.exp (Real.log (B n) + -c*n) :=
         Real.exp_le_exp.mpr (by nlinarith)
       _ = B n * Real.exp (-c*n) := by rw [Real.exp_add, Real.exp_log hB]
       _ ≤ B n * p n := mul_le_mul_of_nonneg_left hp hB.le

/-- A strictly active event cheaper than the log-budget rate forces the
scaled expected penalty to diverge, even with a width-dependent sample space. -/
theorem active_event_diverges {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (s : ∀ n, Set (Ω n)) (cost : ∀ n, Ω n → ℝ) {B : ℕ → ℝ} {b c δ : ℝ}
    (hδ : 0 < δ) (hpos : ∀ᶠ n in atTop, 0 < B n)
    (hlog : Tendsto (fun n => Real.log (B n) / n) atTop (𝓝 b)) (hc : c < b)
    (htail : ∀ᶠ (n : ℕ) in atTop, Real.exp (-c * n) ≤ (μ n).real (s n))
    (hcost : ∀ᶠ n in atTop, Integrable (cost n) (μ n) ∧ 0 ≤ᵐ[μ n] cost n)
    (hevent : ∀ᶠ n in atTop, MeasurableSet (s n) ∧ ∀ ω ∈ s n, δ ≤ cost n ω) :
    Tendsto (fun n => B n * ∫ ω, cost n ω ∂μ n) atTop atTop := by
  have hl := (budget_times_lower_tail hpos hlog hc htail).const_mul_atTop hδ
  apply tendsto_atTop_mono' atTop _ hl
  filter_upwards [hpos, hcost, hevent] with n hb hco hse
  have h := mul_le_mul_of_nonneg_left (event_cost_lower hco.1 hco.2 hse.1 hse.2) hb.le
  change δ * (B n * (μ n).real (s n)) ≤ _
  linarith only [h, mul_left_comm δ (B n) ((μ n).real (s n))]

/-- Coercivity of every real powered hinge in G.3, including p=1. -/
theorem powered_hinge_lower (r p : ℝ) (hp : 1 ≤ p) :
    r-2 ≤ (max (r-1) 0)^p := by
  by_cases hr : r ≤ 2
  · exact (sub_nonpos.mpr hr).trans (Real.rpow_nonneg (le_max_right _ _) _)
  have h : 1 ≤ r-1 := by linarith
  rw [max_eq_left (by linarith : 0 ≤ r-1)]
  have hpow := Real.rpow_le_rpow_of_exponent_le h hp
  rw [Real.rpow_one] at hpow
  linarith

/-- With a uniform positive lower bound a on the expected displacement
per largest scale, a budget above 2/a bounds every nonnegative-gain
competitor. The radius, its powered hinge and their integrals are explicit. -/
theorem scale_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (r : Ω → ℝ) {a M B p linear : ℝ} (ha : 0 < a) (hB : 2/a ≤ B) (hp : 1 ≤ p)
    (hi : Integrable r μ) (hh : Integrable (fun z => (max (r z-1) 0)^p) μ)
    (hmean : a*M ≤ ∫ z, r z ∂μ) (hlin : linear ≤ M)
    (hgain : 0 ≤ linear - B*(∫ z, (max (r z-1) 0)^p ∂μ)) : M ≤ 4/a := by
  have hb : 0 < B := (div_pos (by norm_num) ha).trans_le hB
  have h₁ := integral_mono (hi.sub (integrable_const (2:ℝ))) hh (fun z => powered_hinge_lower (r z) p hp)
  change (∫ z, r z-2 ∂μ) ≤ _ at h₁
  rw [integral_sub hi (integrable_const (2:ℝ)), integral_const] at h₁
  have hmass : μ.real Set.univ = 1 := by simp
  rw [hmass, one_smul] at h₁
  apply (le_div_iff₀ ha).2
  by_contra! h
  have hba := (div_le_iff₀ ha).1 hB
  have hM : 0 < M := by
    by_contra! hnon
    linarith only [h, mul_nonpos_of_nonpos_of_nonneg hnon ha.le]
  have hhalf : a*M/2 < ∫ z, (max (r z-1) 0)^p ∂μ := by
    linarith only [hmean, h₁, h, mul_comm M a]
  have hmul : M ≤ B*(a*M/2) := by
    nlinarith only [mul_le_mul_of_nonneg_right hba hM.le]
  linarith only [hgain, hlin, hmul, mul_lt_mul_of_pos_left hhalf hb]

end MuonOutlier.PenaltyLimits
