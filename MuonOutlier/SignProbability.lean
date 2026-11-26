import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The strict-sign probability in B.2 from the first, second and fourth
moments. A pointwise polynomial minorant gives the paper's constant 1/60. -/
namespace MuonOutlier.SignProbability
open MeasureTheory

private theorem tangent_fourth {y : ℝ} (hy : 0 ≤ y) :
    3*y^2 ≤ y^4 + 2*y := by
  nlinarith [mul_nonneg (sq_nonneg (y-1)) (mul_nonneg hy (show 0 ≤ y+2 by linarith))]

theorem sign_minorant (y : ℝ) :
    2*y^2 ≤ y^4 - 2*y + 4*(if 0 < y then 1 else 0) := by
  by_cases h : 0 < y
  · simp only [ite_eq_left h]
    nlinarith [tangent_fourth h.le, sq_nonneg (y-2)]
  · simp only [ite_eq_right h]
    nlinarith [tangent_fourth (show 0 ≤ -y by linarith), sq_nonneg y]

theorem probability_of_normalized_moments {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hm : Measurable Y) (hY : Integrable Y μ) (h₂ : Integrable (fun z => Y z ^ 2) μ)
    (h₄ : Integrable (fun z => Y z ^ 4) μ) (h₁eq : (∫ z, Y z ∂μ) = 0)
    (h₂eq : (∫ z, Y z^2 ∂μ) = 1/15) (h₄le : (∫ z, Y z^4 ∂μ) ≤ 1/15) :
    1/60 ≤ μ.real {z | 0 < Y z} := by
  let E := {z | 0 < Y z}
  have hE : MeasurableSet E := measurableSet_lt measurable_const hm
  let I := E.indicator (fun _ => (1:ℝ))
  have hI : Integrable I μ := (integrable_const (1:ℝ)).indicator hE
  have hIE : (∫ z, I z ∂μ) = μ.real E := by simp [I, integral_indicator hE]
  have hp (z) : 2*Y z^2 ≤ Y z^4-2*Y z+4*I z := by
    simpa [I, E, Set.indicator, Set.mem_ofPred_eq] using sign_minorant (Y z)
  have h := integral_mono (h₂.const_mul 2) ((h₄.sub (hY.const_mul 2)).add (hI.const_mul 4)) hp
  change (∫ z, 2*Y z^2 ∂μ) ≤ ∫ z, Y z^4 - 2*Y z + 4*I z ∂μ at h
  have hsub : Integrable (fun z => Y z^4 - 2*Y z) μ := h₄.sub (hY.const_mul 2)
  rw [integral_const_mul, integral_add hsub (hI.const_mul 4),
    integral_sub h₄ (hY.const_mul 2), integral_const_mul, integral_const_mul,
    h₁eq, h₂eq, hIE] at h
  change 1/60 ≤ μ.real E
  linarith

/-- Centered nondegenerate variables with fourth moment at most 15 times
the squared second moment put probability at least 1/60 on the positive ray. -/
theorem positive_probability {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {V : ℝ}
    (hm : Measurable X) (hX : Integrable X μ) (h₂ : Integrable (fun z => X z ^ 2) μ)
    (h₄ : Integrable (fun z => X z ^ 4) μ) (h₁eq : (∫ z, X z ∂μ) = 0)
    (h₂eq : (∫ z, X z^2 ∂μ) = V) (hV : 0 < V)
    (h₄le : (∫ z, X z^4 ∂μ) ≤ 15*V^2) : 1/60 ≤ μ.real {z | 0 < X z} := by
  let a := Real.sqrt (15*V)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha₂ : a^2 = 15*V := Real.sq_sqrt (by positivity)
  have ha₄ : a^4 = (15*V)^2 := by rw [← ha₂]; ring
  let Y := fun z => X z / a
  have he (k : ℕ) : (fun z => Y z ^ k) = fun z => X z ^ k / a^k := by
    funext z
    exact div_pow _ _ _
  have h := probability_of_normalized_moments (μ := μ) (Y := Y) (hm.div_const a)
    (hX.div_const a) (he 2 ▸ h₂.div_const _) (he 4 ▸ h₄.div_const _)
  have hy₁ : (∫ z, Y z ∂μ) = 0 := by simp [Y, integral_div, h₁eq]
  have hy₂ : (∫ z, Y z^2 ∂μ) = 1/15 := by
    rw [show (∫ z, Y z^2 ∂μ) = (∫ z, X z^2 ∂μ) / a^2 by simp only [Y, div_pow, integral_div], h₂eq, ha₂]
    field_simp [hV.ne']
  have hy₄ : (∫ z, Y z^4 ∂μ) ≤ 1/15 := by
    rw [show (∫ z, Y z^4 ∂μ) = (∫ z, X z^4 ∂μ) / a^4 by simp only [Y, div_pow, integral_div],
      div_le_iff₀ (pow_pos ha _), ha₄]
    linarith
  simpa [Y, div_pos_iff_of_pos_right ha] using h hy₁ hy₂ hy₄

end MuonOutlier.SignProbability
