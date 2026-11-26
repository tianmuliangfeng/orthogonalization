import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! Sum the tilted positive-part test over unit intervals starting at -1. -/
namespace MuonOutlier.QuadraticSmallBall
open MeasureTheory Set Real
open scoped ENNReal BigOperators
noncomputable section

/-- The exact geometric factor when each unit-interval mass above -1 is
bounded. Only the one-sided family of intervals appears. -/
theorem tilted_envelope {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hm : Measurable Z) {P : ℝ}
    (h : ∀ x : ℝ, -1 ≤ x → μ.real {g | Z g ∈ Icc x (x+1)} ≤ P) :
    (∫⁻ g, ENNReal.ofReal (max (1+Z g) 0 * exp (-(Z g)/2)) ∂μ) ≤
      ENNReal.ofReal (P*exp (1/2)/(1-exp (-1/2))^2) := by
  let r := exp (-1/2)
  have hr : 0 < r := exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hrnorm : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr.le]; exact hr'
  let w := fun j : ℕ => exp (1/2)*((j:ℝ)+1)*r^j
  have hw (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  let E := fun j : ℕ => {g | Z g ∈ Icc ((j:ℝ)-1) j}
  have he (j : ℕ) : MeasurableSet (E j) := hm measurableSet_Icc
  have hp (j : ℕ) : μ (E j) ≤ ENNReal.ofReal P := by
    have H := ENNReal.ofReal_le_ofReal (h ((j:ℝ)-1) (by linarith [Nat.cast_nonneg (α := ℝ) j]))
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), sub_add_cancel] at H
    exact H
  have hP : 0 ≤ P := (measureReal_nonneg (μ := μ)).trans (h 0 (by norm_num))
  let f := fun j => (E j).indicator (fun _ => ENNReal.ofReal (w j))
  have hf (j) : Measurable (f j) := measurable_const.indicator (he j)
  have hb (g) : ENNReal.ofReal (max (1+Z g) 0 * exp (-(Z g)/2)) ≤ ∑' j, f j g := by
    by_cases hz : 0 ≤ 1+Z g
    · let j := ⌊1+Z g⌋₊
      have hj0 := Nat.floor_le hz
      have hj1 := Nat.lt_floor_add_one (1+Z g)
      change (j:ℝ) ≤ 1+Z g at hj0
      change 1+Z g < (j:ℝ)+1 at hj1
      have hmem : g ∈ E j := ⟨by linarith, by linarith⟩
      have hpow : exp ((1-(j:ℝ))/2) = exp (1/2)*r^j := by
        rw [show (1-(j:ℝ))/2 = 1/2+(j:ℝ)*(-1/2) by ring, Real.exp_add, Real.exp_nat_mul]
      apply le_trans _ (ENNReal.le_tsum j)
      change _ ≤ (E j).indicator _ g
      rw [indicator_of_mem hmem, max_eq_left hz]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ((j:ℝ)+1)*exp ((1-(j:ℝ))/2) := mul_le_mul hj1.le
          (Real.exp_le_exp.mpr (by linarith)) (exp_pos _).le (by positivity)
        _ = _ := by rw [hpow]; dsimp [w]; ring
    · rw [max_eq_right (le_of_not_ge hz),zero_mul,ENNReal.ofReal_zero]
      exact bot_le
  have hsum : HasSum w (exp (1/2)/(1-r)^2) := by
    have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hrnorm
    have h2 := hasSum_geometric_of_norm_lt_one hrnorm
    convert! (h1.add h2).mul_left (exp (1/2)) using 1
    · ext j
      dsimp [w]
      ring
    · field_simp [(sub_pos.mpr hr').ne']
      ring
  calc
    _ ≤ ∫⁻ g, ∑' j, f j g ∂μ := lintegral_mono hb
    _ = ∑' j, ENNReal.ofReal (w j)*μ (E j) := by
      rw [lintegral_tsum (fun j => (hf j).aemeasurable)]
      congr 1
      funext j
      simp [f, lintegral_indicator (he j)]
    _ ≤ ∑' j, ENNReal.ofReal (w j)*ENNReal.ofReal P :=
      ENNReal.tsum_le_tsum (fun j => mul_le_mul_right (hp j) _)
    _ = _ := by
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hw hsum.summable, hsum.tsum_eq,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [r]
      ring

end
end MuonOutlier.QuadraticSmallBall

