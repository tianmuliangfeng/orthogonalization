import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The determinant contribution in the single-outlier example. The dimension is
  m + 1, with one small eigenvalue and m identical bulk eigenvalues. -/

namespace MuonOutlier.LogRate

open Filter
open scoped Topology

/-- Product of the eigenvalues of the normalized single-outlier spectrum. -/
noncomputable def detValue (γ : ℝ) (m : ℕ) : ℝ :=
  let x := Real.exp (-γ * ((m : ℝ) + 1))
  x * ((((m : ℝ) + 1) - x) / m) ^ m

/-- The bulk correction to the log determinant lies between zero and one. -/
theorem log_detValue_bounds {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (hm : 0 < m) :
    -γ * ((m : ℝ) + 1) ≤ Real.log (detValue γ m) ∧
    Real.log (detValue γ m) ≤ -γ * ((m : ℝ) + 1) + 1 := by
  let x := Real.exp (-γ * ((m : ℝ) + 1))
  let a := (((m : ℝ) + 1) - x) / (m : ℝ)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : 0 < x := Real.exp_pos _
  have hx' : x ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (by positivity))
  have ha : 1 ≤ a := by
    apply (le_div_iff₀ hm').mpr
    linarith
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hmass : a * m = (m : ℝ) + 1 - x := div_mul_cancel₀ _ hm'.ne'
  have hlog : Real.log (detValue γ m) = -γ * ((m : ℝ) + 1) + m * Real.log a := by
    change Real.log (x * a ^ m) = _
    rw [Real.log_mul hx.ne' (pow_pos ha' _).ne', Real.log_pow]
    simp [x]
  rw [hlog]
  have hlow := mul_nonneg hm'.le (Real.log_nonneg ha)
  have hhigh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ha') hm'.le
  constructor <;> nlinarith

/-- For every nonnegative decay rate, the normalized negative log determinant
  approaches half that rate as the width tends to infinity. -/
theorem tendsto_negLog_detValue {γ : ℝ} (hγ : 0 ≤ γ) :
    Tendsto (fun m : ℕ => -Real.log (detValue γ m) / (2 * ((m : ℝ) + 1)))
      atTop (𝓝 (γ / 2)) := by
  let correction := fun m : ℕ =>
    (Real.log (detValue γ m) + γ * ((m : ℝ) + 1)) / ((m : ℝ) + 1)
  have hc : Tendsto correction atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have h := (log_detValue_bounds hγ hm).1
      exact div_nonneg (by linarith) (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
      have h := (log_detValue_bounds hγ hm).2
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hlim : Tendsto (fun m => (γ - correction m) / 2) atTop (𝓝 (γ / 2)) := by
    simpa using ((tendsto_const_nhds (x := γ)).sub hc).div_const 2
  apply hlim.congr
  intro m
  dsimp [correction]
  have hn : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end MuonOutlier.LogRate
