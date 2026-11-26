import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-dimensional calculations for the spectrum with one exceptional value.
The paper writes the width as n. Here the width is m + 1, so that m counts
the coordinates having the common bulk value. -/

namespace MuonOutlier.Spectrum

open scoped BigOperators

/-- Bulk eigenvalue that makes the trace equal to the width, for positive m. -/
noncomputable def bulk (m : ℕ) (x : ℝ) : ℝ := ((m : ℝ) + 1 - x) / m

/-- Index zero carries the outlier. All remaining indices carry the bulk value. -/
noncomputable def values (m : ℕ) (x : ℝ) (i : Fin (m + 1)) : ℝ :=
  if i = 0 then x else bulk m x

theorem values_pos (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (i : Fin (m + 1)) : 0 < values m x i := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hi : i = 0
  · simpa [values, hi] using hx
  · simpa [values, hi, bulk] using
      (div_pos (show 0 < (m : ℝ) + 1 - x by linarith) hm')

theorem sum_values (m : ℕ) (hm : 0 < m) (x : ℝ) :
    ∑ i, values m x i = (m : ℝ) + 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [Fin.sum_univ_succ]
  simp [values, bulk, nsmul_eq_mul]
  field_simp
  ring

/-- Squared L² distance from the flat spectrum, using uniform weights 1/(m+1). -/
theorem mean_sq_deviation (m : ℕ) (hm : 0 < m) (x : ℝ) :
    (∑ i, (values m x i - 1) ^ 2) / ((m : ℝ) + 1) = (1 - x) ^ 2 / m := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hw : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [Fin.sum_univ_succ]
  simp [values, bulk, nsmul_eq_mul]
  field_simp
  ring

/-- Determinant of the actual diagonal matrix built from the finite spectrum. -/
theorem det_diagonal_values (m : ℕ) (x : ℝ) :
    (Matrix.diagonal (values m x)).det = x * bulk m x ^ m := by
  rw [Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [values]

end MuonOutlier.Spectrum
