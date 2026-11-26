import MuonOutlier.QuadraticSmallBallLower
import MuonOutlier.QuadraticSmallBallCap
import MuonOutlier.QuadraticIntervalBound

/-! Proposition C.3 and the sharp Frobenius correction in the main theorem. -/
namespace MuonOutlier.QuadraticSmallBall
open SphereGain Moments Real
open scoped Matrix.Norms.Frobenius ENNReal NNReal
noncomputable section

theorem matchingConstant_eq :
    matchingConstant = (1-exp (-1/2))^2/(2048*sqrt (exp 1)) := by
  have h : exp (1/2)^2 = exp 1 := by rw [sq,← exp_add]; norm_num
  rw [← h,Real.sqrt_sq (exp_pos _).le]
  rfl

theorem matchingConstant_pos : 0 < matchingConstant := by
  unfold matchingConstant
  have h : 0 < 1-exp (-1/2) := sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))
  positivity

/-- C.3 applies to every positive definite trace-one spectrum. -/
theorem matching_lower {m : ℕ} (C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hC : C.PosDef) (hc : C.trace=1) :
    ENNReal.ofReal (matchingConstant*(1+‖((m+1:ℕ):ℝ) • C - 1‖)) ≤
      cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C *
        ENNReal.ofReal (sqrt ((((m+1:ℕ):ℝ) • C).det)) := by
  apply matching_lower_of_interval C hC hc
  intro x hx
  apply QuadraticInterval.one_sided_interval _ _ x hx
  intro i
  have hp := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m) : (0:ℝ)<(m+1:ℕ)) (hC.eigenvalues_pos i)
  linarith

/-- Both sides of the sharp correction use absolute positive constants,
independent of the dimension and spectrum. -/
theorem sharp_frobenius {m : ℕ} (C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hC : C.PosDef) (hc : C.trace=1) :
    let T := ((m+1:ℕ):ℝ) • C
    let K := cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C
    ENNReal.ofReal (matchingConstant*(1+‖T-1‖)) ≤ K*ENNReal.ofReal (sqrt T.det) ∧
      K*ENNReal.ofReal (sqrt T.det) ≤ ENNReal.ofReal (200000*(1+‖T-1‖)) :=
  ⟨matching_lower C hC hc,(frobenius_cap C hC hc).2⟩

end
end MuonOutlier.QuadraticSmallBall
