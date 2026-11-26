import MuonOutlier.UniformMatrixGeometry
import MuonOutlier.UniformSlabTilt
import MuonOutlier.QuadraticSmallBallCap
import MuonOutlier.QuadraticSmallBallSharp

/-! Theorem 3.1 for the canonical spherical moment problem. -/
namespace MuonOutlier.UniformSlab
open MeasureTheory ProbabilityTheory Real Set QuadraticSmallBall SphereGain Moments
open scoped ENNReal Matrix.Norms.Frobenius
noncomputable section

theorem upper_ge_sixty {N M : ℝ} (hN : 1 ≤ N) (hM : 1 ≤ M) : 60 ≤ upper N M := by
  have hm : 1 ≤ sqrt (N*M) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hN hM)
  exact le_min (by linarith) (by linarith)

theorem uniform_gaussian_test {m : ℕ} (hm : 1 ≤ m) (H T : Mat (m+1)) (hH : H.IsHermitian)
    (hT : T.PosDef) (htr : T.trace=(m+1:ℕ)) (hcenter : (H*T).trace=0) :
    sqrt T.det/upper (m+1:ℕ) (operatorNorm T) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin (m+1)))).real {g | 0 ≤ dotProduct g.ofLp (H.mulVec g.ofLp)} := by
  have hM := op_one_of_trace T htr
  have hupper := upper_ge_sixty (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m) :
    (1:ℝ) ≤ (m+1:ℕ)) hM
  by_cases ht : 0 ≤ H.trace
  · have hsign := ENNReal.toReal_mono (measure_ne_top _ _) (QuadraticSign.gaussian_matrix_sign H hH ht)
    rw [ENNReal.toReal_ofReal (by norm_num)] at hsign
    apply le_trans _ hsign
    have hmean := (weighted_deviation (fun i => T i i) (fun _ => hT.diag_pos)
      (by simpa [Matrix.trace, Matrix.diag] using htr)).1
    have hd := (sqrt_le_sqrt (posDef_det_le_diag T hT)).trans hmean
    apply (div_le_iff₀ (by linarith : 0 < upper (m+1:ℕ) (operatorNorm T))).mpr
    linarith
  · obtain ⟨U,hpd,hty,hc,hD,hprob⟩ := spectral_test_data H T hH hT htr hcenter
    let V := Unitary.conjStarAlgAut ℝ (Mat (m+1)) (star U) T
    have hVM (i) : V i i ≤ operatorNorm T := (diagonal_le_op V i).trans_eq (conjugate_op (star U) T)
    exact (negative_uniform_test hm hH.eigenvalues (fun i => V i i) (fun _ => hpd.diag_pos)
      hc (hH.trace_eq_sum_eigenvalues ▸ lt_of_not_ge ht) hty hD hM hVM).trans_eq hprob

/-- The explicit dimension and operator-norm estimate, with the original
constants and the extended-real density cap. -/
theorem uniform_cap {m : ℕ} (hm : 1 ≤ m) (C : Mat (m+1)) (hC : C.PosDef) (hc : C.trace=1) :
    let T := ((m+1:ℕ):ℝ) • C
    let K := cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C
    1 ≤ K*ENNReal.ofReal (sqrt T.det) ∧
      K*ENNReal.ofReal (sqrt T.det) ≤ ENNReal.ofReal (min (500*(m+1:ℕ)) (800*sqrt ((m+1:ℕ)*operatorNorm T))) := by
  let N := ((m+1:ℕ):ℝ)
  let T := N • C
  have hN : 1 ≤ N := by dsimp only [N]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hT : T.PosDef := hC.smul (by linarith : 0 < N)
  have htr : T.trace=N := by simp [T,Matrix.trace_smul,hc]
  apply cap_from_centered_tests C hC hc (upper N (operatorNorm T))
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<60) (upper_ge_sixty hN (op_one_of_trace T htr)))
  exact fun H hh hcenter => uniform_gaussian_test hm H T hh hT htr hcenter

/-- Both bounds in the statement of Theorem 3.1, with the same constants
in all widths, for the same cap and in the original coordinates. -/
theorem critical_slope :
    ∃ c C₀ : ℝ, 0<c ∧ 0<C₀ ∧ ∀ (m : ℕ), 1 ≤ m → ∀ (C : Mat (m+1)), C.PosDef → C.trace=1 →
      let T := ((m+1:ℕ):ℝ) • C
      let Z := cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C * ENNReal.ofReal (sqrt T.det)
      (ENNReal.ofReal (c*(1+‖T-1‖)) ≤ Z ∧ Z ≤ ENNReal.ofReal (C₀*(1+‖T-1‖))) ∧
      (1 ≤ Z ∧ Z ≤ ENNReal.ofReal (min (500*(m+1:ℕ)) (800*sqrt ((m+1:ℕ)*operatorNorm T)))) := by
  refine ⟨matchingConstant,200000,matchingConstant_pos,by norm_num,?_⟩
  intro m hm C hC hc
  exact ⟨sharp_frobenius C hC hc,uniform_cap hm C hC hc⟩

end
end MuonOutlier.UniformSlab
