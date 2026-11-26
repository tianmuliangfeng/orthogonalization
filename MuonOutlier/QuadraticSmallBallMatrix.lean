import Mathlib.Analysis.Complex.ExponentialBounds
import MuonOutlier.QuadraticSmallBallCorrection
import MuonOutlier.QuadraticSmallBallTilt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

/-! Matrix invariants used in the determinant correction of Appendix C. -/
namespace MuonOutlier.QuadraticSmallBall
open Real Matrix MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius BigOperators
noncomputable section
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Hadamard's upper bound for the determinant of a positive definite
matrix, by Jensen's inequality for its squared eigenvector coefficients. -/
theorem posDef_det_le_diag {n : ℕ} (T : Mat n) (hT : T.PosDef) :
    T.det ≤ ∏ i, T i i := by
  let U := hT.isHermitian.eigenvectorUnitary
  let ev := hT.isHermitian.eigenvalues
  let w := fun i j => ((U : Mat n) i j)^2
  have he i : 0 < ev i := hT.eigenvalues_pos i
  have hw i j : 0 ≤ w i j := sq_nonneg _
  have hst : (star U : Mat n) = (U : Mat n).transpose := by
    change (star (U : Mat n)) = _
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hrow (i : Fin n) : ∑ j, w i j = 1 := by
    have h := congrArg (fun M : Mat n => M i i) (Unitary.coe_mul_star_self U)
    have hst' : ((↑(star U)) : Mat n) = (U : Mat n).transpose := hst
    simpa only [Matrix.mul_apply, Matrix.one_apply_eq, hst', Matrix.transpose_apply, w, pow_two] using h
  have hcol (j : Fin n) : ∑ i, w i j = 1 := by
    have h := congrArg (fun M : Mat n => M j j) (Unitary.coe_star_mul_self U)
    simpa only [Matrix.mul_apply, Matrix.one_apply_eq, hst, Matrix.transpose_apply, w, pow_two] using h
  have hd i : T i i = ∑ j, w i j * ev j := by
    have h := congrArg (fun M : Mat n => M i i) hT.isHermitian.spectral_theorem
    change T i i = (((U : Mat n)*Matrix.diagonal ev)*(star U : Mat n)) i i at h
    rw [hst, Matrix.mul_apply] at h
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro j _
    unfold w
    ring
  have hl i : ∑ j, w i j * log (ev j) ≤ log (T i i) := by
    rw [hd]
    simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (fun j _ => hw i j) (hrow i) (fun j _ => he j)
  have hlogs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [Finset.sum_comm] at hlogs
  simp_rw [← Finset.sum_mul, hcol, one_mul] at hlogs
  apply (Real.log_le_log_iff hT.det_pos (Finset.prod_pos (fun i _ => hT.diag_pos))).mp
  rw [show T.det = ∏ i, ev i from hT.isHermitian.det_eq_prod_eigenvalues, Real.log_prod (fun i _ => (he i).ne'),
    Real.log_prod (fun i _ => (hT.diag_pos (i := i)).ne')]
  exact hlogs

theorem conjugate_trace {n : ℕ} (U : unitary (Mat n)) (A : Mat n) :
    (Unitary.conjStarAlgAut ℝ (Mat n) U A).trace = A.trace := by
  change ((U : Mat n)*A*(star U : Mat n)).trace = _
  rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]

theorem conjugate_det {n : ℕ} (U : unitary (Mat n)) (A : Mat n) :
    (Unitary.conjStarAlgAut ℝ (Mat n) U A).det = A.det := by
  change ((U : Mat n)*A*(star U : Mat n)).det = _
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    show (U : Mat n) * star (U : Mat n) = 1 from Unitary.coe_mul_star_self U, Matrix.det_one, one_mul]

private theorem norm_trace_sq {n : ℕ} (A : Mat n) (hA : A.IsHermitian) :
    ‖A‖ = sqrt ((A*A).trace) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : A j i = A i j := by simpa using congrFun (congrFun hA.eq i) j
  rw [h,sq]

theorem conjugate_frobenius {n : ℕ} (U : unitary (Mat n)) (A : Mat n) (hA : A.IsHermitian) :
    ‖Unitary.conjStarAlgAut ℝ (Mat n) U A‖ = ‖A‖ := by
  let e := Unitary.conjStarAlgAut ℝ (Mat n) U
  have hs : (e A).IsHermitian := by
    change star (e A) = e A
    rw [← map_star, show star A = A from hA.eq]
  change ‖e A‖ = _
  rw [norm_trace_sq _ hs, norm_trace_sq _ hA, ← map_mul]
  exact congrArg sqrt (conjugate_trace U (A*A))

theorem diagonal_length_le_norm {n : ℕ} (A : Mat n) :
    length (fun i => A i i) ≤ ‖A‖ := by
  rw [length_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  apply sqrt_le_sqrt
  exact Finset.sum_le_sum (fun i _ => Finset.single_le_sum (fun j _ => sq_nonneg (A i j))
    (Finset.mem_univ i))

/-- Determinant-weighted probability comparison, from the selected tilt
and the target diagonal in the eigenbasis of the halfspace test. -/
theorem negative_test_lower {m : ℕ} (a y : Fin (m+1) → ℝ)
    (hy : ∀ i, 0 < y i) (hcenter : ∑ i, a i*y i = 0) (hs : ∑ i, a i < 0)
    (hy_sum : ∑ i, y i = (m+1:ℕ)) {D F : ℝ}
    (hD' : D ≤ ∏ i, y i) (hF : length (fun i => y i-1) ≤ F) :
    sqrt D / (200000*(1+F)) ≤ (white (Fin (m+1))).real {g | 0 ≤ halfQuad a g} := by
  obtain ⟨t,x,_,hx,_,hsx,hsv,hP⟩ := tilted_halfspace_exists a y hy hcenter hs hy_sum
  let X := sqrt (∏ i, x i)
  let V := sqrt (∏ i, y i/x i)
  let A := length (fun i => x i-1)
  have hX : 0 < X := sqrt_pos.mpr (Finset.prod_pos (fun i _ => hx i))
  have hF0 : 0 ≤ F := (norm_nonneg _).trans hF
  have hA : 0 ≤ A := norm_nonneg _
  have hv := relative_correction x y hx hy (by simpa using hsx) (by simpa using hy_sum) (by simpa using hsv)
  change V ≤ 1 ∧ V*A ≤ 3+7*length (fun i => y i-1) at hv
  have hV : V*(1+51*A) ≤ 357*(1+F) := by linarith [hv.1,hv.2]
  have hSD : sqrt D ≤ X*V := by
    apply (sqrt_le_sqrt hD').trans (le_of_eq _)
    dsimp [X,V]
    rw [Finset.prod_div_distrib, Real.sqrt_div (Finset.prod_pos (fun i _ => hy i)).le, mul_div_cancel₀]
    exact hX.ne'
  have hexp : 1/3 ≤ exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (exp_pos _) Real.exp_one_lt_three.le
  have hf : 0 < 200000*(1+F) := by positivity
  have hden : 0 < 1+51*A := by positivity
  rw [← length_eq] at hP
  change X * exp (-1) * (0.014/(1+51*A)) ≤ _ at hP
  apply le_trans _ hP
  rw [div_le_iff₀ hf]
  calc
    sqrt D ≤ X*V := hSD
    _ ≤ X * (357*(1+F)/(1+51*A)) := mul_le_mul_of_nonneg_left ((le_div_iff₀ hden).mpr hV) hX.le
    _ ≤ _ := by
      field_simp [hden.ne']
      nlinarith [mul_nonneg (mul_nonneg hX.le (show 0 ≤ 1+F by linarith))
        (show 0 ≤ 2800*exp (-1)-357 by linarith)]

/-- Simultaneously transport the original Gaussian test, the zero weighted
trace, and the determinant bound into the eigenbasis of the test matrix. -/
theorem spectral_test_data {m : ℕ} (H T : Mat (m+1)) (hH : H.IsHermitian) (hT : T.PosDef)
    (htr : T.trace=(m+1:ℕ)) (hcenter : (H*T).trace=0) :
    ∃ U : unitary (Mat (m+1)), let V := Unitary.conjStarAlgAut ℝ (Mat (m+1)) (star U) T
      let y := fun i => V i i
      V.PosDef ∧ (∑ i, y i = (m+1:ℕ)) ∧ (∑ i, hH.eigenvalues i*y i = 0) ∧ T.det ≤ (∏ i, y i) ∧
        (white (Fin (m+1))).real {g | 0 ≤ halfQuad hH.eigenvalues g} =
        (stdGaussian (EuclideanSpace ℝ (Fin (m+1)))).real {g | 0 ≤ dotProduct g.ofLp (H.mulVec g.ofLp)} := by
  classical
  let a := hH.eigenvalues
  let U := hH.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Mat (m+1)) (star U)
  let V := e T
  let y := fun i => V i i
  have hpd : V.PosDef := by
    change (star (U : Mat (m+1)) * T * (U : Mat (m+1))).PosDef
    exact Matrix.IsUnit.posDef_star_left_conjugate_iff (U := (U : Mat (m+1))) Unitary.isUnit_coe |>.mpr hT
  have hty : ∑ i, y i = (m+1:ℕ) := (conjugate_trace (star U) T).trans htr
  have hdiag : e H = Matrix.diagonal a := hH.conjStarAlgAut_star_eigenvectorUnitary
  have hprod : ((Matrix.diagonal a)*V).trace = 0 := by
    rw [← hdiag, show V = e T from rfl, ← map_mul]
    exact (conjugate_trace (star U) (H*T)).trans hcenter
  have hc : ∑ i, a i*y i = 0 := by
    simpa [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, y] using hprod
  have hD : T.det ≤ ∏ i, y i := (conjugate_det (star U) T).symm.le.trans (posDef_det_le_diag V hpd)
  refine ⟨U,hpd,hty,hc,hD,?_⟩
  have hS : MeasurableSet {g : EuclideanSpace ℝ (Fin (m+1)) | 0 ≤ dotProduct g.ofLp (H.mulVec g.ofLp)} := by
    apply measurableSet_le measurable_const
    unfold dotProduct Matrix.mulVec
    fun_prop
  rw [measureReal_def, measureReal_def, stdGaussian_eq_map_pi_orthonormalBasis hH.eigenvectorBasis,
    Measure.map_apply (by fun_prop) hS]
  congr 2
  ext x
  have he := QuadraticSign.gaussian_eigenbasis_quadratic H hH x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  dsimp only at he
  rw [he]
  have hq : halfQuad a x = (∑ i, a i*(x i)^2)/2 := by
    unfold halfQuad
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hq]
  dsimp [a]
  constructor <;> intro h <;> linarith

/-- Every symmetric test centered at a positive definite, trace-normalized
target has the quantitative Gaussian halfspace mass needed by C.1. -/
theorem centered_gaussian_test {m : ℕ} (H T : Mat (m+1)) (hH : H.IsHermitian)
    (hT : T.PosDef) (htr : T.trace = (m+1:ℕ)) (hcenter : (H*T).trace = 0) :
    sqrt T.det / (200000 * (1+‖T-1‖)) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin (m+1)))).real {g | 0 ≤ dotProduct g.ofLp (H.mulVec g.ofLp)} := by
  classical
  let F := ‖T-1‖
  have hF0 : 0 ≤ F := norm_nonneg _
  let a := hH.eigenvalues
  by_cases ht : 0 ≤ H.trace
  · have hs := QuadraticSign.gaussian_matrix_sign H hH ht
    have hsr := ENNReal.toReal_mono (measure_ne_top _ _) hs
    rw [ENNReal.toReal_ofReal (by norm_num)] at hsr
    apply le_trans _ hsr
    have hD := posDef_det_le_diag T hT
    have hmean := (weighted_deviation (fun i => T i i) (fun _ => hT.diag_pos) (by simpa [Matrix.trace, Matrix.diag] using htr)).1
    have hd := (sqrt_le_sqrt hD).trans hmean
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [norm_nonneg (T-1)]
  · obtain ⟨U,hpd,hty,hc,hD,hprob⟩ := spectral_test_data H T hH hT htr hcenter
    let e := Unitary.conjStarAlgAut ℝ (Mat (m+1)) (star U)
    let V := e T
    let y := fun i => V i i
    have hf : length (fun i => y i-1) ≤ ‖T-1‖ := by
      have heq (i) : y i-1 = (V-1) i i := by simp [y]
      simp_rw [heq]
      apply (diagonal_length_le_norm (V-1)).trans (le_of_eq _)
      have hsub : e (T-1) = V-1 := by rw [map_sub,map_one]
      rw [← hsub]
      exact conjugate_frobenius (star U) (T-1) (hT.isHermitian.sub Matrix.isHermitian_one)
    exact (negative_test_lower a y (fun _ => hpd.diag_pos) hc
      (show ∑ i, a i < 0 from hH.trace_eq_sum_eigenvalues ▸ lt_of_not_ge ht) hty hD hf).trans_eq hprob

end
end MuonOutlier.QuadraticSmallBall

