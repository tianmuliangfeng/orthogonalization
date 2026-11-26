import MuonOutlier.DeterminantUpperCap
import MuonOutlier.QuadraticSignSphere
import Mathlib.Analysis.Matrix.Normed

/-! Transport of the upper estimate to the original coordinates and
its logarithmic corollary. All matrix norms here are Frobenius norms. -/
namespace MuonOutlier.DeterminantUpper
open MeasureTheory SphereGain
open scoped Matrix.Norms.Frobenius ENNReal NNReal BigOperators
noncomputable section

variable {m : ℕ}

private theorem frobenius_eq_trace_sqrt (H : Mat m) (hH : H.IsSymm) :
    ‖H‖ = Real.sqrt ((H*H).trace) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by rw [hH.apply i j]; ring))

/-- The Euclidean norm of the eigenvalue deviations is exactly the
Frobenius norm of nC−I, in the original coordinates. -/
theorem frobenius_eigen_deviation (C : Mat m) (hC : C.IsHermitian) :
    Real.sqrt (∑ i, (((m+1 : ℕ):ℝ)*hC.eigenvalues i-1)^2) = ‖((m+1 : ℕ):ℝ) • C - 1‖ := by
  let N := ((m+1 : ℕ):ℝ)
  let U := hC.eigenvectorUnitary
  let g := Unitary.conjStarAlgAut ℝ (Mat m) U
  let H : Mat m := N • C - 1
  let W : Mat m := Matrix.diagonal (fun i => N*hC.eigenvalues i-1)
  have hC' : C.IsSymm := by simpa [Matrix.IsHermitian, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm] using hC
  have hsH : H.IsSymm := (hC'.smul N).sub Matrix.isSymm_one
  have he : g (Matrix.diagonal hC.eigenvalues) = C := by
    simpa [g,U] using hC.spectral_theorem.symm
  have heW : W = N • Matrix.diagonal hC.eigenvalues - 1 := by
    ext i j
    by_cases h : i=j
    · subst j; simp [W]
    · simp [W, Matrix.one_apply_ne h,h]
  have hW : g W = H := by rw [heW,map_sub,map_smul,map_one,he]
  have ht (M : Mat m) : (g M).trace = M.trace := by
    change ((U : Mat m)*M*(star U : Mat m)).trace = _
    rw [Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul]
  change _ = ‖H‖
  rw [frobenius_eq_trace_sqrt H hsH, ← hW, ← map_mul, ht]
  congr 1
  simp [W, N, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, sq]

/-- B.2's explicit upper estimate, for the canonical Haar sphere and an
arbitrary positive definite trace-one matrix. -/
theorem posDef_upper (C : Mat m) (hC : C.PosDef) (htr : C.trace=1) :
    Moments.cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C ≤
      ENNReal.ofReal (120/Real.sqrt ((((m+1 : ℕ):ℝ) • C).det) *
        (1 + Real.sqrt 240 * ‖((m+1 : ℕ):ℝ) • C - 1‖ /
          Real.sqrt (((m+1 : ℕ):ℝ)*(((m+1 : ℕ):ℝ)+2)))^((((m+1 : ℕ):ℝ)/2))) := by
  let N := ((m+1 : ℕ):ℝ)
  let t := fun i => N*hC.isHermitian.eigenvalues i
  have hN : N ≠ 0 := by unfold N; positivity
  have ht (i) : 0 < t i := mul_pos (by unfold N; positivity) (hC.eigenvalues_pos i)
  have hsum : ∑ i, t i = (m+1 : ℕ) := by
    change (∑ i, N * _) = _
    have htrace : C.trace = ∑ i, hC.isHermitian.eigenvalues i := by
      simpa using hC.isHermitian.trace_eq_sum_eigenvalues
    rw [← Finset.mul_sum, ← htrace, htr, mul_one]
  have hdet : ((N • C).det) = ∏ i, t i := by
    simp [t, hC.isHermitian.det_eq_prod_eigenvalues, Finset.prod_mul_distrib]
  have hal : allowance t = Real.sqrt 240 * ‖N • C - 1‖ / Real.sqrt (N*(N+2)) := by
    unfold allowance
    rw [← frobenius_eigen_deviation C hC.isHermitian]
  have h := diagonal_cap_of_sign t ht hsum (fun J hJ hj =>
    QuadraticSign.sphere_matrix_sign J
      (by simpa [Matrix.IsHermitian, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm] using hJ)
      (le_of_eq hj.symm))
  have htdiv (i) : t i / ((m+1 : ℕ):ℝ) = hC.isHermitian.eigenvalues i := by
    change N*_ / N = _
    field_simp
  simp_rw [htdiv] at h
  rw [hal, ← hdet] at h
  rw [← SphereRotation.cap_eigenbasis_eq C hC.isHermitian]
  exact h


/-- The explicit logarithmic error bound of B.2. Since the positive
definite cap is finite, its real value represents the paper's K(C). -/
theorem posDef_log_bounds (C : Mat m) (hC : C.PosDef) (htr : C.trace=1) :
    let N := ((m+1 : ℕ):ℝ)
    let K := (Moments.cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C).toReal
    0 ≤ Real.log K + (1/2)*Real.log ((N • C).det) ∧
      Real.log K + (1/2)*Real.log ((N • C).det) ≤
        Real.log 120 + Real.sqrt 60 * ‖N • C - 1‖ := by
  dsimp only
  let N := ((m+1 : ℕ):ℝ)
  let F := ‖N • C - 1‖
  let D := (N • C).det
  let K := Moments.cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C
  let d := Real.sqrt 240 * F / Real.sqrt (N*(N+2))
  change 0 ≤ Real.log K.toReal + (1/2)*Real.log D ∧
    Real.log K.toReal + (1/2)*Real.log D ≤ Real.log 120 + Real.sqrt 60*F
  have hN : 0 < N := by unfold N; positivity
  have hF : 0 ≤ F := norm_nonneg _
  have hD : 0 < D := by
    change 0 < (N • C).det
    rw [Matrix.det_smul]
    exact mul_pos (pow_pos hN _) hC.det_pos
  have hd : 0 ≤ d := by unfold d; positivity
  have hbase : 0 < 1+d := by linarith
  have hu : K ≤ ENNReal.ofReal (120/Real.sqrt D*(1+d)^(N/2)) := posDef_upper C hC htr
  have hkfin : K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hl := SphereRotation.uniform_posDef_det_lower m C hC
  change ENNReal.ofReal (1/Real.sqrt D) ≤ K at hl
  have hlo := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hkfin).mpr hl
  have hhi := (ENNReal.toReal_le_toReal hkfin ENNReal.ofReal_ne_top).mpr hu
  have hs := Real.sqrt_pos.mpr hD
  have hlo' : 0 < 1/Real.sqrt D := by positivity
  rw [ENNReal.toReal_ofReal hlo'.le] at hlo
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (Real.rpow_nonneg hbase.le _))] at hhi
  have hlow := Real.log_le_log hlo' hlo
  have hhigh := Real.log_le_log (hlo'.trans_le hlo) hhi
  rw [Real.log_div one_ne_zero hs.ne', Real.log_one, Real.log_sqrt hD.le] at hlow
  rw [Real.log_mul (div_pos (by norm_num) hs).ne' (Real.rpow_pos_of_pos hbase _).ne',
    Real.log_div (by norm_num) hs.ne', Real.log_sqrt hD.le,Real.log_rpow hbase] at hhigh
  have hln : Real.log (1+d) ≤ d := by linarith [Real.log_le_sub_one_of_pos hbase]
  have hden : N ≤ Real.sqrt (N*(N+2)) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hdenpos : 0 < Real.sqrt (N*(N+2)) := hN.trans_le hden
  have hr : N / Real.sqrt (N*(N+2)) ≤ 1 := (div_le_one hdenpos).mpr hden
  have hconst : Real.sqrt 240 = 2*Real.sqrt 60 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 240),Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 60),
      Real.sqrt_nonneg 240,Real.sqrt_nonneg 60]
  have herror : N/2*Real.log (1+d) ≤ Real.sqrt 60 * F := calc
    _ ≤ N/2*d := mul_le_mul_of_nonneg_left hln (by positivity)
    _ = (Real.sqrt 60*F)*(N/Real.sqrt (N*(N+2))) := by unfold d; rw [hconst]; ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hr (mul_nonneg (Real.sqrt_nonneg _) hF)
  constructor <;> linarith


/-- Theorem B.2, with its positive definite estimates and both boundary cases. -/
theorem determinant_law (C : Mat m) (hC : C.PosSemidef) (htr : C.trace=1) :
    let N := ((m+1 : ℕ):ℝ)
    let K := Moments.cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C
    let T := N • C
    let F := ‖T - 1‖
    (C.PosDef →
      ENNReal.ofReal (1/Real.sqrt T.det) ≤ K ∧
      K ≤ ENNReal.ofReal (120/Real.sqrt T.det *
        (1+Real.sqrt 240*F/Real.sqrt (N*(N+2)))^(N/2)) ∧
      0 ≤ Real.log K.toReal + (1/2)*Real.log T.det ∧
      Real.log K.toReal + (1/2)*Real.log T.det ≤ Real.log 120 + Real.sqrt 60*F) ∧
    ((∃ i, hC.isHermitian.eigenvalues i=0) → K=⊤) ∧
    (C = N⁻¹ • 1 → K=1) := by
  dsimp only
  refine ⟨fun hpd => ⟨SphereRotation.uniform_posDef_det_lower m C hpd,
    posDef_upper C hpd htr, posDef_log_bounds C hpd htr⟩, ?_, ?_⟩
  · rintro ⟨i,hi⟩
    exact SphereRotation.uniform_cap_top_of_zero_eigenvalue C hC.isHermitian i hi
  · rintro rfl
    exact SphereCap.uniformSphere_flat_cap

end
end MuonOutlier.DeterminantUpper
