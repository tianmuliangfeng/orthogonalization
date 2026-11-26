import MuonOutlier.SphereCap
import MuonOutlier.DiagonalMoments
import Mathlib.Analysis.Matrix.PosDef

/-! Transport of the density moment problem to orthonormal coordinates. -/
namespace MuonOutlier.SphereRotation
open SphereGain Moments MeasureTheory
open scoped ENNReal NNReal BigOperators Matrix
noncomputable section
variable {n : ℕ}

def homeo (e : Ortho n) : Direction n ≃ₜ Direction n where
  toFun := rotate e
  invFun := rotate e.symm
  left_inv z := Subtype.ext (e.symm_apply_apply z.val)
  right_inv z := Subtype.ext (e.apply_symm_apply z.val)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem rotation_preserves (e : Ortho n) :
    MeasurePreserving (homeo e) (uniformSphere n) (uniformSphere n) :=
  ⟨(homeo e).continuous.measurable, uniformSphere_map_rotate e⟩

abbrev coords (n : ℕ) (z : Direction n) (i : Fin n) := coord i z

/-- Orthogonally changing basis transports a feasible density without
changing its cap. U stores the coefficients of the change in the fixed basis. -/
theorem feasible_rotate [NeZero n] (e : Ortho n) (U C : Matrix (Fin n) (Fin n) ℝ)
    (hU : ∀ z i, coord i (homeo e z) = ∑ k, U i k * coord k z)
    (K : ℝ≥0) (f : Direction n → ℝ)
    (hf : Feasible (uniformSphere n) (coords n) C K f) :
    Feasible (uniformSphere n) (coords n) (U * C * U.transpose) K (f ∘ (homeo e).symm) := by
  let μ := uniformSphere n
  let g := f ∘ (homeo e).symm
  have hp := rotation_preserves e
  have hp' : MeasurePreserving (homeo e).symm μ μ := rotation_preserves e.symm
  obtain ⟨hfi, hfK, hmass, hm⟩ := hf
  have hgi : Integrable g μ := hp'.integrable_comp_of_integrable hfi
  have hgK : ∀ᵐ z ∂μ, 0 ≤ g z ∧ g z ≤ K := hp'.quasiMeasurePreserving.ae hfK
  refine ⟨hgi, hgK, ?_, ?_⟩
  · exact (hp'.integral_comp (homeo e).symm.measurableEmbedding f).trans hmass
  intro i j
  have hprod : Integrable (fun z => coord i z * coord j z) μ :=
    ((coord_continuous i).mul (coord_continuous j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgB : ∀ᵐ z ∂μ, ‖g z‖ ≤ (K : ℝ) :=
    hgK.mono (fun z hz => by simpa [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2)
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using hprod.bdd_mul hgi.aestronglyMeasurable hgB
  · have expand (z : Direction n) :
        g (homeo e z) * coord i (homeo e z) * coord j (homeo e z) =
          ∑ l, ∑ k, (U i k * U j l) * (f z * coord k z * coord l z) := by
      simp only [g, Function.comp_apply, Homeomorph.symm_apply_apply, hU,
        Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      ring
    change (∫ z, g z * coord i z * coord j z ∂μ) = _
    rw [← hp.integral_comp (homeo e).measurableEmbedding
      (fun z => g z * coord i z * coord j z)]
    simp_rw [expand]
    have hint k l : Integrable (fun z => (U i k * U j l) * (f z * coord k z * coord l z)) μ :=
      (hm k l).1.const_mul _
    rw [integral_finsetSum _ (fun l _ => integrable_finsetSum _ (fun k _ => hint k l))]
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [integral_finsetSum _ (fun k _ => hint k l), Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul]
    change _ * (∫ z, f z * coords n z k * coords n z l ∂uniformSphere n) = _
    rw [(hm k l).2, Matrix.transpose_apply]
    ring

/-- Pushing each feasible witness gives the comparison in the direction
needed to transport a lower bound from the diagonal moment matrix. -/
theorem cap_rotate_le [NeZero n] (e : Ortho n) (U C : Matrix (Fin n) (Fin n) ℝ)
    (hU : ∀ z i, coord i (homeo e z) = ∑ k, U i k * coord k z) :
    cap (uniformSphere n) (coords n) (U*C*U.transpose) ≤ cap (uniformSphere n) (coords n) C := by
  apply le_sInf
  rintro k ⟨K, f, rfl, hf⟩
  apply sInf_le
  exact ⟨K, _, rfl, feasible_rotate e U C hU K f hf⟩

/-- Exact invariance of the cap on passage to the orthonormal eigenbasis of
any real symmetric target. Both directions transport the density. -/
theorem cap_eigenbasis_eq [NeZero n] (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsHermitian) :
    cap (uniformSphere n) (coords n) (Matrix.diagonal hC.eigenvalues) =
      cap (uniformSphere n) (coords n) C := by
  let b := hC.eigenvectorBasis
  let V : Matrix (Fin n) (Fin n) ℝ := hC.eigenvectorUnitary
  have hd : V.transpose * C * V = Matrix.diagonal hC.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, V] using hC.conjStarAlgAut_star_eigenvectorUnitary
  have hback : V * Matrix.diagonal hC.eigenvalues * V.transpose = C := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, V] using hC.spectral_theorem.symm
  apply le_antisymm
  · have hh := cap_rotate_le b.repr V.transpose C (by
      intro z i
      change b.repr z.val i = _
      rw [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply]
      simp [b, V, coord, Matrix.transpose_apply, mul_comm])
    simpa [hd] using hh
  · have hh := cap_rotate_le b.repr.symm V (Matrix.diagonal hC.eigenvalues) (by
      intro z i
      change (b.repr.symm z.val) i = _
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) => EuclideanSpace.projₗ i v)
        (b.sum_repr_symm z.val).symm
      simpa [b, V, coord, mul_comm] using h)
    rwa [hback] at hh

/-- The determinant lower bound of Theorem B.2 on the canonical uniform sphere,
for every positive definite real matrix in arbitrary input coordinates. -/
theorem uniform_posDef_det_lower (m : ℕ) (C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hC : C.PosDef) :
    ENNReal.ofReal (1 / Real.sqrt (((((m+1 : ℕ):ℝ) • C)).det)) ≤
      cap (uniformSphere (m+1)) (coords (m+1)) C := by
  let t := fun i => ((m+1 : ℕ):ℝ) * hC.isHermitian.eigenvalues i
  have hpos : ∀ i, 0 < t i := fun i => mul_pos (by positivity) (hC.eigenvalues_pos i)
  have hn : ((m+1 : ℕ):ℝ) ≠ 0 := by positivity
  have h := DiagonalMoments.uniform_determinant_lower m t hpos
    (Matrix.diagonal hC.isHermitian.eigenvalues) (by
      intro i
      rw [Matrix.diagonal_apply_eq, eq_div_iff hn]
      exact mul_comm _ _)
  have hdet : ((((m+1 : ℕ):ℝ) • C)).det = ∏ i, t i := by
    simp [t, hC.isHermitian.det_eq_prod_eigenvalues, Finset.prod_mul_distrib]
  rw [hdet, ← cap_eigenbasis_eq C hC.isHermitian]
  exact h

/-- A zero eigenvalue forces an infinite cap in every orthonormal coordinate
system, including for singular positive semidefinite targets in B.2. -/
theorem uniform_cap_top_of_zero_eigenvalue [NeZero n] (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.IsHermitian) (i : Fin n) (hi : hC.eigenvalues i = 0) :
    cap (uniformSphere n) (coords n) C = ⊤ := by
  rw [← cap_eigenbasis_eq C hC]
  exact SphereCap.uniformSphere_cap_of_zero_diagonal _ i (by simp [hi])

end
end MuonOutlier.SphereRotation
