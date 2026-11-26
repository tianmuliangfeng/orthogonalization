import MuonOutlier.QuadraticSmallBallMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The spectral operator norm and its action on test-basis diagonal entries. -/
namespace MuonOutlier.UniformSlab
open MeasureTheory ProbabilityTheory Real Matrix QuadraticSmallBall WithLp
open scoped Matrix.Norms.L2Operator
noncomputable section

def operatorNorm {n : ℕ} (T : Mat n) : ℝ := ‖T‖

theorem diagonal_le_op {n : ℕ} (T : Mat n) (i : Fin n) : T i i ≤ operatorNorm T := by
  let x : EuclideanSpace ℝ (Fin n) := PiLp.single 2 i 1
  have hh := T.l2_opNorm_mulVec x
  have hc := PiLp.norm_apply_le (p:=2) ((EuclideanSpace.equiv (Fin n) ℝ).symm (T *ᵥ x)) i
  have he : (T *ᵥ x) i = T i i := by
    change (T *ᵥ Pi.single i 1) i = _
    rw [Matrix.mulVec_single_one]
    rfl
  have hx : ‖x‖ = 1 := by simp [x,PiLp.norm_single]
  rw [hx,mul_one] at hh
  change ‖(T *ᵥ x) i‖ ≤ _ at hc
  rw [he,Real.norm_eq_abs] at hc
  exact (le_abs_self _).trans (hc.trans hh)

theorem conjugate_op {n : ℕ} (U : unitary (Mat n)) (T : Mat n) :
    operatorNorm (Unitary.conjStarAlgAut ℝ (Mat n) U T) = operatorNorm T := by
  simp only [operatorNorm,Unitary.conjStarAlgAut_apply,← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

theorem op_largest_eigenvalue {n : ℕ} [NeZero n] (T : Mat n) (ht : T.PosDef) :
    IsGreatest (Set.range ht.isHermitian.eigenvalues) (operatorNorm T) := by
  let v := ht.isHermitian.eigenvalues
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  have hp j : 0 < v j := ht.eigenvalues_pos j
  have hv : ‖v‖ = v i := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (hp i).le).mpr
      intro j
      rw [Real.norm_eq_abs,abs_of_pos (hp j)]
      exact hm j (Finset.mem_univ j)
    · have hh := norm_le_pi_norm v i
      simpa [Real.norm_eq_abs,abs_of_pos (hp i)] using hh
  have hd := conjugate_op (star ht.isHermitian.eigenvectorUnitary) T
  rw [ht.isHermitian.conjStarAlgAut_star_eigenvectorUnitary] at hd
  change ‖diagonal v‖ = _ at hd
  rw [l2_opNorm_diagonal,hv] at hd
  rw [← hd]
  exact ⟨⟨i,rfl⟩,fun _ ⟨j,hj⟩ => hj ▸ hm j (Finset.mem_univ j)⟩

theorem op_one_of_trace {m : ℕ} (T : Mat (m+1)) (ht : T.trace=(m+1:ℕ)) :
    1 ≤ operatorNorm T := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => diagonal_le_op T i)
  change T.trace ≤ _ at h
  rw [ht,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  by_contra! hh
  have hx : (0:ℝ) < (m+1:ℕ) := by positivity
  linarith [mul_pos hx (sub_pos.mpr hh)]

end
end MuonOutlier.UniformSlab
