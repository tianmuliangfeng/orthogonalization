import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! Finite matrix identities in the interpretation of the one-step gain (§5). -/
namespace MuonOutlier.BlockNormIdentity
open Matrix Real
open scoped Matrix.Norms.Frobenius BigOperators
noncomputable section

/-- The sum of N rectangular outer products factors through an N-dimensional space. -/
theorem rank_sum_outer {p n N : ℕ} (u : Fin N→Fin p→ℝ) (v : Fin N→Fin n→ℝ) :
    (∑ j, Matrix.vecMulVec (u j) (v j)).rank ≤ N := by
  let U : Matrix (Fin p) (Fin N) ℝ := fun i j => u j i
  let V : Matrix (Fin N) (Fin n) ℝ := v
  have hid : ∑ j, Matrix.vecMulVec (u j) (v j) = U*V := by
    ext i k
    rw [Matrix.mul_apply]
    simp [Matrix.sum_apply,Matrix.vecMulVec_apply,U,V]
  rw [hid]
  exact (Matrix.rank_mul_le_left _ _).trans (U.rank_le_card_width.trans (Fintype.card_fin N).le)

/-- The actual matrix Frobenius norm squared is the trace of its Gram matrix. -/
theorem frobenius_sq {α β : Type*} [Fintype α] [Fintype β] (G : Matrix α β ℝ) :
    ‖G‖^2=(G.transpose*G).trace := by
  classical
  rw [Matrix.frobenius_norm_def,←sqrt_eq_rpow,sq_sqrt (by positivity)]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Matrix.transpose_apply,←sq]
  rw [Finset.sum_comm]

/-- The right singular basis is given by V and σ is constant in each fiber.
The nuclear norm is the sum τ of the actual singular values, with their
multiplicities.  Both identities apply to rectangular G in any right basis. -/
theorem block_shares {J α : Type*} [Fintype J] [Nonempty J] [DecidableEq J] [Fintype α]
    {I : J→Type*} [∀ j,Fintype (I j)] [∀ j,Nonempty (I j)] [∀ j,DecidableEq (I j)]
    (G : Matrix α (Σ j,I j) ℝ) (σ : J→ℝ) (hσ : ∀ j,0<σ j)
    (V : unitary (Matrix (Σ j,I j) (Σ j,I j) ℝ))
    (hGram : G.transpose*G = (V : Matrix _ _ ℝ) *
      Matrix.diagonal (fun i : Σ j,I j => σ i.1 ^ 2) * (star V : Matrix _ _ ℝ)) :
    let k := fun j=>(Fintype.card (I j):ℝ)
    let N := (Fintype.card (Σ j,I j):ℝ)
    let τ := ∑ i : Σ j,I j,σ i.1
    let s := fun j=>k j*σ j/τ
    let θ := fun j=>k j/N
    (∑ j,s j^2/θ j)=N*(∑ j,k j*σ j^2)/τ^2 ∧
      (∑ j,s j^2/θ j)=N*‖G‖^2/τ^2 := by
  classical
  let k (j:J) := (Fintype.card (I j):ℝ)
  let N := (Fintype.card (Σ j,I j):ℝ)
  let τ := ∑ i : Σ j,I j,σ i.1
  let j₀ : J := Classical.choice inferInstance
  have : Nonempty (Σ j,I j) := ⟨⟨j₀,Classical.choice inferInstance⟩⟩
  have hk j : 0<k j := Nat.cast_pos.mpr Fintype.card_pos
  have hN : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have hτ : 0<τ := Finset.sum_pos (fun i _=>hσ i.1) Finset.univ_nonempty
  have hF : ‖G‖^2=∑ j,k j*σ j^2 := by
    rw [frobenius_sq,hGram,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul,
      Matrix.trace_diagonal,Fintype.sum_sigma]
    simp [k,nsmul_eq_mul]
  have h (j:J) : (k j*σ j/τ)^2/(k j/N) = (N*(k j*σ j^2))/τ^2 := by
    field_simp [(hk j).ne',hN.ne',hτ.ne']
  dsimp only
  change (∑ j,(k j*σ j/τ)^2/(k j/N)) = N*(∑ j,k j*σ j^2)/τ^2 ∧
    (∑ j,(k j*σ j/τ)^2/(k j/N)) = N*‖G‖^2/τ^2
  simp_rw [h,←Finset.sum_div,←Finset.mul_sum,hF]
  trivial

end
end MuonOutlier.BlockNormIdentity
