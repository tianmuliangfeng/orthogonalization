import MuonOutlier.UniformSlabLaw
import MuonOutlier.UniformSlabConstants
import MuonOutlier.QuadraticSmallBallMatrix
import MuonOutlier.QuadraticSmallBallTilt

namespace MuonOutlier.UniformSlab
open MeasureTheory ProbabilityTheory Set Real QuadraticSmallBall
open scoped BigOperators
noncomputable section

def upper (N M : ℝ) := min (500*N) (800*sqrt (N*M))

theorem negative_uniform_test {m : ℕ} (hm : 1 ≤ m) (a y : Fin (m+1) → ℝ)
    (hy : ∀ i, 0 < y i) (hc : ∑ i, a i*y i = 0) (hs : ∑ i, a i < 0)
    (hy_sum : ∑ i, y i = (m+1:ℕ)) {D M : ℝ} (hD : D ≤ ∏ i, y i)
    (hM : 1 ≤ M) (hyM : ∀ i, y i ≤ M) :
    sqrt D / upper (m+1:ℕ) M ≤ (white (Fin (m+1))).real {g | 0 ≤ halfQuad a g} := by
  obtain ⟨t,x,ht,hx,hform,hsx,hsv,_⟩ := tilted_halfspace_exists a y hy hc hs hy_sum
  let N : ℝ := (m+1:ℕ)
  have hN : 2 ≤ N := by dsimp only [N]; exact_mod_cast (show 2 ≤ m+1 by omega)
  have hrel (i) : t*a i*x i = x i-1 := by
    have h := hx i
    rw [hform] at h ⊢
    have hd := inv_pos.mp h
    field_simp [hd.ne']
    ring
  have hsum : ∑ i, (x i-1) = 0 := by simp [Finset.sum_sub_distrib,hsx]
  have hne : ∃ i, x i-1 ≠ 0 := by
    by_contra! hz
    have hall (i) : a i = 0 := by
      have he := hrel i
      rw [hz] at he
      rcases mul_eq_zero.mp he with h | h
      · exact (mul_eq_zero.mp h).resolve_left ht.ne'
      · exact False.elim ((hx i).ne' h)
    simp [hall] at hs
  obtain ⟨j,_,hmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  let L := x j
  have hLN : L ≤ N := (Finset.single_le_sum (s:=Finset.univ) (fun i _ => (hx i).le)
    (Finset.mem_univ j)).trans_eq hsx
  have hL : 1 ≤ L := by
    have h := Finset.sum_le_sum (s:=Finset.univ) hmax
    rw [hsx,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    change N ≤ N*L at h
    by_contra! hh
    linarith [mul_pos (by linarith : 0 < N) (sub_pos.mpr hh)]
  have hb (i) : -1 ≤ x i-1 ∧ x i-1 ≤ L-1 := ⟨by linarith [hx i],sub_le_sub_right (hmax i (Finset.mem_univ i)) _⟩
  let δ := 1/(60*(1+(π/2)/area*sqrt (L*(N+2))))
  have ha : 0 ≤ area := by linarith [area_lower]
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hsl := uniform_slab (fun i => x i-1) hne hsum hL hb
  have hP := tilted_slab_mass a x t ht hx hrel δ hδ hsl
  let X := sqrt (∏ i, x i)
  let v := fun i => y i/x i
  let V := sqrt (∏ i, v i)
  have hX : 0 < X := sqrt_pos.mpr (Finset.prod_pos (fun i _ => hx i))
  have hv (i) : 0 < v i := div_pos (hy i) (hx i)
  have hV0 : 0 ≤ V := sqrt_nonneg _
  have hV1 := (weighted_deviation v hv (by simpa using hsv)).1
  have hVs : V^2 = ∏ i, v i := Real.sq_sqrt (Finset.prod_nonneg (fun i _ => (hv i).le))
  have hVL : V^2*L ≤ exp 1*M := by
    rw [hVs]
    have h := trace_product v hv (by simpa using hsv) j
    have he : exp 1*v j*L = exp 1*y j := by dsimp [v,L]; field_simp [(hx j).ne']
    exact ((mul_le_mul_of_nonneg_right h (hx j).le).trans_eq he).trans
      (mul_le_mul_of_nonneg_left (hyM _) (exp_pos _).le)
  have hSD : sqrt D ≤ X*V := by
    apply (sqrt_le_sqrt hD).trans (le_of_eq _)
    dsimp [X,V,v]
    rw [Finset.prod_div_distrib,Real.sqrt_div (Finset.prod_pos (fun i _ => hy i)).le,mul_div_cancel₀]
    exact hX.ne'
  let W := 60*(1+(π/2)/area*sqrt (L*(N+2)))
  have hW : 0 < W := by unfold W; positivity
  have hC := uniform_constants hN hM hL hLN hV0 hV1 hVL
  have hbound : exp 1*V*W ≤ upper N M := by
    apply (le_min hC.1 hC.2).trans_eq' (by unfold W; ring)
  have hU : 0 < upper N M := lt_min (by positivity) (by have := sqrt_pos.mpr (mul_pos (by linarith : 0<N) (by linarith : 0<M)); linarith)
  apply le_trans _ hP
  change sqrt D / upper N M ≤ X*exp (-1)*(1/W)
  apply (div_le_iff₀ hU).mpr
  calc
    sqrt D ≤ X*V := hSD
    _ = (X*exp (-1)*(1/W))*(exp 1*V*W) := by rw [Real.exp_neg]; field_simp [hW.ne', (exp_pos 1).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

end
end MuonOutlier.UniformSlab
