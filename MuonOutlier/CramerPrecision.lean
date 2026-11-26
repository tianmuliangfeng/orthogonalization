import MuonOutlier.CramerGaussianMGF
import MuonOutlier.CramerEntropy
import MuonOutlier.QuadraticSmallBallMatrix

/-! Domain and determinant formula for the Gaussian quadratic log MGF. -/
namespace MuonOutlier.Cramer
open Matrix Filter Set Real QuadraticSmallBall
open scoped ENNReal BigOperators
noncomputable section
variable {n:ℕ}

def precision (H : Mat n) := 1-(2:ℝ) • H

theorem rotated_precision (H : Mat n) (hH : H.IsHermitian) :
    Unitary.conjStarAlgAut ℝ (Mat n) (star hH.eigenvectorUnitary) (precision H) =
      diagonal (fun i=>1-2*hH.eigenvalues i) := by
  rw [precision,map_sub,map_one,map_smul,hH.conjStarAlgAut_star_eigenvectorUnitary]
  ext i j
  by_cases h : i=j <;> simp [h]

theorem precision_pos_iff (H : Mat n) (hH : H.IsHermitian) :
    (precision H).PosDef ↔ ∀ i,0<1-2*hH.eigenvalues i := by
  let U := hH.eigenvectorUnitary
  have he := rotated_precision H hH
  change star (U:Mat n)*precision H*(U:Mat n)=_ at he
  rw [←Matrix.posDef_diagonal_iff,← he]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff (U:=(U:Mat n)) Unitary.isUnit_coe).symm

theorem precision_det (H : Mat n) (hH : H.IsHermitian) :
    (precision H).det=∏ i,(1-2*hH.eigenvalues i) := by
  rw [←conjugate_det (star hH.eigenvectorUnitary) (precision H),rotated_precision H hH,det_diagonal]

theorem mgf_ne_top_iff (H : Mat n) (hH : H.IsHermitian) : gaussianMGF H≠⊤ ↔ (precision H).PosDef := by
  rw [precision_pos_iff H hH,gaussianMGF_product H hH]
  constructor
  · intro hf i
    by_contra! h
    apply hf
    classical
    rw [←Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),scalar_infinite h,ENNReal.top_mul]
    exact Finset.prod_ne_zero_iff.mpr fun j _=> scalar_ne_zero _
  · intro hp
    apply ENNReal.prod_ne_top
    intro i _
    rw [scalar_finite (hp i)]
    exact ENNReal.ofReal_ne_top

theorem gaussian_logMGF (H : Mat n) (hH : H.IsHermitian) (hp : (precision H).PosDef) :
    log (gaussianMGF H).toReal= -(log (precision H).det)/2 := by
  have he := (precision_pos_iff H hH).mp hp
  rw [gaussianMGF_product H hH,ENNReal.toReal_prod,precision_det H hH,log_prod (fun i _=>(he i).ne')]
  simp_rw [fun i=>scalar_finite (he i),ENNReal.toReal_ofReal (inv_nonneg.mpr (sqrt_nonneg _))]
  rw [log_prod (fun i _=>(inv_pos.mpr (sqrt_pos.mpr (he i))).ne')]
  simp_rw [log_inv,fun i=>log_sqrt (he i).le]
  simp only [Finset.sum_neg_distrib,←Finset.sum_div,neg_div]

theorem gaussian_test_upper (T H : Mat n) (hT : T.PosDef) (hH : H.IsHermitian)
    (hp : (precision H).PosDef) :
    (H*T).trace-log (gaussianMGF H).toReal ≤ (T.trace-n-log T.det)/2 := by
  let U:=hH.eigenvectorUnitary
  let R:=Unitary.conjStarAlgAut ℝ (Mat n) (star U)
  let V:=R T
  let a:=hH.eigenvalues
  let b:=fun i=>1-2*a i
  let v:=fun i=>V i i
  have hV : V.PosDef := (Matrix.IsUnit.posDef_star_left_conjugate_iff (U:=(U:Mat n)) Unitary.isUnit_coe).mpr hT
  have hv i : 0<v i := hV.diag_pos
  have hb i : 0<b i := (precision_pos_iff H hH).mp hp i
  have htr : ∑ i,v i=T.trace := conjugate_trace (star U) T
  have htest : (H*T).trace=∑ i,a i*v i := by
    rw [←conjugate_trace (star U) (H*T)]
    change (R (H*T)).trace=_
    rw [map_mul,show R H=diagonal a from hH.conjStarAlgAut_star_eigenvectorUnitary]
    simp [trace,diag,Matrix.diagonal_mul,v,V]
  have hdet : T.det≤∏ i,v i := (conjugate_det (star U) T).symm.le.trans (posDef_det_le_diag V hV)
  have hlog := log_le_log hT.det_pos hdet
  rw [log_prod (fun i _=>(hv i).ne')] at hlog
  have hsc i : 2*(a i*v i)+log (b i)+log (v i)≤v i-1 := by
    have hl := log_le_sub_one_of_pos (mul_pos (hb i) (hv i))
    rw [log_mul (hb i).ne' (hv i).ne'] at hl
    dsimp only [b] at hl ⊢
    linarith
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hsc i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,htr] at hs
  rw [gaussian_logMGF H hH hp,precision_det H hH,log_prod (fun i _=>(hb i).ne'),htest]
  change _-(-(∑ i,log (b i))/2)≤_
  linarith

end
end MuonOutlier.Cramer
