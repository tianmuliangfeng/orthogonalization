import MuonOutlier.CramerPrecision

/-! Exact supremum of the full Gaussian dual over all symmetric matrix tests. -/
namespace MuonOutlier.Cramer
open Matrix Real
open scoped ENNReal
noncomputable section
variable {n:ℕ}

/-- Tests where the nonnegative MGF diverges have objective minus infinity. -/
def gaussianScore (T H : Mat n) : EReal :=
  if gaussianMGF H=⊤ then ⊥ else (((H*T).trace-log (gaussianMGF H).toReal:ℝ):EReal)

def gaussianRate (T : Mat n) : EReal := ⨆ H : {H : Mat n // H.IsHermitian},gaussianScore T H.val

def bestTest (T : Mat n) := (1/2:ℝ) • (1-T⁻¹)

theorem best_precision (T : Mat n) : precision (bestTest T)=T⁻¹ := by
  simp [precision,bestTest,smul_smul]

theorem best_symmetric (T : Mat n) (hT : T.PosDef) : (bestTest T).IsHermitian := by
  exact (Matrix.isHermitian_one.sub hT.inv.isHermitian).smul (by simp [IsSelfAdjoint])

theorem gaussian_rate (T : Mat n) (hT : T.PosDef) :
    gaussianRate T=(((T.trace-n-log T.det)/2:ℝ):EReal) := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨H,hh⟩
    unfold gaussianScore
    split_ifs with h
    · exact bot_le
    · exact EReal.coe_le_coe_iff.mpr (gaussian_test_upper T H hT hh ((mgf_ne_top_iff H hh).mp h))
  · let H:=bestTest T
    have hp : (precision H).PosDef := best_precision T ▸ hT.inv
    apply le_trans _ (le_iSup (fun H : {H : Mat n // H.IsHermitian}=>gaussianScore T H.val)
      ⟨H,best_symmetric T hT⟩)
    change _≤gaussianScore T H
    rw [gaussianScore,ite_eq_right ((mgf_ne_top_iff H (best_symmetric T hT)).mpr hp),
      gaussian_logMGF H (best_symmetric T hT) hp,best_precision]
    have hh : (H*T).trace=(T.trace-n)/2 := by
      simp [H,bestTest,sub_mul,Matrix.nonsing_inv_mul T hT.det_pos.ne'.isUnit,
        Matrix.trace_smul,Matrix.trace_sub,smul_eq_mul,div_eq_mul_inv,mul_comm]
    rw [hh,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,log_inv]
    apply EReal.coe_le_coe_iff.mpr
    linarith

end
end MuonOutlier.Cramer
