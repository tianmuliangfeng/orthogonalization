import MuonOutlier.CramerRadial
import MuonOutlier.SampleDepth

/-! The Cramér, zonoid and halfspace depth chain in Appendix B. -/
namespace MuonOutlier.Cramer
open Set Real MeasureTheory Filter Matrix Moments SphereGain SphereRotation UniformSlab
open scoped ENNReal NNReal
noncomputable section

def halfDepth {n : ℕ} (C : Mat n) : ℝ≥0∞ := ⨅ D : {D : Mat n // D.IsSymm},
  uniformSphere n {z | (D.val*C).trace≤qSphere D.val z}

theorem rate_comparison {m : ℕ} (C : Mat (m+1)) :
    let n := ((m+1:ℕ):ℝ)
    gaussianRate (n • C) ≤ sphereRate C := by
  let n:=((m+1:ℕ):ℝ)
  apply iSup_le
  rintro ⟨H,hH⟩
  unfold gaussianScore
  split_ifs with htop
  · exact bot_le
  · have hh : (n • H).IsHermitian := hH.smul (by simp [IsSelfAdjoint])
    have h := ENNReal.toReal_mono htop (sphere_le_gaussian_mgf H)
    rw [ENNReal.toReal_ofReal (sphereMGF_pos _).le] at h
    have hl := log_le_log (sphereMGF_pos _) h
    have ht : (H*(n • C)).trace=((n • H)*C).trace := by simp
    apply le_trans _ (le_iSup (fun H : {H : Mat (m+1) // H.IsHermitian}=>
      (((H.val*C).trace-log (sphereMGF H.val):ℝ):EReal)) ⟨n • H,hh⟩)
    exact EReal.coe_le_coe_iff.mpr (ht ▸ sub_le_sub_left hl _)

set_option maxHeartbeats 1600000 in
theorem depth_chain {m : ℕ} (hm : 1≤m) (C : Mat (m+1)) (hC : C.PosDef) (htr : C.trace=1) :
    let n:=((m+1:ℕ):ℝ)
    let T:=n • C
    let K:=cap (uniformSphere (m+1)) (coords (m+1)) C
    let d:=halfDepth C
    let U:=upper n (operatorNorm T)
    gaussianRate T=((-(log T.det)/2:ℝ):EReal) ∧
    gaussianRate T≤sphereRate C ∧ sphereRate C≤((log K.toReal:ℝ):EReal) ∧
    log K.toReal≤ -log d.toReal ∧
    (-log d.toReal:EReal)≤gaussianRate T+(log U:ℝ) := by
  let n:=((m+1:ℕ):ℝ)
  let T:=n • C
  let K:=cap (uniformSphere (m+1)) (coords (m+1)) C
  let d:=halfDepth C
  let U:=upper n (operatorNorm T)
  have hn : 1≤n := by dsimp [n]; norm_cast; omega
  have hT : T.PosDef := hC.smul (zero_lt_one.trans_le hn)
  have ht : T.trace=n := by simp [T,Matrix.trace_smul,htr]
  have hU : 0<U := (by norm_num : (0:ℝ)<60).trans_le (upper_ge_sixty hn (op_one_of_trace T ht))
  have hg : gaussianRate T=((-(log T.det)/2:ℝ):EReal) := by rw [gaussian_rate T hT,ht]; simp [n]
  have hs : 0<sqrt T.det := sqrt_pos.mpr hT.det_pos
  have hdmin : ENNReal.ofReal (sqrt T.det/U)≤d := by
    apply le_iInf
    rintro ⟨D,hD⟩
    have hh := SampleDepth.centered_mass hm C hC htr D hD
    change sqrt T.det/U≤(uniformSphere (m+1)).real _ at hh
    exact (ENNReal.ofReal_le_ofReal hh).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hpos : 0<d := (ENNReal.ofReal_pos.mpr (div_pos hs hU)).trans_le hdmin
  have hdf : d≠⊤ := ne_top_of_le_ne_top (measure_ne_top _ _) (iInf_le _ ⟨0,Matrix.isSymm_zero⟩)
  let p := d.toNNReal
  have hp : 0<p := ENNReal.toNNReal_pos hpos.ne' hdf
  have hp' : (p:ℝ≥0∞)=d := ENNReal.coe_toNNReal hdf
  have hC' : C.IsSymm := by simpa [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.IsSymm] using hC.isHermitian
  have hcap : K≤((p⁻¹:ℝ≥0):ℝ≥0∞) := by
    apply Halfspace.uniform_halfspace_comparison m p hp C hC'
    intro D hD
    rw [hp']
    exact iInf_le (fun H : {H : Mat (m+1) // H.IsSymm}=>uniformSphere (m+1) {z | (H.val*C).trace≤qSphere H.val z}) ⟨D,hD⟩
  have hKf : K≠⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hcap
  have hKlo := score_le_cost C 0
  have hK : 0<K.toReal := ENNReal.toReal_pos ((ENNReal.ofReal_pos.mpr (exp_pos _)).trans_le hKlo).ne' hKf
  have hd := ENNReal.toReal_pos hpos.ne' hdf
  refine ⟨hg,rate_comparison C,?_,?_,?_⟩
  · apply iSup_le
    rintro ⟨H,_⟩
    have h := ENNReal.toReal_mono hKf (score_le_cost C H)
    rw [ENNReal.toReal_ofReal (exp_pos _).le] at h
    exact EReal.coe_le_coe_iff.mpr (by simpa using log_le_log (exp_pos _) h)
  · have h := ENNReal.toReal_mono ENNReal.coe_ne_top hcap
    change K.toReal≤(d.toReal)⁻¹ at h
    simpa only [log_inv] using log_le_log hK h
  · change ((-log d.toReal:ℝ):EReal)≤gaussianRate T+((log U:ℝ):EReal)
    rw [hg,←EReal.coe_add]
    apply EReal.coe_le_coe_iff.mpr
    have hz := ENNReal.toReal_mono hdf hdmin
    rw [ENNReal.toReal_ofReal (div_pos hs hU).le] at hz
    have hh := log_le_log (div_pos hs hU) hz
    rw [log_div hs.ne' hU.ne',log_sqrt hT.det_pos.le] at hh
    linarith

end
end MuonOutlier.Cramer
