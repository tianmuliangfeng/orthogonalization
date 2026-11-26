import MuonOutlier.SampleDirections
import MuonOutlier.SampleDepth
import MuonOutlier.Geometry

/-! Corollary K.1 for independently drawn uniform unit directions. -/
namespace MuonOutlier.SampleDirections
open SampleCoordinates SampleHull UniformSlab Real
noncomputable section

/-- The least sample size whose empirical hull contains the target with
probability at least one half, bounded by the determinant in both directions. -/
theorem median_sample_size {m : ℕ} (hm : 1 ≤ m) (C : Mat m) (hC : C.PosDef) (hc : C.trace=1) :
    let n := m+1
    let T := (n:ℝ) • C
    let D := -log T.det/2
    let d := n*(n+1)/2-1
    let U := upper n (operatorNorm T)
    ∃ N : ℕ, IsLeast {j : ℕ | 1/2 ≤ sampleProbability C j} N ∧
      D-log 2 ≤ log N ∧ log N ≤ D+log ((3*(d:ℝ)+1)*U) := by
  let T := ((m+1:ℕ):ℝ) • C
  let D := -log T.det/2
  let U := upper (m+1:ℕ) (operatorNorm T)
  let d := (m+1)*(m+2)/2-1
  have ht : T.PosDef := hC.smul (by positivity : 0<((m+1:ℕ):ℝ))
  have htr : T.trace = (m+1:ℕ) := by simp [T,Matrix.trace_smul,hc]
  have hu : 0<U := lt_of_lt_of_le (by norm_num : (0:ℝ)<60)
    (upper_ge_sixty (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m) : (1:ℝ)≤(m+1:ℕ)) (op_one_of_trace T htr))
  have hsym : C.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
  have hdepth := SampleDepth.determinant_depth hm C hC hc (encode m) (decode m) (centered_inverse C hsym hc)
  change sqrt T.det/U ≤ depth (law C) ∧ depth (law C) ≤ sqrt T.det at hdepth
  have ha := (div_pos (sqrt_pos.mpr ht.det_pos) hu).trans_le hdepth.1
  have hd : 2 ≤ Module.finrank ℝ (Coords m) := by
    rw [finrank]
    have h6 : 2*3 ≤ (m+1)*(m+2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨N,hmin,hl,hh⟩ := median_bounds (law C) hd ha
  have he : exp (-D) = sqrt T.det := by
    rw [show -D=log (sqrt T.det) by rw [log_sqrt ht.det_pos.le]; unfold D; ring,
      exp_log (sqrt_pos.mpr ht.det_pos)]
  rw [finrank] at hh
  change (N:ℝ) ≤ (3*(d:ℝ)+1)/depth (law C) at hh
  have hs := Geometry.median_log_bounds (D:=D) (d:=(d:ℝ)) hu (Nat.cast_nonneg _)
    (he ▸ hdepth.1) (he ▸ hdepth.2) hl hh
  refine ⟨N,?_, hs⟩
  simpa only [sampleProbability_eq C hsym hc] using hmin

end
end MuonOutlier.SampleDirections
