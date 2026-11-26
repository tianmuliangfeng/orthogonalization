import MuonOutlier.QuadraticSmallBallMatrix
import MuonOutlier.QuadraticSignSphere
import MuonOutlier.HalfspaceCap

/-! The Frobenius upper bound of Theorem C.1 on the actual canonical sphere. -/
namespace MuonOutlier.QuadraticSmallBall
open MeasureTheory ProbabilityTheory Real SphereGain GaussianDirection Moments
open scoped Matrix Matrix.Norms.Frobenius BigOperators ENNReal NNReal
noncomputable section

/-- Any Gaussian quadratic halfspace is unchanged by radial normalization,
including at the origin. -/
theorem sphere_halfspace_eq {m : ℕ} (H : Mat (m+1)) :
    uniformSphere (m+1) {z | 0 ≤ dotProduct (fun i => coord i z) (H.mulVec (fun i => coord i z))} =
    (stdGaussian (Space m)) {g | 0 ≤ dotProduct g.ofLp (H.mulVec g.ofLp)} := by
  let S := {x : Space m | 0 ≤ dotProduct x.ofLp (H.mulVec x.ofLp)}
  have hS : MeasurableSet S := by
    apply measurableSet_le measurable_const
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have he := congrArg (fun μ : Measure (Space m) => μ S) (standard_direction_uniform m)
  change ((stdGaussian _).map direction) S = ((uniformSphere _).map Subtype.val) S at he
  rw [Measure.map_apply (direction_measurable m) hS, Measure.map_apply measurable_subtype_coe hS] at he
  change uniformSphere (m+1) (Subtype.val ⁻¹' S) = (stdGaussian _) S
  rw [← he]
  congr 1
  ext g
  by_cases h : g=0
  · subst g
    simp [S,direction]
  · change 0 ≤ dotProduct (‖g‖⁻¹ • g.ofLp) (H.mulVec (‖g‖⁻¹ • g.ofLp)) ↔
      0 ≤ dotProduct g.ofLp (H.mulVec g.ofLp)
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
    change 0 ≤ ‖g‖⁻¹ * (‖g‖⁻¹ * _) ↔ _
    have hp : 0 < ‖g‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr h)
    simp [hp]

/-- A uniform lower bound on centered Gaussian test probabilities gives a
two-sided determinant-corrected cap estimate for the canonical sphere. -/
theorem cap_from_centered_tests {m : ℕ} (C : Mat (m+1)) (hC : C.PosDef) (hc : C.trace=1)
    (L : ℝ) (hL : 0 < L)
    (htests : ∀ H : Mat (m+1), H.IsHermitian → (H*(((m+1:ℕ):ℝ) • C)).trace = 0 →
      sqrt ((((m+1:ℕ):ℝ) • C).det)/L ≤ (stdGaussian (Space m)).real
        {g | 0 ≤ dotProduct g.ofLp (H.mulVec g.ofLp)}) :
    let T := ((m+1:ℕ):ℝ) • C
    let K := cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C
    1 ≤ K * ENNReal.ofReal (sqrt T.det) ∧ K * ENNReal.ofReal (sqrt T.det) ≤ ENNReal.ofReal L := by
  let N := ((m+1:ℕ):ℝ)
  let T := N • C
  let K := cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C
  let d := sqrt T.det
  have hN : 0 < N := by dsimp [N]; positivity
  have hT : T.PosDef := hC.smul hN
  have hdn : 0 < d := sqrt_pos.mpr hT.det_pos
  let p := (d/L).toNNReal
  have hdp : 0 < d/L := div_pos hdn hL
  have hp : 0 < p := Real.toNNReal_pos.mpr hdp
  have hpr : (p:ℝ) = d/L := Real.coe_toNNReal _ hdp.le
  have hC' : C.IsSymm := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm] using hC.isHermitian
  have hhalf (D : Mat (m+1)) (hD : D.IsSymm) :
      (p : ℝ≥0∞) ≤ uniformSphere (m+1) {z | (D*C).trace ≤ dotProduct (fun i => coord i z) (D.mulVec (fun i => coord i z))} := by
    let c := (D*C).trace
    let H := D-c • (1 : Mat (m+1))
    have hh : H.IsHermitian := by
      have h := hD.sub (Matrix.isSymm_one.smul c)
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.IsSymm,H] using h
    have hcenter : (H*T).trace = 0 := by
      simp [H,T,sub_mul,Matrix.trace_smul,Matrix.trace_sub,c,hc,smul_eq_mul]
    have hq := htests H hh hcenter
    change d/L ≤ _ at hq
    have hh' := ENNReal.ofReal_le_ofReal hq
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), ← sphere_halfspace_eq H] at hh'
    have hset : {z : Direction (m+1) | 0 ≤ dotProduct (fun i => coord i z) (H.mulVec (fun i => coord i z))} =
        {z | (D*C).trace ≤ dotProduct (fun i => coord i z) (D.mulVec (fun i => coord i z))} := by
      ext z
      have hu : dotProduct (fun i => coord i z) (fun i => coord i z) = 1 := by
        simpa [dotProduct, sq] using coord_sq_sum z
      simp only [Set.mem_ofPred_eq, H, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hu, mul_one,
        sub_nonneg,c]
    rw [hset] at hh'
    exact hh'
  have hu := Halfspace.uniform_halfspace_comparison m p hp C hC' hhalf
  have hl := SphereRotation.uniform_posDef_det_lower m C hC
  change ENNReal.ofReal (1/d) ≤ K at hl
  change K ≤ ((p⁻¹ : ℝ≥0) : ℝ≥0∞) at hu
  change 1 ≤ K*ENNReal.ofReal d ∧ K*ENNReal.ofReal d ≤ ENNReal.ofReal L
  constructor
  · calc
      1 = ENNReal.ofReal (1/d)*ENNReal.ofReal d := by
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hdn.ne', ENNReal.ofReal_one]
      _ ≤ _ := mul_le_mul_left hl _
  · have he : ((p⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (L/d) := by
      rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, hpr, inv_div]
    calc
      _ ≤ ((p⁻¹ : ℝ≥0) : ℝ≥0∞)*ENNReal.ofReal d := mul_le_mul_left hu _
      _ = _ := by rw [he, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hdn.ne']

/-- C.1, including both sides, for every positive definite trace-one input
covariance. Extended nonnegative reals retain the meaning of the cap. -/
theorem frobenius_cap {m : ℕ} (C : Mat (m+1)) (hC : C.PosDef) (hc : C.trace=1) :
    let T := ((m+1:ℕ):ℝ) • C
    let K := cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C
    1 ≤ K * ENNReal.ofReal (sqrt T.det) ∧
    K * ENNReal.ofReal (sqrt T.det) ≤ ENNReal.ofReal (200000*(1+‖T-1‖)) := by
  let N := ((m+1:ℕ):ℝ)
  let T := N • C
  have hT : T.PosDef := hC.smul (by dsimp [N]; positivity : 0 < N)
  have htr : T.trace = N := by simp [T,Matrix.trace_smul,hc]
  apply cap_from_centered_tests C hC hc _ (by positivity)
  exact fun H hh hcenter => centered_gaussian_test H T hh hT htr hcenter

end
end MuonOutlier.QuadraticSmallBall

