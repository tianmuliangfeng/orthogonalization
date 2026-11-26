import MuonOutlier.QuadraticSmallBallLowerTest
import MuonOutlier.QuadraticSmallBallLowerSeries
import MuonOutlier.DeterminantUpperSpectral

/-! The original Gaussian under covariance tilting and the matching lower correction. -/
namespace MuonOutlier.QuadraticSmallBall
open MeasureTheory ProbabilityTheory Real Set WithLp SphereGain GaussianDirection Moments
open scoped BigOperators ENNReal NNReal Matrix.Norms.Frobenius
noncomputable section

/-- Integral version of the exact likelihood identity. -/
theorem gaussian_tilt_integral {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂stdGaussian _) =
      ENNReal.ofReal |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| *
        ∫⁻ w, f (A w) * ENNReal.ofReal (exp (-(‖A w‖^2-‖w‖^2)/2)) ∂stdGaussian _ := by
  let P := stdGaussian (EuclideanSpace ℝ (Fin n))
  let c := ENNReal.ofReal |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|
  let l := fun w : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (exp (-(‖A w‖^2-‖w‖^2)/2))
  have hl : Measurable l := by unfold l; fun_prop
  have hμ : P = c • ((P.withDensity l).map A) := by
    ext S hS
    rw [Measure.smul_apply, Measure.map_apply A.continuous.measurable hS,
      withDensity_apply _ (A.continuous.measurable hS)]
    exact gaussian_tilt_change A S hS
  calc
    _ = ∫⁻ x, f x ∂c • ((P.withDensity l).map A) :=
      congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin n)) => ∫⁻ x, f x ∂μ) hμ
    _ = _ := by
      rw [lintegral_smul_measure, lintegral_map hf A.continuous.measurable,
        lintegral_withDensity_eq_lintegral_mul _ hl (show Measurable (fun x => f (A x)) from hf.comp A.continuous.measurable)]
      congr 1
      exact lintegral_congr (fun x => mul_comm _ _)

/-- Covariance tilting maps the supporting test to its centered scalar law. -/
theorem positive_test_change {m : ℕ} (t : Fin (m+1) → ℝ) (ht : ∀ i, 0 < t i)
    (hs : ∑ i, t i = (m+1:ℕ)) :
    let Z := fun g : Fin (m+1) → ℝ => ∑ i, (t i-1)*((g i)^2-1)
    ENNReal.ofReal (∫ x, testPlus (fun i => 1-(t i)⁻¹) x ∂stdGaussian (Space m)) =
      ENNReal.ofReal (sqrt (∏ i, t i)) *
        ∫⁻ g, ENNReal.ofReal (max (1+Z g) 0*exp (-(Z g)/2)) ∂white (Fin (m+1)) := by
  let s := fun i => 1-(t i)⁻¹
  let A := DeterminantUpper.rootMap t ht
  let Z := fun g : Fin (m+1) → ℝ => ∑ i, (t i-1)*((g i)^2-1)
  have hcoord (w : Space m) (i) : (A w) i = sqrt (t i) * w i := SphereEllipsoid.diagMap_apply _ _ _
  have hzero : ∑ i, (t i-1)=0 := by simp [Finset.sum_sub_distrib,hs]
  have hZ (w : Space m) : Z w.ofLp = ∑ i, (t i-1)*(w i)^2 := by
    simp only [Z, mul_sub, mul_one, Finset.sum_sub_distrib,hzero,sub_zero]
  have hnorm (w : Space m) : ‖A w‖^2-‖w‖^2 = Z w.ofLp := by
    rw [hZ]
    simp only [EuclideanSpace.real_norm_sq_eq,hcoord,mul_pow,Real.sq_sqrt (ht _).le,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have htest (w : Space m) : rawQuad s (A w) = Z w.ofLp := by
    rw [hZ]
    simp only [rawQuad,hcoord,mul_pow,Real.sq_sqrt (ht _).le]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [s]; field_simp [(ht i).ne'])
  have hm : Measurable (fun w : Space m => ENNReal.ofReal (testPlus s w)) := by
    unfold testPlus rawQuad
    fun_prop
  change ENNReal.ofReal (∫ x, testPlus s x ∂stdGaussian (Space m)) = _
  rw [ofReal_integral_eq_lintegral_ofReal (testPlus_integrable s) (ae_of_all _ (fun x => le_max_right _ _)),
    gaussian_tilt_integral A _ hm, DeterminantUpper.rootMap_det]
  congr 1
  simp_rw [testPlus,htest,hnorm, ← ENNReal.ofReal_mul (le_max_right _ _)]
  rw [← map_pi_eq_stdGaussian, lintegral_map (by unfold Z; fun_prop)
    (PiLp.volume_preserving_toLp _).measurable]

/-- Interval hypothesis for the single spectrum used by the moment test. -/
def IntervalControl {n : ℕ} (t : Fin n → ℝ) : Prop :=
  ∀ x : ℝ, -1 ≤ x → (white (Fin n)).real
    {g | (∑ i, (t i-1)*((g i)^2-1)) ∈ Icc x (x+1)} ≤
      2048/(1+sqrt (∑ i, (t i-1)^2))

/-- The explicit constant in the matching lower bound. -/
def matchingConstant : ℝ := (1-exp (-1/2))^2/(2048*exp (1/2))

theorem diagonal_lower_of_interval {m : ℕ} (t : Fin (m+1) → ℝ)
    (ht : ∀ i, 0 < t i) (hs : ∑ i, t i = (m+1:ℕ)) (hI : IntervalControl t) :
    ENNReal.ofReal (matchingConstant*(1+sqrt (∑ i, (t i-1)^2))) ≤
      cap (uniformSphere (m+1)) (SphereRotation.coords (m+1))
        (Matrix.diagonal (fun i => t i/(m+1:ℕ))) * ENNReal.ofReal (sqrt (∏ i, t i)) := by
  let d := sqrt (∏ i, t i)
  let L := 1+sqrt (∑ i, (t i-1)^2)
  let u := (1-exp (-1/2))^2
  let e := exp (1/2)
  let Z := fun g : Fin (m+1) → ℝ => ∑ i, (t i-1)*((g i)^2-1)
  have hd : 0 < d := sqrt_pos.mpr (Finset.prod_pos (fun i _ => ht i))
  have hL : 0 < L := by dsimp [L]; positivity
  have he : 0 < e := exp_pos _
  have hu : 0 < u := pow_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))) _
  have hq := tilted_envelope Z (by unfold Z; fun_prop) hI
  have hE := (positive_test_change t ht hs).trans_le (mul_le_mul_right hq _)
  let E := ∫ x, testPlus (fun i => 1-(t i)⁻¹) x ∂stdGaussian (Space m)
  have hEn : 0 ≤ E := integral_nonneg (fun x => le_max_right _ _)
  change ENNReal.ofReal E ≤ ENNReal.ofReal d * ENNReal.ofReal (2048/L*e/u) at hE
  rw [← ENNReal.ofReal_mul hd.le] at hE
  have hEr : E ≤ d*(2048/L*e/u) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    rwa [ENNReal.toReal_ofReal hEn,ENNReal.toReal_ofReal (by positivity)] at h
  let K := cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) (Matrix.diagonal (fun i => t i/(m+1:ℕ)))
  have hK : ENNReal.ofReal (matchingConstant*L/d) ≤ K := by
    apply le_sInf
    rintro k ⟨k',f,rfl,hf⟩
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    have hTest := feasible_gaussian_test t ht hs k' f hf
    change 1 ≤ (k':ℝ)*E at hTest
    have h := hTest.trans (mul_le_mul_of_nonneg_left hEr k'.coe_nonneg)
    change u/(2048*e)*L/d ≤ (k':ℝ)
    field_simp [hd.ne',hL.ne',he.ne',hu.ne'] at h ⊢
    nlinarith
  change ENNReal.ofReal (matchingConstant*L) ≤ K*ENNReal.ofReal d
  calc
    _ = ENNReal.ofReal (matchingConstant*L/d)*ENNReal.ofReal d := by
      have hc : 0 ≤ matchingConstant := by unfold matchingConstant; positivity
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hd.ne']
    _ ≤ _ := mul_le_mul_left hK _

/-- Proposition C.3 reduced solely to the one-sided bound C.2 for its own
eigenvalue deviations, with the genuine Haar moment cap. -/
theorem matching_lower_of_interval {m : ℕ} (C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hC : C.PosDef) (hc : C.trace=1)
    (hI : IntervalControl (fun i => ((m+1:ℕ):ℝ)*hC.isHermitian.eigenvalues i)) :
    ENNReal.ofReal (matchingConstant*(1+‖((m+1:ℕ):ℝ) • C - 1‖)) ≤
      cap (uniformSphere (m+1)) (SphereRotation.coords (m+1)) C *
        ENNReal.ofReal (sqrt ((((m+1:ℕ):ℝ) • C).det)) := by
  let N := ((m+1:ℕ):ℝ)
  let t := fun i => N*hC.isHermitian.eigenvalues i
  have hN : N ≠ 0 := by unfold N; positivity
  have ht (i) : 0 < t i := mul_pos (by unfold N; positivity) (hC.eigenvalues_pos i)
  have hsum : ∑ i, t i = (m+1:ℕ) := by
    change (∑ i, N * _) = _
    have htr : C.trace = ∑ i, hC.isHermitian.eigenvalues i := by
      simpa using hC.isHermitian.trace_eq_sum_eigenvalues
    rw [← Finset.mul_sum, ← htr, hc, mul_one]
  have hdet : ((N • C).det) = ∏ i, t i := by
    simp [t,hC.isHermitian.det_eq_prod_eigenvalues,Finset.prod_mul_distrib]
  have h := diagonal_lower_of_interval t ht hsum hI
  have hdiv (i) : t i / ((m+1:ℕ):ℝ) = hC.isHermitian.eigenvalues i := by
    change N*_ / N = _
    field_simp
  simp_rw [hdiv] at h
  rw [← hdet, show sqrt (∑ i, (t i-1)^2) = ‖N • C - 1‖ from DeterminantUpper.frobenius_eigen_deviation C hC.isHermitian] at h
  rw [← SphereRotation.cap_eigenbasis_eq C hC.isHermitian]
  exact h

end
end MuonOutlier.QuadraticSmallBall
