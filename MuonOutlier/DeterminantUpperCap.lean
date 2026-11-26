import MuonOutlier.DeterminantUpperDirection
import MuonOutlier.DeterminantUpperMoments
import MuonOutlier.HalfspaceCap
import MuonOutlier.SphereRotation

/-! From a traceless sign event to the cap of a positive spectrum. -/
namespace MuonOutlier.DeterminantUpper
open MeasureTheory Set SphereGain SphereEllipsoid
open scoped ENNReal NNReal BigOperators
noncomputable section

variable {m : ℕ}
private abbrev Idx (m : ℕ) := Fin (m+1)
abbrev Mat (m : ℕ) := Matrix (Idx m) (Idx m) ℝ
def form (D : Mat m) (v : Idx m → ℝ) := dotProduct v (D.mulVec v)
def sphereForm (D : Mat m) (z : Direction (m+1)) := form D (fun i => coord i z)

theorem sphereForm_continuous (D : Mat m) : Continuous (sphereForm D) := by
  unfold sphereForm form dotProduct Matrix.mulVec
  fun_prop

/-- The positive diagonal square root as an invertible Euclidean map. -/
def rootMap (t : Idx m → ℝ) (ht : ∀ i, 0 < t i) : Space m ≃L[ℝ] Space m :=
  (LinearEquiv.ofLinearMap (diagMap (fun i => Real.sqrt (t i)))
    (diagMap (fun i => (Real.sqrt (t i))⁻¹))
    (by apply LinearMap.ext; intro x; ext i; simp [diagMap_apply, (Real.sqrt_pos.mpr (ht _)).ne'])
    (by apply LinearMap.ext; intro x; ext i; simp [diagMap_apply, (Real.sqrt_pos.mpr (ht _)).ne'])).toContinuousLinearEquiv

theorem rootMap_apply (t : Idx m → ℝ) (ht : ∀ i, 0 < t i) (z : Direction (m+1)) (i : Idx m) :
    (rootMap t ht z.val) i = Real.sqrt (t i)*coord i z := diagMap_apply _ _ _

theorem rootMap_norm_sq (t : Idx m → ℝ) (ht : ∀ i, 0 < t i) (z : Direction (m+1)) :
    ‖rootMap t ht z.val‖^2 = quad t z := by
  rw [EuclideanSpace.real_norm_sq_eq]
  unfold quad
  simp_rw [rootMap_apply, mul_pow, Real.sq_sqrt (le_of_lt (ht _))]

theorem rootMap_det (t : Idx m → ℝ) (ht : ∀ i, 0 < t i) :
    |LinearMap.det (rootMap t ht : Space m →ₗ[ℝ] Space m)| = Real.sqrt (∏ i, t i) := by
  change |LinearMap.det (diagMap _)| = _
  rw [diagMap_det, abs_of_pos (Finset.prod_pos (fun _ _ => Real.sqrt_pos.mpr (ht _))),
    Real.sqrt_prod _ (fun _ _ => (ht _).le)]

/-- The congruence T^(1/2)(D−cI)T^(1/2), in diagonal coordinates. -/
def centeredTest (D : Mat m) (t : Idx m → ℝ) (c : ℝ) : Mat m :=
  Matrix.of (fun i j => Real.sqrt (t i)*D i j*Real.sqrt (t j)) - c • Matrix.diagonal t

theorem centeredTest_symm (D : Mat m) (hD : D.IsSymm) (t : Idx m → ℝ) (c : ℝ) :
    (centeredTest D t c).IsSymm := by
  apply Matrix.IsSymm.sub _ ((Matrix.isSymm_diagonal _).smul _)
  apply Matrix.IsSymm.ext
  intro i j
  simp only [Matrix.of_apply]
  rw [hD.apply j i]
  ring

theorem centeredTest_trace (D : Mat m) (t : Idx m → ℝ) (ht : ∀ i, 0 < t i)
    (hs : ∑ i, t i = (m+1 : ℕ)) :
    (centeredTest D t (D * Matrix.diagonal (fun i => t i / (m+1 : ℕ))).trace).trace = 0 := by
  let N := ((m+1 : ℕ):ℝ)
  have hN : N ≠ 0 := by unfold N; positivity
  have hdiag : (D * Matrix.diagonal (fun i => t i / N)).trace =
      (∑ i, D i i * t i)/N := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, ← mul_div_assoc, Finset.sum_div]
  have hpoint i : Real.sqrt (t i)*D i i*Real.sqrt (t i) = D i i * t i := by
    calc _ = D i i * (Real.sqrt (t i))^2 := by ring
         _ = _ := by rw [Real.sq_sqrt (ht i).le]
  rw [centeredTest, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_diagonal, hs, smul_eq_mul, hdiag]
  simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, hpoint]
  change _ - (_ / N) * N = 0
  field_simp [hN]
  simp

theorem centeredTest_form (D : Mat m) (t : Idx m → ℝ) (ht : ∀ i, 0 < t i)
    (c : ℝ) (z : Direction (m+1)) :
    sphereForm (centeredTest D t c) z =
        ‖rootMap t ht z.val‖^2 * (sphereForm D (angular (rootMap t ht) z) - c) := by
  let r := ‖rootMap t ht z.val‖
  have hr : r ≠ 0 := (image_norm_pos _ z).ne'
  have hcoord i : coord i (angular (rootMap t ht) z) =
      r⁻¹*(Real.sqrt (t i)*coord i z) := by
    change ‖rootMap t ht z.val‖⁻¹ * (rootMap t ht z.val) i = _
    rw [rootMap_apply]
  have hd : form (Matrix.diagonal t) (fun i => coord i z) = quad t z := by
    unfold form quad dotProduct
    simp only [Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  change form (centeredTest D t c) _ = r^2 * (_-c)
  unfold centeredTest form
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  change form (Matrix.of _) _ - c*form (Matrix.diagonal t) _ = _
  rw [hd, ← rootMap_norm_sq t ht, mul_sub]
  congr 1
  · simp only [form, sphereForm, dotProduct, Matrix.mulVec, hcoord, Matrix.of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    field_simp [hr]
  · ring

/-- If a preimage event has mass 1/60, cutting away the large-radius event
leaves enough mass to pay the reciprocal angular density. -/
theorem halfspace_mass_from_preimage (t : Idx m → ℝ) (ht : ∀ i, 0 < t i)
    (hs : ∑ i, t i = (m+1 : ℕ)) (E : Set (Direction (m+1))) (hE : MeasurableSet E)
    (hsign : ENNReal.ofReal (1/60) ≤ uniformSphere (m+1) (angular (rootMap t ht) ⁻¹' E)) :
    ENNReal.ofReal (Real.sqrt (∏ i, t i) *
      (1+allowance t)^(-(((m+1 : ℕ):ℝ)/2))/120) ≤ uniformSphere (m+1) E := by
  let μ := uniformSphere (m+1)
  let A := rootMap t ht
  let S := angular A ⁻¹' E
  let F := {z | 1+allowance t < quad t z}
  let d := allowance t
  let k := (1+d)^(-(((m+1 : ℕ):ℝ)/2))
  have hd : 0 ≤ d := allowance_nonneg t
  have hpos : 0 < 1+d := by linarith
  have hmass : ENNReal.ofReal (1/120) ≤ μ (S \ F) := by
    have hup := quad_large_mass t hs
    have hlo' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr hsign
    have hup' := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hup
    rw [ENNReal.toReal_ofReal (by positivity)] at hlo' hup'
    apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mp
    rw [ENNReal.toReal_ofReal (by positivity)]
    have hunion : μ.real S ≤ μ.real (S \ F) + μ.real F :=
      (measureReal_mono (show S ⊆ (S \ F) ∪ F by intro z hz; by_cases h : z ∈ F <;> simp [hz,h])).trans
        (measureReal_union_le _ _)
    change 1/60 ≤ μ.real S at hlo'
    change μ.real F ≤ 1/120 at hup'
    change 1/120 ≤ μ.real (S \ F)
    linarith
  have hk : 0 < k := Real.rpow_pos_of_pos hpos _
  have hw (z : Direction (m+1)) (hz : z ∈ S \ F) : k ≤ (‖A z.val‖⁻¹)^(m+1) := by
    have hq : quad t z ≤ 1+d := le_of_not_gt hz.2
    have hp : 0 < ‖A z.val‖ := image_norm_pos _ z
    have he : (‖A z.val‖^2)^(-(((m+1 : ℕ):ℝ)/2)) = (‖A z.val‖⁻¹)^(m+1) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hp.le,
        show (2:ℝ)*(-(((m+1 : ℕ):ℝ)/2)) = -((m+1 : ℕ):ℝ) by ring,
        Real.rpow_neg hp.le, Real.rpow_natCast, inv_pow]
    rw [← he]
    apply Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hp) _ (neg_nonpos.mpr (by positivity))
    exact (rootMap_norm_sq t ht z).le.trans hq
  have hlow : ENNReal.ofReal k * ENNReal.ofReal (1/120) ≤
      ∫⁻ z in S, ENNReal.ofReal ((‖A z.val‖⁻¹)^(m+1)) ∂μ := by
    calc
      _ ≤ ENNReal.ofReal k * μ (S \ F) := by gcongr
      _ = ∫⁻ _ in S \ F, ENNReal.ofReal k ∂μ := by simp
      _ ≤ ∫⁻ z in S \ F, ENNReal.ofReal ((‖A z.val‖⁻¹)^(m+1)) ∂μ :=
        setLIntegral_mono (by fun_prop) (fun z hz => ENNReal.ofReal_le_ofReal (hw z hz))
      _ ≤ _ := lintegral_mono_set Set.sdiff_subset
  rw [uniform_angular_change (rootMap t ht) E hE, rootMap_det]
  change ENNReal.ofReal (_*k/120) ≤ _
  rw [div_eq_mul_one_div, mul_assoc, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul hk.le]
  gcongr


/-- Applying the traceless-form sign estimate to the root congruence gives
all dual halfspace tests required by Lemma B.1. -/
theorem diagonal_cap_of_sign (t : Idx m → ℝ) (ht : ∀ i, 0<t i)
    (hs : ∑ i, t i = (m+1 : ℕ))
    (hsign : ∀ J : Mat m, J.IsSymm → J.trace = 0 →
      ENNReal.ofReal (1/60) ≤ uniformSphere (m+1) {z | 0 ≤ sphereForm J z}) :
    Moments.cap (uniformSphere (m+1)) (fun z i => coord i z)
        (Matrix.diagonal (fun i => t i / (m+1 : ℕ))) ≤
      ENNReal.ofReal (120/Real.sqrt (∏ i, t i) *
        (1+allowance t)^((((m+1 : ℕ):ℝ)/2))) := by
  let N := (((m+1 : ℕ):ℝ)/2)
  let C := Matrix.diagonal (fun i => t i / (m+1 : ℕ))
  let Jdet := Real.sqrt (∏ i, t i)
  let P := Jdet * (1+allowance t)^(-N)/120
  have hJ : 0 < Jdet := Real.sqrt_pos.mpr (Finset.prod_pos fun i _ => ht i)
  have hpos : 0 < 1+allowance t := by linarith [allowance_nonneg t]
  have hP : 0 < P := by unfold P; positivity
  let p : ℝ≥0 := ⟨P, hP.le⟩
  have hhalf (D : Mat m) (hD : D.IsSymm) :
      (p:ℝ≥0∞) ≤ uniformSphere (m+1) {z | Matrix.trace (D*C) ≤ sphereForm D z} := by
    let c := Matrix.trace (D*C)
    let J := centeredTest D t c
    have htrace : J.trace = 0 := centeredTest_trace D t ht hs
    have htest := hsign J (centeredTest_symm D hD t c) htrace
    have he : {z : Direction (m+1) | 0 ≤ sphereForm J z} ⊆
        angular (rootMap t ht) ⁻¹' {z | c ≤ sphereForm D z} := by
      intro z hz
      change 0 ≤ sphereForm (centeredTest D t c) z at hz
      rw [centeredTest_form D t ht c z] at hz
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hz (sq_pos_of_pos (image_norm_pos _ z)))
    have hmass := halfspace_mass_from_preimage t ht hs {z | c ≤ sphereForm D z}
      (measurableSet_le measurable_const (sphereForm_continuous D).measurable)
      (htest.trans (measure_mono he))
    change (p : ℝ≥0∞) ≤ _
    rw [← ENNReal.ofReal_coe_nnreal]
    exact hmass
  have hh := Halfspace.uniform_halfspace_comparison m p (show 0<p from hP) C
    (Matrix.isSymm_diagonal _) hhalf
  have heq : (p : ℝ)⁻¹ = 120/Jdet * (1+allowance t)^N := by
    change P⁻¹ = _
    dsimp only [P]
    rw [Real.rpow_neg hpos.le]
    field_simp [hJ.ne', (Real.rpow_pos_of_pos hpos N).ne']
  change _ ≤ ENNReal.ofReal (120 / Jdet * (1+allowance t)^N)
  rw [← heq, ENNReal.ofReal_inv_of_pos (show 0 < (p:ℝ) from hP), ENNReal.ofReal_coe_nnreal]
  simpa only [ENNReal.coe_inv (show p ≠ 0 from (show 0 < p from hP).ne')] using hh

end
end MuonOutlier.DeterminantUpper
