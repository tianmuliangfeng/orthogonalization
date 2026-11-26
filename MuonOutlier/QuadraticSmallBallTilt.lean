import MuonOutlier.QuadraticSmallBall
import MuonOutlier.GaussianDirection
import MuonOutlier.DeterminantUpperCap
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Exponential tilt of an indefinite Gaussian quadratic test. -/
namespace MuonOutlier.QuadraticSmallBall
open MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal NNReal BigOperators Matrix
noncomputable section

/-- The covariance eigenvalues chosen by exponential tilting. The positive
parameter here is twice the tilt parameter in the paper. -/
theorem tilt_root {ι : Type*} [Fintype ι] (a : ι → ℝ) (hs : ∑ i, a i < 0)
    (hpos : ∃ i, 0 < a i) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 < 1-t*a i) ∧
      (∑ i, a i/(1-t*a i)) = 0 ∧ (∑ i, (1-t*a i)⁻¹) = Fintype.card ι := by
  classical
  obtain ⟨j,hj⟩ := hpos
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ a ⟨j,Finset.mem_univ _⟩
  have hM : 0 < a k := hj.trans_le (hk j (Finset.mem_univ _))
  let M := a k
  let B := 1 - ∑ i, a i
  have hB : 0 < B := by unfold B; linarith
  let u := B/(M*(M+B))
  have hm0 : M ≠ 0 := hM.ne'
  have hM' : 0 < M+B := add_pos hM hB
  have hu : 0 < u := div_pos hB (mul_pos hM hM')
  have hden : 1-u*M = M/(M+B) := by
    dsimp [u]
    field_simp [hm0, hM'.ne']
    ring
  have hd (t : ℝ) (ht : t ∈ Icc 0 u) (i : ι) : 0 < 1-t*a i := by
    have hh := mul_le_mul (hk i (Finset.mem_univ _)) ht.2 ht.1 hM.le
    have hp : 0 < 1-u*M := hden ▸ div_pos hM hM'
    change a i*t ≤ M*u at hh
    nlinarith
  let f := fun t => ∑ i, a i/(1-t*a i)
  have hf : ContinuousOn f (Icc 0 u) := by
    apply continuousOn_finsetSum
    intro i _
    exact continuousOn_const.div (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
      (fun t ht => (hd t ht i).ne')
  have h0 : f 0 < 0 := by simpa [f] using hs
  have hu' : 0 ≤ f u := by
    have d1 (i : ι) : 0 ≤ a i/(1-u*a i)-a i := by
      have hd' := hd u (right_mem_Icc.mpr hu.le) i
      apply sub_nonneg.mpr
      rw [le_div_iff₀ hd']
      nlinarith [mul_nonneg hu.le (sq_nonneg (a i))]
    have hbig : a k/(1-u*a k)-a k = B := by
      change M/(1-u*M)-M = B
      rw [hden]
      field_simp [hm0, hM'.ne']
      ring
    have hsum := Finset.single_le_sum (f := fun i => a i/(1-u*a i)-a i)
      (fun i _ => d1 i) (Finset.mem_univ k)
    rw [hbig, Finset.sum_sub_distrib] at hsum
    dsimp [f]
    dsimp [B] at hsum
    linarith
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc hu.le hf (show 0 ∈ Icc (f 0) (f u) from ⟨h0.le,hu'⟩)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith)
  refine ⟨t, ht0, hd t ht, hzero, ?_⟩
  have he (i : ι) : (1-t*a i)⁻¹ = 1+t*(a i/(1-t*a i)) := by
    field_simp [(hd t ht i).ne']
    ring
  simp_rw [he]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, show ∑ i, a i/(1-t*a i) = 0 from hzero]

/-- Exact Gaussian change of variables for every invertible Euclidean map
and measurable event. This includes the likelihood in equation (conf:tilt). -/
theorem gaussian_tilt_change {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) (hS : MeasurableSet S) :
    stdGaussian _ S = ENNReal.ofReal |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| *
      ∫⁻ x in A ⁻¹' S, ENNReal.ofReal (exp (-(‖A x‖^2-‖x‖^2)/2)) ∂stdGaussian _ := by
  let c := ENNReal.ofReal |LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))|
  let w := fun x : EuclideanSpace ℝ (Fin n) => GaussianDirection.radialWeight n ‖x‖
  let l := fun x : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (exp (-(‖A x‖^2-‖x‖^2)/2))
  have hm : Measurable w := (GaussianDirection.measurable_radialWeight _).comp continuous_norm.measurable
  have hl : Measurable l := by unfold l; fun_prop
  have hr (x) : w x * l x = w (A x) := by
    unfold w l GaussianDirection.radialWeight
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    congr 3
    ring
  have hA : MeasurePreserving A.symm volume (c • volume) := by
    refine ⟨A.symm.continuous.measurable, ?_⟩
    ext U hU
    rw [Measure.map_apply A.symm.continuous.measurable hU, Measure.addHaar_preimage_continuousLinearEquiv]
    rfl
  have hx := hA.setLIntegral_comp_preimage (A.continuous.measurable hS) (hm.comp A.continuous.measurable)
  change (∫⁻ x in A.symm ⁻¹' (A ⁻¹' S), w (A (A.symm x))) =
    ∫⁻ x in A ⁻¹' S, w (A x) ∂c • volume at hx
  rw [show A.symm ⁻¹' (A ⁻¹' S) = S by ext x; simp, Measure.restrict_smul, lintegral_smul_measure] at hx
  simp only [A.apply_symm_apply, smul_eq_mul] at hx
  rw [GaussianDirection.standard_radial_density, withDensity_apply _ hS]
  change (∫⁻ x in S, w x) = c * ∫⁻ x in A ⁻¹' S, l x ∂volume.withDensity w
  rw [hx, setLIntegral_withDensity_eq_setLIntegral_mul _ hm hl (A.continuous.measurable hS)]
  congr 1
  exact lintegral_congr (fun x => (hr x).symm)

/-- Restricting the exact likelihood to the short positive slab gives the
quantitative sign mass in the negative-trace case of the C.1 halfspace test. -/
theorem tilted_slab_mass {m : ℕ} (a x : Fin (m+1) → ℝ) (t : ℝ)
    (ht : 0 < t) (hx : ∀ i, 0 < x i)
    (hrel : ∀ i, t*a i*x i = x i-1)
    (d : ℝ) (hd : 0 ≤ d)
    (hsl : d ≤ (white (Fin (m+1))).real {w | halfQuad (fun i => x i-1) w ∈ Ioo 0 1}) :
    sqrt (∏ i, x i) * exp (-1) * d ≤
      (white (Fin (m+1))).real {g | 0 ≤ halfQuad a g} := by
  let P := stdGaussian (EuclideanSpace ℝ (Fin (m+1)))
  let A := DeterminantUpper.rootMap x hx
  let S := {w : (EuclideanSpace ℝ (Fin (m+1))) | 0 ≤ halfQuad a w.ofLp}
  let b := fun i => x i-1
  let B := {w : (EuclideanSpace ℝ (Fin (m+1))) | halfQuad b w.ofLp ∈ Ioo 0 1}
  have hm (c : Fin (m+1) → ℝ) : Measurable (fun w : (EuclideanSpace ℝ (Fin (m+1))) => halfQuad c w.ofLp) := by
    unfold halfQuad
    fun_prop
  have hS : MeasurableSet S := measurableSet_le measurable_const (hm a)
  have hB : MeasurableSet B := hm b measurableSet_Ioo
  have hcoord (w : (EuclideanSpace ℝ (Fin (m+1)))) (i) : (A w) i = sqrt (x i) * w i :=
    SphereEllipsoid.diagMap_apply _ _ _
  have hnorm (w : (EuclideanSpace ℝ (Fin (m+1)))) : (‖A w‖^2-‖w‖^2)/2 = halfQuad b w.ofLp := by
    simp only [EuclideanSpace.real_norm_sq_eq, hcoord, mul_pow, Real.sq_sqrt (hx _).le,
      ← Finset.sum_sub_distrib, Finset.sum_div, halfQuad]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [b]
    ring
  have hform (w : (EuclideanSpace ℝ (Fin (m+1)))) : t*halfQuad a (A w).ofLp = halfQuad b w.ofLp := by
    unfold halfQuad
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change t*(a i/2*(A w i)^2) = b i/2*(w i)^2
    rw [hcoord, mul_pow, Real.sq_sqrt (hx _).le]
    dsimp [b]
    linear_combination (w i)^2 / 2 * hrel i
  have hsub : B ⊆ A ⁻¹' S := by
    intro w hw
    have hh := (show halfQuad b w.ofLp ∈ Ioo 0 1 from hw).1
    rw [← hform] at hh
    exact (pos_of_mul_pos_right hh ht.le).le
  have hslab := ENNReal.ofReal_le_ofReal hsl
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hslab
  have happ (s : Set (EuclideanSpace ℝ (Fin (m+1)))) (hs : MeasurableSet s) :
      P s = white (Fin (m+1)) (toLp 2 ⁻¹' s) := by
    change stdGaussian _ s = _
    rw [← map_pi_eq_stdGaussian, Measure.map_apply (PiLp.volume_preserving_toLp _).measurable hs]
  have hpb : ENNReal.ofReal d ≤ P B := by
    rw [happ B hB]
    exact hslab
  let l := fun w : (EuclideanSpace ℝ (Fin (m+1))) => ENNReal.ofReal (exp (-(‖A w‖^2-‖w‖^2)/2))
  have hlow (w : (EuclideanSpace ℝ (Fin (m+1)))) (hw : w ∈ B) : ENNReal.ofReal (exp (-1)) ≤ l w := by
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hlt := (show halfQuad b w.ofLp ∈ Ioo 0 1 from hw).2
    linarith [hnorm w]
  have hI : ENNReal.ofReal (exp (-1))*P B ≤ ∫⁻ w in A ⁻¹' S, l w ∂P := by
    calc
      _ = ∫⁻ _ in B, ENNReal.ofReal (exp (-1)) ∂P := by simp
      _ ≤ ∫⁻ w in B, l w ∂P := setLIntegral_mono' hB hlow
      _ ≤ _ := lintegral_mono_set hsub
  have hfinal : ENNReal.ofReal (sqrt (∏ i, x i)) *
      (ENNReal.ofReal (exp (-1))*ENNReal.ofReal d) ≤ P S := by
    change _ ≤ stdGaussian _ S
    rw [gaussian_tilt_change A S hS, DeterminantUpper.rootMap_det]
    exact mul_le_mul_right ((mul_le_mul_right hpb _).trans hI) _
  rw [happ S hS, ← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (sqrt_nonneg _)] at hfinal
  have H := ENNReal.toReal_mono (measure_ne_top _ _) hfinal
  rw [ENNReal.toReal_ofReal (by positivity)] at H
  simpa only [mul_assoc, measureReal_def, S, preimage_ofPred_eq, WithLp.ofLp_toLp] using H

theorem tilted_halfspace_lower {m : ℕ} (a x : Fin (m+1) → ℝ) (t : ℝ)
    (ht : 0 < t) (hx : ∀ i, 0 < x i)
    (hrel : ∀ i, t*a i*x i = x i-1)
    (hsum : ∑ i, (x i-1) = 0) (hne : ∃ i, x i-1 ≠ 0) :
    sqrt (∏ i, x i) * exp (-1) * (0.014/(1+51*sqrt (∑ i, (x i-1)^2))) ≤
      (white (Fin (m+1))).real {g | 0 ≤ halfQuad a g} :=
  tilted_slab_mass a x t ht hx hrel _ (by positivity)
    (diagonal_slab (fun i => x i-1) hne hsum)

/-- Select the tilt from the zero weighted trace against positive target
diagonal entries. Every selected parameter and covariance is constructed. -/
theorem tilted_halfspace_exists {m : ℕ} (a y : Fin (m+1) → ℝ)
    (hy : ∀ i, 0 < y i) (hcenter : ∑ i, a i*y i = 0) (hs : ∑ i, a i < 0)
    (hy_sum : ∑ i, y i = (m+1:ℕ)) :
    ∃ t : ℝ, ∃ x : Fin (m+1) → ℝ, 0 < t ∧ (∀ i, 0 < x i) ∧
      (∀ i, x i = (1-t*a i)⁻¹) ∧
      (∑ i, x i = (m+1:ℕ)) ∧ (∑ i, y i/x i = (m+1:ℕ)) ∧
      sqrt (∏ i, x i) * exp (-1) * (0.014/(1+51*sqrt (∑ i, (x i-1)^2))) ≤
        (white (Fin (m+1))).real {g | 0 ≤ halfQuad a g} := by
  classical
  have hp : ∃ i, 0 < a i := by
    by_contra! h
    have hn : ∃ i, a i < 0 := by
      by_contra! hh
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hh i)]
    obtain ⟨i,hi⟩ := hn
    have hh := Finset.sum_neg' (s := Finset.univ)
      (f := fun j => a j*y j) (fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j) (hy j).le)
      ⟨i,Finset.mem_univ _,mul_neg_of_neg_of_pos hi (hy i)⟩
    linarith
  obtain ⟨t,ht,hd,_,htr⟩ := tilt_root a hs hp
  let x := fun i => (1-t*a i)⁻¹
  have hx (i) : 0 < x i := inv_pos.mpr (hd i)
  have hrel (i) : t*a i*x i = x i-1 := by
    unfold x
    field_simp [(hd i).ne']
    ring
  have hsum : ∑ i, (x i-1) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [show ∑ i, x i = _ from htr, sub_self]
  have hne : ∃ i, x i-1 ≠ 0 := by
    obtain ⟨i,hi⟩ := hp
    refine ⟨i, ?_⟩
    rw [← hrel i]
    exact (mul_pos (mul_pos ht hi) (hx i)).ne'
  have hyv : ∑ i, y i/x i = (m+1:ℕ) := by
    have he (i) : y i/x i = y i-t*(a i*y i) := by simp [x, div_eq_mul_inv]; ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hcenter, mul_zero, sub_zero, hy_sum]
  exact ⟨t,x,ht,hx,(fun _ => rfl),by simpa using htr,hyv,tilted_halfspace_lower a x t ht hx hrel hsum hne⟩

end
end MuonOutlier.QuadraticSmallBall

