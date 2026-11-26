import MuonOutlier.SphereGain
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Integration of radial sections of a linear ellipsoid. -/
namespace MuonOutlier.SphereEllipsoid
open SphereGain MeasureTheory Set Metric
open scoped ENNReal Pointwise BigOperators
noncomputable section

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))

theorem image_norm_pos {m : ℕ} (A : Space m ≃L[ℝ] Space m) (z : Direction (m+1)) :
    0 < ‖A z.val‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hz : z.val = 0 := A.injective (h.trans A.map_zero.symm)
  have h1 := mem_sphere_zero_iff_norm.mp z.property
  simp [hz] at h1

/-- Integrating the radial sections of the ellipsoid gives its volume.
The origin, omitted by the polar homeomorphism, has zero ambient measure. -/
theorem ellipsoid_raw (m : ℕ) (A : Space m ≃L[ℝ] Space m) :
    (∫ z : Direction (m+1), (‖A z.val‖⁻¹)^(m+1) / (m+1 : ℕ) ∂surface (m+1)) =
      volume.real (A ⁻¹' ball 0 1) := by
  let U : Set (Space m) := A ⁻¹' ball 0 1
  let polar := homeomorphUnitSphereProd (Space m)
  let s := (fun p => (polar.symm p).val) ⁻¹' U
  have hdim : Module.finrank ℝ (Space m) = m+1 := by simp [Space]
  have hms : MeasurableSet s :=
    ((isOpen_ball.preimage A.continuous).preimage
      (continuous_subtype_val.comp polar.symm.continuous)).measurableSet
  have hp := (volume : Measure (Space m)).measurePreserving_homeomorphUnitSphereProd
  rw [hdim, Nat.add_sub_cancel] at hp
  have hmass : ((surface (m+1)).prod (Measure.volumeIoiPow m)) s = volume U := by
    change ((volume : Measure (Space m)).toSphere.prod _) s = _
    rw [← hp.map_eq, (homeomorphUnitSphereProd (Space m)).measurableEmbedding.map_apply,
      comap_subtype_coe_apply (measurableSet_singleton _).compl]
    have heq : (Subtype.val '' (polar ⁻¹' s)) = U \ {0} := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨?_, z.property⟩
        change (polar.symm (polar z)).val ∈ U at hz
        simpa using hz
      · rintro ⟨hy, hy0⟩
        refine ⟨⟨y, hy0⟩, ?_, rfl⟩
        change (polar.symm (polar ⟨y, hy0⟩)).val ∈ U
        simpa using hy
    rw [heq, measure_sdiff_null (measure_singleton _)]
  have hsection (z : Direction (m+1)) :
      Prod.mk z ⁻¹' s = Iio (⟨‖A z.val‖⁻¹, inv_pos.mpr (image_norm_pos A z)⟩ : Ioi (0:ℝ)) := by
    ext r
    change ‖A ((homeomorphUnitSphereProd (Space m)).symm (z,r)).val - 0‖ < 1 ↔ r.val < ‖A z.val‖⁻¹
    rw [sub_zero, homeomorphUnitSphereProd_symm_apply_coe, map_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos r.property, inv_eq_one_div, lt_div_iff₀ (image_norm_pos A z)]
  rw [Measure.prod_apply hms] at hmass
  simp_rw [hsection, Measure.volumeIoiPow_apply_Iio] at hmass
  have hcont : Continuous (fun z : Direction (m+1) => (‖A z.val‖⁻¹)^(m+1) / (m+1 : ℕ)) := by
    exact ((((A.continuous.comp continuous_subtype_val).norm.inv₀ (fun z => (image_norm_pos A z).ne')).pow _).div_const _)
  have hfinite : IsFiniteMeasure (surface (m+1)) := by unfold surface; infer_instance
  have hint := hcont.integrable_of_hasCompactSupport (μ := surface (m+1))
    (HasCompactSupport.of_compactSpace _)
  have hnon : 0 ≤ᵐ[surface (m+1)] (fun z : Direction (m+1) => (‖A z.val‖⁻¹)^(m+1) / (m+1 : ℕ)) :=
    Filter.Eventually.of_forall (fun z => by dsimp; positivity)
  have h0 := ofReal_integral_eq_lintegral_ofReal hint hnon
  change _ = (volume U).toReal
  rw [← hmass]
  have he := congrArg ENNReal.toReal h0
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnon)] at he
  simpa using he

/-- The normalized spherical average of the n-th power of the ellipsoid's
radial function equals its volume relative to the unit ball. -/
theorem ellipsoid_uniform (m : ℕ) (A : Space m ≃L[ℝ] Space m) :
    (∫ z : Direction (m+1), (‖A z.val‖⁻¹)^(m+1) ∂uniformSphere (m+1)) =
      |LinearMap.det (A.symm : Space m →ₗ[ℝ] Space m)| := by
  let d := |LinearMap.det (A.symm : Space m →ₗ[ℝ] Space m)|
  let H := fun z : Direction (m+1) => (‖A z.val‖⁻¹)^(m+1)
  have hball : volume.real (A ⁻¹' ball 0 1) = d * volume.real (ball (0 : Space m) 1) := by
    simp only [measureReal_def, Measure.addHaar_preimage_continuousLinearEquiv, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _), d]
  have hraw := ellipsoid_raw m A
  rw [integral_div, hball] at hraw
  have hn : (0 : ℝ) < (m+1 : ℕ) := by positivity
  have hmass : (surface (m+1)).real univ = ((m+1 : ℕ) : ℝ) * volume.real (ball (0 : Space m) 1) := by
    simp [surface, Space]
  have hrel : (∫ z, H z ∂surface (m+1)) = d * (surface (m+1)).real univ := by
    rw [hmass]
    simpa [H, mul_assoc, mul_comm, mul_left_comm] using (div_eq_iff hn.ne').mp hraw
  have hone : (∫ _ : Direction (m+1), (1 : ℝ) ∂uniformSphere (m+1)) = 1 := by simp
  rw [uniformSphere, integral_smul_measure, integral_const, smul_eq_mul, smul_eq_mul,
    mul_one] at hone
  change (∫ z, H z ∂uniformSphere (m+1)) = d
  rw [uniformSphere, integral_smul_measure, smul_eq_mul, hrel, mul_left_comm, hone, mul_one]

/-- Coordinate multiplier in the fixed orthonormal input basis. -/
def diagMap {m : ℕ} (b : Fin (m+1) → ℝ) : Space m →ₗ[ℝ] Space m :=
  Matrix.toEuclideanLin (Matrix.diagonal b)

theorem diagMap_apply {m : ℕ} (b : Fin (m+1) → ℝ) (x : Space m) (i : Fin (m+1)) :
    (diagMap b x) i = b i * x i := by
  change ((Matrix.diagonal b).mulVec x.ofLp) i = _
  exact Matrix.mulVec_diagonal b x.ofLp i

/-- Compute the determinant in the same orthonormal basis as the quadratic form. -/
theorem diagMap_det {m : ℕ} (b : Fin (m+1) → ℝ) : LinearMap.det (diagMap b) = ∏ i, b i := by
  simp [diagMap, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- Integrating the inverse power of the quadratic form for any positive
diagonal normalized spectrum. Both sides refer to the canonical sphere.
This is the integral identity in the lower-bound proof of Theorem B.2. -/
theorem uniform_diag_inverse_power (m : ℕ) (t : Fin (m+1) → ℝ) (ht : ∀ i, 0 < t i) :
    (∫ z : Direction (m+1), (∑ i, (coord i z)^2 / t i)^(-(((m+1 : ℕ) : ℝ)/2))
        ∂uniformSphere (m+1)) = Real.sqrt (∏ i, t i) := by
  let b := fun i => Real.sqrt (t i)
  have hb (i : Fin (m+1)) : 0 < b i := Real.sqrt_pos.mpr (ht i)
  let A := (LinearEquiv.ofLinearMap (diagMap (fun i => (b i)⁻¹)) (diagMap b)
    (by
      apply LinearMap.ext
      intro v
      ext i
      simp [diagMap_apply, (hb _).ne'])
    (by
      apply LinearMap.ext
      intro v
      ext i
      simp [diagMap_apply, (hb _).ne'])).toContinuousLinearEquiv
  have hinv : (A.symm : Space m →ₗ[ℝ] Space m) = diagMap b := rfl
  have map_i (z : Direction (m+1)) (i : Fin (m+1)) :
      (A z.val) i = (b i)⁻¹ * coord i z := diagMap_apply _ _ _
  have hquad (z : Direction (m+1)) :
      ‖A z.val‖^2 = ∑ i, (coord i z)^2 / t i := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_i, mul_pow, inv_pow, show b i ^ 2 = t i from Real.sq_sqrt (ht i).le]
    ring
  have hpow (z : Direction (m+1)) :
      (∑ i, (coord i z)^2 / t i)^(-(((m+1 : ℕ):ℝ)/2)) = (‖A z.val‖⁻¹)^(m+1) := by
    rw [← hquad, ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
    rw [show (2 : ℝ) * (-(((m+1 : ℕ) : ℝ)/2)) = -((m+1 : ℕ):ℝ) by ring,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, inv_pow]
  simp_rw [hpow]
  rw [ellipsoid_uniform, hinv, diagMap_det, abs_of_pos (Finset.prod_pos (fun i _ => hb i)),
    Real.sqrt_prod _ (fun i _ => (ht i).le)]

end
end MuonOutlier.SphereEllipsoid
