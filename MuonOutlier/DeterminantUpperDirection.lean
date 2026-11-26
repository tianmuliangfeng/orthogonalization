import MuonOutlier.SphereEllipsoid
import Mathlib.Analysis.Normed.Module.Normalize

/-! Eventwise radial integration under an invertible linear map. -/
namespace MuonOutlier.DeterminantUpper
open MeasureTheory Set Metric SphereGain SphereEllipsoid
open scoped ENNReal Pointwise BigOperators
noncomputable section

variable {m : ℕ}

/-- Direction of the linear image of a point of the unit sphere. -/
def angular (A : Space m ≃L[ℝ] Space m) (z : Direction (m+1)) : Direction (m+1) :=
  ⟨‖A z.val‖⁻¹ • A z.val, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (image_norm_pos A z)),
      inv_mul_cancel₀ (image_norm_pos A z).ne'])⟩

theorem angular_continuous (A : Space m ≃L[ℝ] Space m) : Continuous (angular A) :=
  ((((A.continuous.comp continuous_subtype_val).norm.inv₀
    (fun z => (image_norm_pos A z).ne')).smul (A.continuous.comp continuous_subtype_val))).subtype_mk _

def cone (E : Set (Direction (m+1))) : Set (Space m) :=
  Ioo (0:ℝ) 1 • (Subtype.val '' E)

/-- Membership in a spherical sector can be tested in polar coordinates. -/
theorem image_in_cone (A : Space m ≃L[ℝ] Space m) (E : Set (Direction (m+1)))
    (z : Direction (m+1)) (r : ℝ) (hr : 0 < r) :
    A (r • z.val) ∈ cone E ↔ angular A z ∈ E ∧ r < ‖A z.val‖⁻¹ := by
  have hnorm := image_norm_pos A z
  constructor
  · rintro ⟨s, hs, _, ⟨y, hy, rfl⟩, heq⟩
    rw [map_smul] at heq
    have hradius := congrArg norm heq
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1, abs_of_pos hr,
      mem_sphere_zero_iff_norm.mp y.property, mul_one] at hradius
    have hy' : angular A z = y := by
      apply Subtype.ext
      change ‖A z.val‖⁻¹ • A z.val = y.val
      have he := congrArg (fun v : Space m => s⁻¹ • v) heq
      simp only [smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul] at he
      rw [he]
      congr 1
      rw [hradius]
      field_simp
    refine ⟨hy' ▸ hy, ?_⟩
    rw [inv_eq_one_div, lt_div_iff₀ hnorm, ← hradius]
    exact hs.2
  · rintro ⟨hE,hlt⟩
    rw [inv_eq_one_div, lt_div_iff₀ hnorm] at hlt
    refine ⟨r*‖A z.val‖, ⟨mul_pos hr hnorm,hlt⟩, _, ⟨angular A z,hE,rfl⟩, ?_⟩
    change (r * ‖A z.val‖) • (‖A z.val‖⁻¹ • A z.val) = A (r • z.val)
    rw [map_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hnorm.ne', mul_one]

/-- The mass of an ambient inverse sector from product polar measure. -/
theorem sector_radial (A : Space m ≃L[ℝ] Space m) (E : Set (Direction (m+1)))
    (hE : MeasurableSet E) :
    volume (A ⁻¹' cone E) =
      ∫⁻ z in (angular A ⁻¹' E), ENNReal.ofReal ((‖A z.val‖⁻¹)^(m+1) / (m+1 : ℕ))
          ∂surface (m+1) := by
  let polar := homeomorphUnitSphereProd (Space m)
  let s : Set (Direction (m+1) × Ioi (0:ℝ)) :=
    {w | angular A w.1 ∈ E ∧ w.2.val < ‖A w.1.val‖⁻¹}
  have hE' : MeasurableSet (angular A ⁻¹' E) := (angular_continuous A).measurable hE
  have hinv : Continuous (fun z : Direction (m+1) => ‖A z.val‖⁻¹) :=
    (A.continuous.comp continuous_subtype_val).norm.inv₀ (fun z => (image_norm_pos A z).ne')
  have hs : MeasurableSet s := (hE'.preimage measurable_fst).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) (hinv.comp continuous_fst)).measurableSet
  have hp := (volume : Measure (Space m)).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (Space m) = m+1 := by simp [Space]
  rw [hdim, Nat.add_sub_cancel] at hp
  have hmass : ((surface (m+1)).prod (Measure.volumeIoiPow m)) s = volume (A ⁻¹' cone E) := by
    change ((volume : Measure (Space m)).toSphere.prod _) s = _
    rw [← hp.map_eq, (homeomorphUnitSphereProd (Space m)).measurableEmbedding.map_apply,
      comap_subtype_coe_apply (measurableSet_singleton _).compl]
    have heq : (Subtype.val '' (polar ⁻¹' s)) = (A ⁻¹' cone E) \ {0} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨?_, y.property⟩
        change A y.val ∈ cone E
        have h := (image_in_cone A E (polar y).1 (polar y).2 (polar y).2.property).mpr hy
        rw [← homeomorphUnitSphereProd_symm_apply_coe] at h
        simpa [polar] using h
      · rintro ⟨hx, hx0⟩
        let y : ({0}ᶜ : Set (Space m)) := ⟨x,hx0⟩
        refine ⟨y, ?_, rfl⟩
        apply (image_in_cone A E (polar y).1 (polar y).2 (polar y).2.property).mp
        rw [← homeomorphUnitSphereProd_symm_apply_coe]
        simpa [polar, y] using hx
    change volume (Subtype.val '' (polar ⁻¹' s)) = _
    rw [heq, measure_sdiff_null (measure_singleton _)]
  rw [← hmass, Measure.prod_apply hs, ← lintegral_indicator hE']
  apply lintegral_congr
  intro z
  by_cases hz : angular A z ∈ E
  · have hsec : Prod.mk z ⁻¹' s = Iio (⟨‖A z.val‖⁻¹, inv_pos.mpr (image_norm_pos A z)⟩ : Ioi (0:ℝ)) := by
      ext r
      change (angular A z ∈ E ∧ r.val < _) ↔ r.val < _
      simp [hz]
    have hh : z ∈ angular A ⁻¹' E := hz
    rw [hsec, Measure.volumeIoiPow_apply_Iio, indicator_of_mem hh]
    simp
  · have hsec : Prod.mk z ⁻¹' s = ∅ := by ext r; simp [s, hz]
    have hh : z ∉ angular A ⁻¹' E := hz
    rw [hsec, measure_empty, indicator_of_notMem hh]

/-- Equation (B.2's change of variables), with the determinant of A and
the weight ‖Ay‖⁻ⁿ, on the normalized Haar sphere. -/
theorem uniform_angular_change (A : Space m ≃L[ℝ] Space m) (E : Set (Direction (m+1)))
    (hE : MeasurableSet E) :
    uniformSphere (m+1) E = ENNReal.ofReal |LinearMap.det (A : Space m →ₗ[ℝ] Space m)| *
      ∫⁻ z in angular A ⁻¹' E, ENNReal.ofReal ((‖A z.val‖⁻¹)^(m+1))
        ∂uniformSphere (m+1) := by
  let n := m+1
  let w := fun z : Direction (m+1) => ENNReal.ofReal ((‖A z.val‖⁻¹)^(m+1))
  let d := |LinearMap.det (A : Space m →ₗ[ℝ] Space m)|
  have hd : 0 < d := abs_pos.mpr (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero
  have hpos : (0:ℝ) < (m+1 : ℕ) := by positivity
  have h := sector_radial A E hE
  simp_rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul] at h
  change volume (A ⁻¹' cone E) = ∫⁻ z in angular A ⁻¹' E, ((n : ℝ≥0∞)⁻¹) * w z ∂surface (m+1) at h
  rw [lintegral_const_mul' _ _ (by simp [n]), Measure.addHaar_preimage_continuousLinearEquiv] at h
  have hinv : |LinearMap.det (A.symm : Space m →ₗ[ℝ] Space m)| = d⁻¹ := by
    change |LinearMap.det (A.toLinearEquiv.symm : Space m →ₗ[ℝ] Space m)| = d⁻¹
    rw [LinearEquiv.det_coe_symm, abs_inv]
  rw [hinv, ENNReal.ofReal_inv_of_pos hd] at h
  have hs := congrArg (fun k : ℝ≥0∞ => (ENNReal.ofReal d * (n:ℝ≥0∞)) * k) h
  have h1 : ENNReal.ofReal d * (ENNReal.ofReal d)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hd) ENNReal.ofReal_ne_top
  have h2 : (n:ℝ≥0∞) * (n:ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp [n]) (by simp)
  rw [show ∀ (a b c e : ℝ≥0∞), (a*b)*(c*e)=(a*c)*(b*e) by intros; ac_rfl, h1, one_mul] at hs
  rw [show ∀ (a b c e : ℝ≥0∞), (a*b)*(c*e)=a*((b*c)*e) by intros; ac_rfl, h2, one_mul] at hs
  have hass : surface (m+1) E = ENNReal.ofReal d * ∫⁻ z in angular A ⁻¹' E, w z ∂surface (m+1) := by
    change (volume : Measure (Space m)).toSphere E = _
    rw [Measure.toSphere_apply' _ hE]
    simpa [Space, n, cone] using hs
  change uniformSphere (m+1) E = ENNReal.ofReal d * ∫⁻ z in angular A ⁻¹' E, w z ∂uniformSphere (m+1)
  rw [uniformSphere, Measure.smul_apply, Measure.restrict_smul, lintegral_smul_measure]
  simp only [smul_eq_mul, hass]
  ac_rfl


end
end MuonOutlier.DeterminantUpper
