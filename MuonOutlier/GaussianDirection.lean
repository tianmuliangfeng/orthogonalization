import MuonOutlier.SphereEllipsoid
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Integral.Pi

/-! The normalized direction of a standard Gaussian has precisely the
normalized Haar surface measure used in the one-step objective. -/
namespace MuonOutlier.GaussianDirection
open MeasureTheory ProbabilityTheory Set WithLp SphereGain
open scoped ENNReal NNReal
noncomputable section

def radialWeight (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹ ^ n * Real.exp (-(r^2)/2))

theorem measurable_radialWeight (n : ℕ) : Measurable (radialWeight n) := by
  unfold radialWeight
  fun_prop

theorem product_gaussian_density (n : ℕ) :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
    (volume : Measure (Fin n → ℝ)).withDensity
      (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), volume_pi, Measure.restrict_pi_pi]
  let μ := fun i => (volume : Measure ℝ).restrict (s i)
  have hfi : Integrable (fun x : Fin n → ℝ => ∏ i, gaussianPDFReal 0 1 (x i)) (Measure.pi μ) :=
    Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal 0 1).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (ae_of_all _ (fun x => Finset.prod_nonneg
    (fun i _ => gaussianPDFReal_nonneg 0 1 (x i)))), integral_fintype_prod_eq_prod (fun _ : Fin n => gaussianPDFReal 0 1)]
  simp_rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg 0 1))

theorem radial_weight_coordinates (n : ℕ) (x : Fin n → ℝ) :
    ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) = radialWeight n ‖toLp 2 x‖ := by
  unfold radialWeight
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq]
  congr 2
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

theorem standard_radial_density (n : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) =
      volume.withDensity (fun x => radialWeight n ‖x‖) := by
  rw [← map_pi_eq_stdGaussian, product_gaussian_density]
  ext S hS
  have h := PiLp.volume_preserving_toLp (Fin n)
  rw [Measure.map_apply h.measurable hS, withDensity_apply _ (h.measurable hS), withDensity_apply _ hS]
  simp_rw [radial_weight_coordinates]
  exact h.setLIntegral_comp_preimage hS ((measurable_radialWeight n).comp continuous_norm.measurable)

abbrev Space (m : ℕ) := EuclideanSpace ℝ (Fin (m+1))

def direction {m : ℕ} (x : Space m) : Space m := ‖x‖⁻¹ • x

theorem direction_measurable (m : ℕ) : Measurable (@direction m) :=
  continuous_norm.measurable.inv.smul measurable_id

/-- Polar integration factors angular observables and radial densities. -/
theorem separate_radial (m : ℕ) {f : Space m → ℝ≥0∞} {w : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hw : Measurable w) :
    (∫⁻ x : Space m, f (direction x) * w ‖x‖) =
      (∫⁻ z : Direction (m+1), f z.val ∂surface (m+1)) *
        ∫⁻ r : Ioi (0:ℝ), w r.val ∂Measure.volumeIoiPow m := by
  have hp := (volume : Measure (Space m)).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ (Space m) = m+1 := by simp [Space]
  rw [hdim, Nat.add_sub_cancel] at hp
  let test := fun p : Direction (m+1) × Ioi (0:ℝ) => f p.1.val * w p.2.val
  have hm : Measurable test := (hf.comp (measurable_subtype_coe.comp measurable_fst)).mul
    (hw.comp (measurable_subtype_coe.comp measurable_snd))
  calc
    _ = ∫⁻ x : ({(0 : Space m)}ᶜ : Set (Space m)), f (direction x.val) * w ‖x.val‖
        ∂(volume.comap Subtype.val) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl
        (fun x : Space m => f (direction x) * w ‖x‖), restrict_compl_singleton]
    _ = ∫⁻ p, test p ∂(surface (m+1)).prod (Measure.volumeIoiPow m) := by
      simpa [test, direction, surface, Space, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe] using hp.lintegral_comp hm
    _ = _ := lintegral_prod_mul (hf.comp measurable_subtype_coe).aemeasurable
      (hw.comp measurable_subtype_coe).aemeasurable

theorem gaussian_radial_integral (m : ℕ) {f : Space m → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f (direction x) ∂stdGaussian (Space m)) =
      (∫⁻ z : Direction (m+1), f z.val ∂surface (m+1)) *
        ∫⁻ r : Ioi (0:ℝ), radialWeight (m+1) r.val ∂Measure.volumeIoiPow m := by
  rw [standard_radial_density]
  calc
    _ = ∫⁻ x : Space m, radialWeight (m+1) ‖x‖ * f (direction x) := by
      exact lintegral_withDensity_eq_lintegral_mul volume
        (show Measurable (fun x : Space m => radialWeight (m+1) ‖x‖) from
          (measurable_radialWeight (m+1)).comp continuous_norm.measurable)
        (show Measurable (fun x : Space m => f (direction x)) from hf.comp (direction_measurable m))
    _ = ∫⁻ x : Space m, f (direction x) * radialWeight (m+1) ‖x‖ :=
      lintegral_congr (fun _ => mul_comm ..)
    _ = _ := separate_radial m hf (measurable_radialWeight (m+1))

/-- Pushforward identity in the ambient space. The total definition of
direction sends the Gaussian-null origin to zero. -/
theorem standard_direction_uniform (m : ℕ) :
    (stdGaussian (Space m)).map direction =
      (uniformSphere (m+1)).map (fun z => z.val) := by
  let c := ∫⁻ r : Ioi (0:ℝ), radialWeight (m+1) r.val ∂Measure.volumeIoiPow m
  have hprod : surface (m+1) univ * c = 1 := by
    simpa [c] using (gaussian_radial_integral m (f:=fun _ => 1) measurable_const).symm
  have hc : c = (surface (m+1) univ)⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm ..).trans hprod)
  ext S hS
  let f := S.indicator (fun _ => (1:ℝ≥0∞))
  have hi := gaussian_radial_integral m (f:=f) (measurable_const.indicator hS)
  change (∫⁻ x, f (direction x) ∂stdGaussian (Space m)) = (∫⁻ z, f z.val ∂surface (m+1))*c at hi
  rw [hc] at hi
  rw [Measure.map_apply (direction_measurable m) hS, Measure.map_apply measurable_subtype_coe hS]
  change _ = (surface (m+1) univ)⁻¹ * surface (m+1) (Subtype.val ⁻¹' S)
  rw [mul_comm]
  simpa [f, ← indicator_comp_right, lintegral_indicator, hS.preimage (direction_measurable m),
    hS.preimage measurable_subtype_coe, Function.comp_def] using hi

end
end MuonOutlier.GaussianDirection
