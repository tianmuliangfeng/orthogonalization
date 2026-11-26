import MuonOutlier.GaussianDirection
import MuonOutlier.RadialMoments
import MuonOutlier.MatrixBlockObjective
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The independent Haar angle and Gaussian radius, atomlessness, and the
covariance of independently sampled radius–angle inputs. -/
namespace MuonOutlier.MatchedMatrix
open MeasureTheory ProbabilityTheory SphereGain GaussianDirection MatrixBlockObjective Set
open scoped ENNReal BigOperators
noncomputable section

def normalRadius {n : ℕ} (x : Input (Fin n)) := ‖x‖ / Real.sqrt n

private theorem joint_radial_integral (m : ℕ) {f : Space m → ℝ≥0∞} {g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x : Space m, f (direction x) * g ‖x‖ ∂stdGaussian (Space m)) =
      (∫⁻ z : Direction (m+1), f z.val ∂surface (m+1)) *
        ∫⁻ r : Ioi (0:ℝ), radialWeight (m+1) r.val * g r.val ∂Measure.volumeIoiPow m := by
  rw [standard_radial_density]
  calc
    _ = ∫⁻ x : Space m, radialWeight (m+1) ‖x‖ * (f (direction x) * g ‖x‖) :=
      lintegral_withDensity_eq_lintegral_mul volume
        (show Measurable (fun x : Space m => radialWeight (m+1) ‖x‖) from
          (measurable_radialWeight _).comp continuous_norm.measurable)
        (show Measurable (fun x : Space m => f (direction x) * g ‖x‖) from
          (hf.comp (direction_measurable m)).mul (hg.comp continuous_norm.measurable))
    _ = ∫⁻ x : Space m, f (direction x)*(radialWeight (m+1) ‖x‖*g ‖x‖) :=
      lintegral_congr (fun _ => by ac_rfl)
    _ = _ := separate_radial m hf ((measurable_radialWeight _).mul hg)

private theorem direction_norm_factor (m : ℕ) {f : Space m → ℝ≥0∞} {g : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ x : Space m, f (direction x) * g ‖x‖ ∂stdGaussian (Space m)) =
      (∫⁻ x : Space m, f (direction x) ∂stdGaussian (Space m)) *
        ∫⁻ x : Space m, g ‖x‖ ∂stdGaussian (Space m) := by
  let S := (surface (m+1)) univ
  let R := ∫⁻ r : Ioi (0:ℝ), radialWeight (m+1) r.val ∂Measure.volumeIoiPow m
  let Sf := ∫⁻ z : Direction (m+1), f z.val ∂surface (m+1)
  let Rg := ∫⁻ r : Ioi (0:ℝ), radialWeight (m+1) r.val*g r.val ∂Measure.volumeIoiPow m
  have h1 : S*R=1 := by simpa [S,R] using (gaussian_radial_integral m (f:=fun _ => 1) measurable_const).symm
  have h2 : (∫⁻ x : Space m, f (direction x) ∂stdGaussian (Space m))=Sf*R :=
    gaussian_radial_integral m hf
  have h3 : (∫⁻ x : Space m, g ‖x‖ ∂stdGaussian (Space m))=S*Rg := by
    simpa [S,Rg] using joint_radial_integral m (f := fun _ => 1) measurable_const hg
  rw [joint_radial_integral m hf hg,h2,h3]
  change Sf*Rg = (Sf*R)*(S*Rg)
  rw [show (Sf*R)*(S*Rg)=(S*R)*(Sf*Rg) by ac_rfl,h1,one_mul]

/-- The standard normal direction is independent of the normalized radius. -/
theorem gaussian_direction_indep (m : ℕ) :
    IndepFun (@direction m) (@normalRadius (m+1)) (stdGaussian (Space m)) := by
  have hind : IndepFun (@direction m) (fun x : Space m => ‖x‖) (stdGaussian (Space m)) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    let f := A.indicator (fun _ => (1:ℝ≥0∞))
    let g := B.indicator (fun _ => (1:ℝ≥0∞))
    have h := direction_norm_factor m (f:=f) (g:=g) (measurable_const.indicator hA)
      (measurable_const.indicator hB)
    have hf (x : Space m) : f (direction x) = (direction ⁻¹' A).indicator (fun _ => (1:ℝ≥0∞)) x := rfl
    have hg (x : Space m) : g ‖x‖ = ((fun y : Space m => ‖y‖) ⁻¹' B).indicator (fun _ => (1:ℝ≥0∞)) x := rfl
    simp_rw [hf,hg] at h
    have he (x : Space m) :
        (direction ⁻¹' A).indicator (fun _ => (1:ℝ≥0∞)) x *
          ((fun y : Space m => ‖y‖) ⁻¹' B).indicator (fun _ => (1:ℝ≥0∞)) x =
        ((direction ⁻¹' A) ∩ ((fun y : Space m => ‖y‖) ⁻¹' B)).indicator (fun _ => (1:ℝ≥0∞)) x := by
      by_cases h₁ : direction x∈A <;> by_cases h₂ : ‖x‖∈B <;> simp [Set.indicator, h₁,h₂]
    simp_rw [he] at h
    simpa [lintegral_indicator, (direction_measurable m) hA,continuous_norm.measurable hB,
      ((direction_measurable m) hA).inter (continuous_norm.measurable hB)] using h
  exact hind.comp measurable_id (show Measurable (fun x : ℝ => x/Real.sqrt (m+1 : ℕ)) by fun_prop)

/-- The Gaussian radius–angle product reconstructs the Gaussian vector
divided by √n, including at the origin. -/
theorem gaussian_reconstruction (m : ℕ) (x : Space m) :
    normalRadius x • direction x = (Real.sqrt (m+1 : ℕ))⁻¹ • x := by
  by_cases h : x=0
  · simp [h,direction,normalRadius]
  · have hz : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr h
    rw [normalRadius,direction,smul_smul]
    congr 1
    field_simp

/-- Every level set of the Gaussian radius is null. -/
theorem gaussian_radius_atomless (m : ℕ) (r : ℝ) :
    (stdGaussian (Space m)).map normalRadius {r}=0 := by
  have hpos : 0 < Real.sqrt (m+1 : ℕ) := by positivity
  rw [Measure.map_apply (show Measurable (@normalRadius (m+1)) by unfold normalRadius; fun_prop)
    (measurableSet_singleton _), standard_radial_density]
  apply withDensity_absolutelyContinuous
  have he : normalRadius ⁻¹' ({r} : Set ℝ) =
      Metric.sphere (0 : Space m) (r*Real.sqrt (m+1 : ℕ)) := by
    ext x
    change ‖x‖/Real.sqrt (m+1 : ℕ)=r ↔ _
    rw [div_eq_iff hpos.ne', Metric.mem_sphere,dist_zero_right]
  rw [he,Measure.addHaar_sphere]

/-- Each Haar coordinate has zero mean by the antipodal symmetry. -/
theorem sphere_coordinate_mean {n : ℕ} [NeZero n] (i : Fin n) :
    (∫ z, coord i z ∂uniformSphere n)=0 := by
  let e : Ortho n := LinearIsometryEquiv.neg ℝ
  have h := uniformSphere_rotationInvariant e (coord i) (coord_continuous i)
  have hneg (z : Direction n) : coord i (rotate e z) = -coord i z := rfl
  simp_rw [hneg,integral_neg] at h
  linarith

/-- Covariance of the product-law input Rζ in the ambient coordinate basis. -/
theorem product_input_cov {n : ℕ} [NeZero n] (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (h₂ : (∫ r, r^2 ∂ρ)=1) (i j : Fin n) :
    covariance (fun x : ℝ × Direction n => x.1*coord i x.2)
      (fun x => x.1*coord j x.2) (ρ.prod (uniformSphere n)) =
      if i=j then (n:ℝ)⁻¹ else 0 := by
  have hm (k : Fin n) : (∫ x : ℝ × Direction n, x.1*coord k x.2 ∂ρ.prod (uniformSphere n)) = 0 := by
    rw [integral_prod_mul (fun r : ℝ => r) (coord k),sphere_coordinate_mean,mul_zero]
  rw [covariance,hm,hm]
  simp only [sub_zero]
  have he (x : ℝ × Direction n) : (x.1*coord i x.2)*(x.1*coord j x.2) =
      x.1^2*(coord i x.2*coord j x.2) := by ring
  simp_rw [he]
  rw [integral_prod_mul (fun r : ℝ => r^2) (fun z => coord i z*coord j z),h₂,one_mul]
  exact isotropic_of_rotationInvariant _ uniformSphere_rotationInvariant i j


/-- The law of the normalized radius in the ambient Gaussian model. -/
def gaussianRadialLaw (n : ℕ) : Measure ℝ := (stdGaussian (Input (Fin n))).map normalRadius

/-- The first marginal in H.1 is uniform on the specified real interval. -/
def meanRadius (n : ℕ) := ∫ x : Fin n → ℝ, RadialMoments.gaussianRadius x ∂RadialMoments.standardProduct n
def uniformRadialLaw (n : ℕ) := RadialMoments.uniformShell (meanRadius n) (RadialMoments.halfWidth (meanRadius n))

theorem gaussianRadialLaw_eq (n : ℕ) : gaussianRadialLaw n =
    (RadialMoments.standardProduct n).map RadialMoments.gaussianRadius := by
  rw [gaussianRadialLaw,← map_pi_eq_stdGaussian,Measure.map_map
    (show Measurable (@normalRadius n) by unfold normalRadius; fun_prop) (by fun_prop)]
  rfl

/-- Reconstruct the ambient scaled Gaussian using independent draws from
the two concrete marginal laws. -/
theorem independent_product_reconstruction (m : ℕ) :
    ((gaussianRadialLaw (m+1)).prod (ambientSphere (m+1))).map
        (fun p : ℝ × Space m => p.1 • p.2) =
      (stdGaussian (Space m)).map (fun g => (Real.sqrt (m+1 : ℕ))⁻¹ • g) := by
  let μ := stdGaussian (Space m)
  have hρ : Measurable (@normalRadius (m+1)) := by unfold normalRadius; fun_prop
  have h := (gaussian_direction_indep m).symm.map_prod_eq_prod_map_map hρ.aemeasurable
    (direction_measurable m).aemeasurable
  rw [standard_direction_uniform] at h
  change (μ.map fun x => (normalRadius x,direction x)) = (μ.map normalRadius).prod (ambientSphere (m+1)) at h
  change ((μ.map normalRadius).prod (ambientSphere (m+1))).map _ = _
  rw [← h,Measure.map_map (by fun_prop) (hρ.prodMk (direction_measurable m))]
  congr 1
  funext g
  exact gaussian_reconstruction m g

theorem radial_second (n : ℕ) (hn : 0<n) :
    (∫ r, r^2 ∂gaussianRadialLaw n) = 1 := by
  rw [gaussianRadialLaw_eq,integral_map
    (show Measurable (@RadialMoments.gaussianRadius n) by unfold RadialMoments.gaussianRadius; fun_prop).aemeasurable
    (by fun_prop)]
  exact RadialMoments.gaussian_second n hn

/-- Concrete first two moments and variances of both radius laws. -/
theorem equal_radial_moments {n : ℕ} (hn : 0<n) :
    (∫ r, r ∂uniformRadialLaw n) = ∫ r, r ∂gaussianRadialLaw n ∧
    (∫ r, r^2 ∂uniformRadialLaw n) = ∫ r, r^2 ∂gaussianRadialLaw n ∧
    variance id (uniformRadialLaw n) = variance id (gaussianRadialLaw n) := by
  have hm : Measurable (@RadialMoments.gaussianRadius n) := by unfold RadialMoments.gaussianRadius; fun_prop
  have h := RadialMoments.matched_radial_moments n hn
  rw [gaussianRadialLaw_eq,integral_map hm.aemeasurable (by fun_prop),integral_map hm.aemeasurable (by fun_prop),
    variance_map aemeasurable_id hm.aemeasurable]
  exact h

end
end MuonOutlier.MatchedMatrix

