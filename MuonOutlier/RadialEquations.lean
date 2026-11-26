import MuonOutlier.StationaryEquations
import MuonOutlier.FiniteKinkEvents
import MuonOutlier.RadialTails

/-! The block and common-ray equations of Appendix H and their separate optimal values. -/
namespace MuonOutlier.FiniteStationarity
open MeasureTheory Real Filter Set WithLp
open scoped BigOperators Topology
noncomputable section
variable {J Ω : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Ω]

def radialGain (μ : Measure Ω) (U : Ω → J → ℝ) (R : Ω → ℝ) (s : J → ℝ) (B : ℝ) (x : J → ℝ) :=
  ∑ j, s j*x j - B*∫ z,max (R z*radius (U z) x-1) 0 ∂μ

theorem block_conditions (μ : Measure Ω) [IsProbabilityMeasure μ] (U : Ω → J → ℝ) (R : Ω → ℝ)
    (hU : ∀ j, Measurable (fun z => U z j)) (hu : ∀ᵐ z ∂μ, ∀ j, U z j ∈ Icc 0 1)
    (hR : Measurable R) (hi : Integrable R μ) (hr : ∀ᵐ z ∂μ, 0≤R z)
    (s x : J → ℝ) {B : ℝ} (hB : 0≤B) (hk : ∀ᵐ z ∂μ, R z*radius (U z) x ≠ 1) :
    let eqs := ∀ j, s j=B*x j*∫ z in {z | 1<R z*radius (U z) x}, R z*U z j/radius (U z) x ∂μ
    (IsLocalMax (radialGain μ U R s B) x ↔ eqs) ∧
      (eqs → (∀ y, radialGain μ U R s B y ≤ radialGain μ U R s B x) ∧
        radialGain μ U R s B x = B*μ.real {z | 1<R z*radius (U z) x}) := by
  let W z j := R z • weightBasis (U z) j
  have hw j : Measurable (fun z => W z j) := by
    apply hR.smul
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    apply measurable_pi_iff.mpr
    intro i
    by_cases h : i=j
    · subst i; simpa [Pi.single_apply] using (hU j).sqrt
    · simp [h]
  have hwi j : Integrable (fun z => W z j) μ := by
    apply hi.norm.mono' (hw j).aestronglyMeasurable
    filter_upwards [hu] with z hz
    change ‖R z • (PiLp.single 2 j (sqrt (U z j)) : EuclideanSpace ℝ J)‖ ≤ _
    rw [norm_smul,PiLp.norm_single,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (sqrt_le_one.mpr (hz j).2)
  have hnorm y : ∀ᵐ z ∂μ, ‖response W y z‖=R z*radius (U z) y := by
    filter_upwards [hr] with z hz
    rw [show response W y z = _ from response_weighted U R y z,norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
    rfl
  have hg : gain μ W s B = radialGain μ U R s B := by
    funext y
    unfold gain radialGain
    congr 2
    exact integral_congr_ae ((hnorm y).mono fun z h => congrArg (fun v : ℝ => max (v-1) 0) h)
  have hs : Measurable (fun z => radius (U z) x) := by
    apply Measurable.norm
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    exact measurable_pi_iff.mpr fun j => (hU j).sqrt.mul_const _
  let T := {z | 1<R z*radius (U z) x}
  have hT : MeasurableSet T := measurableSet_lt measurable_const (hR.mul hs)
  have hscore j : (∫ z, slope (response W x z) (W z j) ∂μ) =
      x j*∫ z in T, R z*U z j/radius (U z) x ∂μ := by
    rw [←integral_indicator hT,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hu,hr] with z hz hz'
    rw [show response W x z=_ from response_weighted U R x z]
    simpa [T,indicator] using scaled_slope (U z) x j hz' (hz j).1
  have hne : ∀ᵐ z ∂μ, ‖response W x z‖ ≠ 1 := (hk.and (hnorm x)).mono fun z hz => hz.2.symm ▸ hz.1
  have H := equations_iff_optimal μ W hw hwi s x hB hne
  rw [hg] at H
  simp_rw [hscore,←mul_assoc] at H
  refine ⟨H,?_⟩
  intro eqs
  have HH := global_of_stationary μ W hw hwi x s hB (fun j => by rw [hscore,←mul_assoc]; exact eqs j)
  rw [hg] at HH
  refine ⟨HH.1,HH.2.trans ?_⟩
  congr 1
  unfold Measure.real
  rw [measure_congr ((hnorm x).mono fun z hz => by change (1<‖response W x z‖)=(1<R z*radius (U z) x); rw [hz])]
  rfl

end
end MuonOutlier.FiniteStationarity
