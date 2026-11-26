import MuonOutlier.Moments
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Real densities of probability-normalized submeasures.
This is the conversion from probability splits to the feasible densities of B.1. -/
namespace MuonOutlier.DensityBridge

open MeasureTheory Set
open scoped ENNReal NNReal
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω]

def normalizedDensity (ν σ : Measure Ω) (p : ℝ≥0) (z : Ω) : ℝ :=
  (ν.rnDeriv σ z).toReal / (p : ℝ)

/-- Every integrable test function of the submeasure has the same normalized
moment when evaluated using the density under the reference measure. -/
theorem normalized_test {ν σ : Measure Ω} [IsFiniteMeasure ν] [IsProbabilityMeasure σ]
    (hdom : ν ≤ σ) (p : ℝ≥0) {φ : Ω → ℝ} (hφ : Integrable φ ν) :
    Integrable (fun z => normalizedDensity ν σ p z * φ z) σ ∧
      (∫ z, normalizedDensity ν σ p z * φ z ∂σ) = (∫ z, φ z ∂ν) / (p:ℝ) := by
  have hac := Measure.absolutelyContinuous_of_le hdom
  have heq : (fun z => normalizedDensity ν σ p z * φ z) =
      fun z => ((ν.rnDeriv σ z).toReal * φ z) / (p:ℝ) := by
    funext z
    unfold normalizedDensity
    ring
  rw [heq]
  refine ⟨((integrable_toReal_rnDeriv_mul_iff hac).2 hφ).div_const _, ?_⟩
  rw [integral_div, integral_toReal_rnDeriv_mul hac]

/-- Domination bounds the Radon--Nikodym derivative by one a.e.; dividing
by the positive mass gives the density cap. -/
theorem normalized_density_bounds {ν σ : Measure Ω} [IsProbabilityMeasure σ]
    (hdom : ν ≤ σ) (p : ℝ≥0) :
    ∀ᵐ z ∂σ, 0 ≤ normalizedDensity ν σ p z ∧ normalizedDensity ν σ p z ≤ (p⁻¹ : ℝ≥0) := by
  filter_upwards [Measure.rnDeriv_le_one_of_le hdom] with z hz
  have hle : (ν.rnDeriv σ z).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) hz
  unfold normalizedDensity
  exact ⟨div_nonneg ENNReal.toReal_nonneg p.property,
    by simpa [NNReal.coe_inv, one_div] using div_le_div_of_nonneg_right hle p.property⟩

/-- Coordinate moment constraints for the submeasure imply feasibility
of the constructed density, including normalization and integrability. -/
theorem feasible_of_dominated {ν σ : Measure Ω} [IsFiniteMeasure ν] [IsProbabilityMeasure σ]
    (hdom : ν ≤ σ) (p : ℝ≥0) (hp : 0 < p) (hmass : ν.real univ = p)
    (v : Ω → ι → ℝ) (C : Matrix ι ι ℝ)
    (hint : ∀ i j, Integrable (fun z => v z i * v z j) ν)
    (hm : ∀ i j, (∫ z, v z i * v z j ∂ν) / (p:ℝ) = C i j) :
    Moments.Feasible σ v C p⁻¹ (normalizedDensity ν σ p) := by
  obtain ⟨hfi, hf1⟩ := normalized_test hdom p (integrable_const (1:ℝ))
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨by simpa using hfi, normalized_density_bounds hdom p, ?_, ?_⟩
  · simpa [integral_const, hmass, hp0] using hf1
  · intro i j
    obtain ⟨h, ht⟩ := normalized_test hdom p (hint i j)
    simpa only [mul_assoc] using And.intro h (ht.trans (hm i j))

/-- The concrete instance needed by the compact split argument.
On a compact space the continuous coordinate products are integrable
against every finite component. -/
theorem cap_le_of_split [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω]
    (ν η σ : FiniteMeasure Ω) [IsProbabilityMeasure (σ : Measure Ω)] (hsplit : ν + η = σ)
    (p : ℝ≥0) (hp : 0 < p) (hmass : ν.mass = p)
    (v : Ω → ι → ℝ) (hv : ∀ i, Continuous (fun z => v z i)) (C : Matrix ι ι ℝ)
    (hm : ∀ i j, (∫ z, v z i * v z j ∂(ν : Measure Ω)) / (p:ℝ) = C i j) :
    Moments.cap (σ : Measure Ω) v C ≤ ((p⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hdom : (ν : Measure Ω) ≤ (σ : Measure Ω) := by
    rw [← hsplit, FiniteMeasure.toMeasure_add]
    apply Measure.le_iff.mpr
    intro s _
    rw [Measure.add_apply]
    exact le_self_add
  have hmass' : (ν : Measure Ω).real univ = (p : ℝ) := by
    rw [measureReal_def, ← FiniteMeasure.ennreal_mass, hmass]
    rfl
  have hint i j : Integrable (fun z => v z i * v z j) (ν : Measure Ω) :=
    ((hv i).mul (hv j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply sInf_le
  exact ⟨p⁻¹, _, rfl, feasible_of_dominated hdom p hp hmass' v C hint hm⟩

end
end MuonOutlier.DensityBridge
