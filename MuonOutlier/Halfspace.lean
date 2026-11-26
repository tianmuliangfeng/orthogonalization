import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Compactness step for B.1. A submeasure of fixed mass p is represented
by the two positive pieces whose sum is the reference measure. Keeping
both pieces makes closedness follow from continuity of measure addition. -/
namespace MuonOutlier.Halfspace
open MeasureTheory Set
open scoped NNReal

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [CompactSpace Ω]

noncomputable def splits (σ : FiniteMeasure Ω) (p : ℝ≥0) :
    Set (FiniteMeasure Ω × FiniteMeasure Ω) :=
  ({μ : FiniteMeasure Ω | μ.mass = p} ×ˢ {ν : FiniteMeasure Ω | ν.mass = σ.mass - p})
    ∩ {pair | pair.1 + pair.2 = σ}

theorem compact_splits (σ : FiniteMeasure Ω) (p : ℝ≥0) : IsCompact (splits σ p) := by
  apply IsCompact.inter_right
  · exact (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace Ω p).prod
      (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace Ω (σ.mass - p))
  · exact isClosed_eq (continuous_fst.add continuous_snd) continuous_const

/-- Coordinate moments of the normalized first component of a probability split. -/
noncomputable def splitMoments {ι : Type*} (φ : ι → C(Ω, ℝ))
    (σ : FiniteMeasure Ω) (p : ℝ≥0) : Set (ι → ℝ) :=
  (fun pair : FiniteMeasure Ω × FiniteMeasure Ω => fun i =>
    (∫ z, φ i z ∂(pair.1 : Measure Ω)) / (p : ℝ)) '' splits σ p

theorem compact_splitMoments {ι : Type*} (φ : ι → C(Ω, ℝ))
    (σ : FiniteMeasure Ω) (p : ℝ≥0) : IsCompact (splitMoments φ σ p) := by
  apply (compact_splits σ p).image
  apply continuous_pi
  intro i
  exact ((FiniteMeasure.continuous_integral_continuousMap (φ i)).comp continuous_fst).div_const _

theorem convex_splitMoments {ι : Type*} (φ : ι → C(Ω, ℝ))
    (σ : FiniteMeasure Ω) (p : ℝ≥0) : Convex ℝ (splitMoments φ σ p) := by
  rintro _ ⟨⟨μ₁, η₁⟩, ⟨⟨hm₁, he₁⟩, hs₁⟩, rfl⟩ _ ⟨⟨μ₂, η₂⟩, ⟨⟨hm₂, he₂⟩, hs₂⟩, rfl⟩ a b ha hb hab
  let A : ℝ≥0 := ⟨a, ha⟩
  let B : ℝ≥0 := ⟨b, hb⟩
  have hsum : A+B=1 := NNReal.eq hab
  have massmix (μ ν : FiniteMeasure Ω) (c : ℝ≥0) (hμ : μ.mass = c) (hν : ν.mass = c) :
      (A • μ + B • ν).mass = c := by
    simp only [FiniteMeasure.mass, FiniteMeasure.coeFn_add, FiniteMeasure.coeFn_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at *
    rw [hμ, hν, ← add_mul, hsum, one_mul]
  change μ₁ + η₁ = σ at hs₁
  change μ₂ + η₂ = σ at hs₂
  refine ⟨(A • μ₁ + B • μ₂, A • η₁ + B • η₂), ⟨⟨massmix _ _ _ hm₁ hm₂,
    massmix _ _ _ he₁ he₂⟩, ?_⟩, ?_⟩
  · change A • μ₁ + B • μ₂ + (A • η₁ + B • η₂) = σ
    rw [add_add_add_comm, ← smul_add, ← smul_add, hs₁, hs₂, ← add_smul, hsum, one_smul]
  · funext i
    have hint (ν : Measure Ω) [IsFiniteMeasure ν] : Integrable (φ i) ν :=
      (φ i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∫ z, φ i z ∂((A • μ₁ + B • μ₂ : FiniteMeasure Ω) : Measure Ω)) / (p:ℝ) = _
    simp only [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, integral_add_measure
      (hint _) (hint _), integral_smul_nnreal_measure, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (a * _ + b * _) / (p:ℝ) = a * (_ / (p:ℝ)) + b * (_ / (p:ℝ))
    ring

end MuonOutlier.Halfspace
