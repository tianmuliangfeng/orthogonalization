import MuonOutlier.Halfspace
import Mathlib.MeasureTheory.Measure.Sub

/-! The conditional-measure witness for each halfspace in B.1. -/
namespace MuonOutlier.HalfspaceWitness
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- Trim a measurable event to the requested mass by uniformly scaling its
restriction. The second component is the positive residual measure σ−ν. -/
theorem split_on_event (σ : FiniteMeasure Ω) (p : ℝ≥0) (hp : 0 < p)
    (E : Set Ω) (hm : MeasurableSet E) (hE : p ≤ σ E) :
    ∃ ν η : FiniteMeasure Ω, (ν,η) ∈ Halfspace.splits σ p ∧
      (∀ᵐ z ∂(ν : Measure Ω), z ∈ E) := by
  let c := p / σ E
  let ν := c • σ.restrict E
  have hEpos := hp.trans_le hE
  have hc : c ≤ 1 := (div_le_one hEpos).mpr hE
  have hνm : ν.mass = p := by
    have he : (c • σ.restrict E).mass = c * (σ.restrict E).mass := by
      simp [FiniteMeasure.mass]
    rw [he, FiniteMeasure.restrict_mass, div_mul_cancel₀ p hEpos.ne']
  have hνr : (ν : Measure Ω) ≤ (σ : Measure Ω).restrict E := by
    apply Measure.le_iff.mpr
    intro s _
    change (c • (σ : Measure Ω).restrict E) s ≤ _
    rw [Measure.smul_apply]
    change (c : ℝ≥0∞) * _ ≤ _
    exact mul_le_of_le_one_left' (by exact_mod_cast hc)
  have hdom : (ν : Measure Ω) ≤ (σ : Measure Ω) := hνr.trans Measure.restrict_le_self
  let η : FiniteMeasure Ω := ⟨(σ : Measure Ω) - (ν : Measure Ω), inferInstance⟩
  have hsum : ν + η = σ := by
    apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_add, add_comm]
    exact Measure.sub_add_cancel_of_le hdom
  have hmasssum : ν.mass + η.mass = σ.mass := by
    simpa [FiniteMeasure.mass, FiniteMeasure.coeFn_add] using congrArg FiniteMeasure.mass hsum
  have hηm : η.mass = σ.mass - p := by
    rw [hνm] at hmasssum
    exact (tsub_eq_of_eq_add_rev hmasssum.symm).symm
  exact ⟨ν, η, ⟨⟨hνm, hηm⟩, hsum⟩, (ae_restrict_mem hm).filter_mono (ae_mono hνr)⟩

/-- Conditioning on the closed upper halfspace supplies an admissible moment
whose tested value is at least the target's. The witness is allowed to depend
on the testing functional, as in the strict separation argument. -/
theorem moment_witness [MetricSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [Fintype ι]
    (φ : ι → C(Ω, ℝ)) (σ : FiniteMeasure Ω)
    (p : ℝ≥0) (hp : 0 < p) (target : ι → ℝ) (L : (ι → ℝ) →L[ℝ] ℝ)
    (hhalf : p ≤ σ {z | L target ≤ L (fun i => φ i z)}) :
    ∃ y ∈ Halfspace.splitMoments φ σ p, L target ≤ L y := by
  let Φ := fun z : Ω => fun i => φ i z
  have hΦ : Continuous Φ := continuous_pi (fun i => (φ i).continuous)
  let E := {z | L target ≤ L (Φ z)}
  have hms : MeasurableSet E := (isClosed_le continuous_const (L.continuous.comp hΦ)).measurableSet
  obtain ⟨ν, η, hs, hsup⟩ := split_on_event σ p hp E hms hhalf
  have hm : ν.mass = p := hs.1.1
  have hmass : (ν : Measure Ω).real univ = (p:ℝ) := by
    rw [measureReal_def, ← FiniteMeasure.ennreal_mass, hm]
    rfl
  let y : ι → ℝ := fun i => (∫ z, φ i z ∂(ν : Measure Ω)) / (p:ℝ)
  refine ⟨y, ⟨(ν,η), hs, rfl⟩, ?_⟩
  have hi := hΦ.integrable_of_hasCompactSupport (μ := (ν : Measure Ω)) (HasCompactSupport.of_compactSpace _)
  have hLi := (L.continuous.comp hΦ).integrable_of_hasCompactSupport (μ := (ν : Measure Ω))
    (HasCompactSupport.of_compactSpace _)
  have hmean := integral_mono_ae (integrable_const (L target)) hLi hsup
  change (∫ _ : Ω, L target ∂(ν : Measure Ω)) ≤ ∫ z, L (Φ z) ∂(ν : Measure Ω) at hmean
  rw [integral_const, hmass, smul_eq_mul, L.integral_comp_comm hi] at hmean
  have hy : y = ((p:ℝ)⁻¹) • (∫ z, Φ z ∂(ν : Measure Ω)) := by
    funext i
    have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).integral_comp_comm hi
    change (∫ z, φ i z ∂(ν : Measure Ω)) / ↑p = (p:ℝ)⁻¹ * (∫ z, Φ z ∂(ν : Measure Ω)) i
    rw [div_eq_inv_mul]
    exact congrArg (fun s : ℝ => (p:ℝ)⁻¹ * s) hc
  rw [hy, map_smul, smul_eq_mul, ← div_eq_inv_mul]
  exact (le_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < p)).mpr (by linarith)

end
end MuonOutlier.HalfspaceWitness
