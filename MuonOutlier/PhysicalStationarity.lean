import MuonOutlier.RadialSystems
import MuonOutlier.MatchedMatrixInputs
import MuonOutlier.BetaRatio

/-! The finite-width systems for the actual angular measure and the
moment-matched radial input laws used in Appendices E and H. -/
namespace MuonOutlier.FiniteStationarity
open Set Real Filter MeasureTheory ProbabilityTheory MeasureTheory.Measure
open SphereGain SpectralBlockLaw MatchedMatrix MatrixBlockObjective RadialMoments AngularProbability
open scoped Topology
noncomputable section
variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j,Fintype (I j)] {m : ℕ}

def angularWeights (e : (Σ j,I j) ≃ Fin (m+1)) (z : Direction (m+1)) := blockEnergy e z.val

omit [Fintype J] in
theorem angularWeights_measurable (e : (Σ j,I j) ≃ Fin (m+1)) (j : J) :
    Measurable (fun z => angularWeights e z j) :=
  ((measurable_pi_apply j).comp (measurable_blockEnergy e)).comp measurable_subtype_coe

theorem angularWeights_bounds (e : (Σ j,I j) ≃ Fin (m+1)) (z : Direction (m+1)) :
    (∀ j, angularWeights e z j ∈ Icc 0 1) ∧ ∑ j,angularWeights e z j = 1 := by
  have ht := total_blockEnergy e z.val
  rw [mem_sphere_zero_iff_norm.mp z.property,one_pow] at ht
  change ∑ j,angularWeights e z j = 1 at ht
  have hz j : 0 ≤ angularWeights e z j := Finset.sum_nonneg fun _ _=>sq_nonneg _
  exact ⟨fun j => ⟨hz j,(Finset.single_le_sum (s:=Finset.univ) (fun k _ => hz k) (Finset.mem_univ j)).trans ht.le⟩,ht⟩

theorem sphere_binary_system {I : Fin 2 → Type*} [∀ j, Fintype (I j)] [∀ j,Nonempty (I j)]
    (e : (Σ j,I j) ≃ Fin (m+1)) (s x : Fin 2 → ℝ) (hx : 0<x 0) (hy : 0<x 1)
    (hne : x 0≠x 1) {B : ℝ} (hB : 0≤B) :
    stationarySystem (uniformSphere (m+1)) (angularWeights e) (fun _=>1) s x B := by
  have hβ := beta_no_kink ((Fintype.card (I 0) : ℝ)/2) ((Fintype.card (I 1) : ℝ)/2) _ _ hx hy hne
  rw [←BetaRatio.sphere_projection e] at hβ
  have hm := angularWeights_measurable e 0
  have hk := (tendsto_ae_map hm.aemeasurable).eventually hβ
  apply block_conditions _ _ _ (angularWeights_measurable e) (ae_of_all _ fun z => (angularWeights_bounds e z).1)
    measurable_const (integrable_const _) (ae_of_all _ fun _ => zero_le_one) _ _ hB
  filter_upwards [hk] with z hz
  have ht := (angularWeights_bounds e z).2
  rw [Fin.sum_univ_two] at ht
  have h1 : angularWeights e z 1=1-angularWeights e z 0 := by linarith
  have hs := radius_sq (angularWeights e z) x (fun j => ((angularWeights_bounds e z).1 j).1)
  rw [Fin.sum_univ_two,h1] at hs
  change sqrt (angularWeights e z 0*(x 0)^2+(1-angularWeights e z 0)*(x 1)^2)≠1 at hz
  rwa [←hs,Real.sqrt_sq (show 0 ≤ radius (angularWeights e z) x from norm_nonneg _),←one_mul (radius _ _)] at hz

def blockAndRay [DecidableEq J] (ρ : Measure ℝ) (e : (Σ j,I j) ≃ Fin (m+1))
    (s x : J → ℝ) (B : ℝ) : Prop :=
  stationarySystem (ρ.prod (uniformSphere (m+1))) (fun w => angularWeights e w.2) Prod.fst s x B ∧
  ∀ t>0, IsLocalMaxOn (rayGain ρ id B) (Ici 0) t →
    1=B*∫ r in {r | 1<r*t}, r ∂ρ ∧ rayGain ρ id B t=B*ρ.real {r | 1<r*t}

theorem coupled_system [DecidableEq J] (ρ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ]
    (hr : ∀ᵐ r ∂ρ,0≤r) (hi : Integrable id ρ)
    (e : (Σ j,I j) ≃ Fin (m+1)) (s x : J → ℝ) {B : ℝ} (hB : 0≤B) :
    blockAndRay ρ e s x B :=
  ⟨independent_block_system ρ _ _ (angularWeights_measurable e) (ae_of_all _ fun z => (angularWeights_bounds e z).1)
    hr hi s x hB, fun _ ht hmax => atomless_ray_equation ρ hr hi ht (hmax.isLocalMax (Ici_mem_nhds ht))⟩

theorem matched_block_ray [DecidableEq J] (e : (Σ j,I j) ≃ Fin (m+1)) (s x : J → ℝ)
    {B : ℝ} (hB : 0≤B) (hl : 0≤lowerRadius (m+1)) :
    blockAndRay (uniformRadialLaw (m+1)) e s x B ∧ blockAndRay (gaussianRadialLaw (m+1)) e s x B := by
  let n := m+1
  have hU : IsProbabilityMeasure (uniformRadialLaw n) := uniformShell_probability _ (width_pos (Nat.succ_pos m))
  have hM : Measurable (@normalRadius n) := by unfold normalRadius; fun_prop
  have hG : IsProbabilityMeasure (gaussianRadialLaw n) := (Measure.isProbabilityMeasure_map_iff hM.aemeasurable).mpr inferInstance
  have hNU : NullSingletonClass (uniformRadialLaw n) := ⟨fun r => (both_radii_atomless m r).1⟩
  have hNG : NullSingletonClass (gaussianRadialLaw n) := ⟨fun r => (both_radii_atomless m r).2⟩
  have hs : ∀ᵐ r ∂uniformRadialLaw n,r ∈ Icc (lowerRadius n) (upperRadius n) := uniformShell_support _ _
  have hU0 := hs.mono fun _ h => hl.trans h.1
  have hUi : Integrable id (uniformRadialLaw n) := by
    apply (integrable_const (upperRadius n)).mono' continuous_id.aestronglyMeasurable
    filter_upwards [hs,hU0] with r h hr
    simpa [abs_of_nonneg hr] using h.2
  have hG0 : ∀ᵐ r ∂gaussianRadialLaw n, 0≤r := by
    apply (ae_map_iff hM.aemeasurable measurableSet_Ici).mpr
    exact ae_of_all _ fun _ => div_nonneg (norm_nonneg _) (sqrt_nonneg _)
  have hGi : Integrable id (gaussianRadialLaw n) := by
    apply (integrable_map_measure continuous_id.aestronglyMeasurable hM.aemeasurable).mpr
    exact (IsGaussian.integrable_id (μ:=stdGaussian (Input (Fin n)))).norm.div_const _
  exact ⟨coupled_system _ hU0 hUi e s x hB,coupled_system _ hG0 hGi e s x hB⟩

end
end MuonOutlier.FiniteStationarity
