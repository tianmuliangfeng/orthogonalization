import MuonOutlier.RadialEquations
import MuonOutlier.RadialRayEquation

/-! First-order conditions specialized to the Beta block angle and independent
atomless radii. No no-kink hypothesis is required from the caller. -/
namespace MuonOutlier.FiniteStationarity
open Set Real Filter MeasureTheory ProbabilityTheory WithLp MeasureTheory.Measure
open scoped Topology
noncomputable section

variable {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]

def stationarySystem (μ : Measure Ω) (U : Ω → J → ℝ) (R : Ω → ℝ)
    (s x : J → ℝ) (B : ℝ) : Prop :=
  let T := {z | 1 < R z*radius (U z) x}
  let eqs := ∀ j, s j=B*x j*∫ z in T, R z*U z j/radius (U z) x ∂μ
  (IsLocalMax (radialGain μ U R s B) x ↔ eqs) ∧
    (eqs → (∀ y, radialGain μ U R s B y ≤ radialGain μ U R s B x) ∧
      radialGain μ U R s B x = B*μ.real T)

def binaryWeights (u : ℝ) : Fin 2 → ℝ := ![u,1-u]

theorem beta_block_system {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (s x : Fin 2 → ℝ) (hx : 0<x 0) (hy : 0<x 1) (hne : x 0 ≠ x 1)
    {B : ℝ} (hB : 0≤B) :
    stationarySystem (betaMeasure a b) binaryWeights (fun _ => 1) s x B := by
  let _ := isProbabilityMeasureBeta ha hb
  have hU j : Measurable fun z => binaryWeights z j := by fin_cases j <;> simp [binaryWeights] <;> fun_prop
  have hw : ∀ᵐ z ∂betaMeasure a b, ∀ j, binaryWeights z j ∈ Icc 0 1 := by
    filter_upwards [BetaCutoff.support_ae a b] with z hz
    intro j
    fin_cases j <;> simp [binaryWeights] <;> constructor <;> linarith [hz.1,hz.2]
  apply block_conditions _ _ _ hU hw measurable_const (integrable_const 1) (Eventually.of_forall fun _ => zero_le_one) _ _ hB
  filter_upwards [beta_no_kink a b (x 0) (x 1) hx hy hne,hw] with z hz hzw
  have ht := radius_sq (binaryWeights z) x (fun j => (hzw j).1)
  rw [Fin.sum_univ_two] at ht
  change (radius (binaryWeights z) x)^2=z*(x 0)^2+(1-z)*(x 1)^2 at ht
  rw [one_mul]
  rw [←ht,Real.sqrt_sq (show 0 ≤ radius (binaryWeights z) x from norm_nonneg _)] at hz
  exact hz

theorem independent_block_system [DecidableEq J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (U : Ω → J → ℝ)
    (hU : ∀ j, Measurable (fun z => U z j)) (hu : ∀ᵐ z ∂ν, ∀ j, U z j ∈ Icc 0 1)
    (hr : ∀ᵐ r ∂μ, 0≤r) (hi : Integrable id μ) (s x : J → ℝ) {B : ℝ} (hB : 0≤B) :
    stationarySystem (μ.prod ν) (fun z => U z.2) Prod.fst s x B := by
  have hm : Measurable fun z => radius (U z) x := by
    apply Measurable.norm
    apply (PiLp.continuous_toLp 2 _).measurable.comp
    exact measurable_pi_iff.mpr fun j => (hU j).sqrt.mul_const _
  exact block_conditions _ _ _ (fun j => (hU j).comp measurable_snd)
    (quasiMeasurePreserving_snd.ae hu) measurable_fst (hi.comp_fst ν)
    (quasiMeasurePreserving_fst.ae hr) _ _ hB (independent_radius_no_kink μ ν _ hm)

theorem atomless_ray_equation (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hr : ∀ᵐ r ∂μ, 0≤r) (hi : Integrable id μ) {B t : ℝ} (ht : 0<t)
    (hm : IsLocalMax (rayGain μ id B) t) :
    1 = B*∫ r in {r | 1<r*t}, r ∂μ ∧ rayGain μ id B t = B*μ.real {r | 1<r*t} := by
  apply ray_equation μ id measurable_id hi hr ht _ hm
  filter_upwards [Measure.ae_ne μ (1/t)] with r hr
  exact fun h => hr ((eq_div_iff ht.ne').mpr h)

end
end MuonOutlier.FiniteStationarity
