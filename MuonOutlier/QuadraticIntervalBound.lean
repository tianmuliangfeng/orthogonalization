import MuonOutlier.QuadraticInterval
import MuonOutlier.QuadraticIntervalResidual

/-! Complete one-sided chi-square anti-concentration inequality (Lemma C.2). -/
namespace MuonOutlier.QuadraticInterval
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

/-- For the canonical independent standard normals, every unit interval
starting at -1 or above satisfies exactly the constant of Lemma C.2. -/
theorem one_sided_interval (a : ι → ℝ) (ha : ∀ i, -1 ≤ a i) (x : ℝ) (hx : -1 ≤ x) :
    (normals ι).real {g | (∑ i, a i*((g i)^2-1)) ∈ Icc x (x+1)} ≤
      2048/(1+sqrt (∑ i, a i^2)) := by
  classical
  simp_rw [← center_sum]
  apply one_sided_reduction a ha x hx
  intro j r hr haj hs v
  exact tilted_residual_interval a j (rest j a) hr haj (by simp [rest])
    (fun i hi => by simp [rest,hi]) ha hs v

/-- The bound transports to any independent standard normal family,
including a family defined on an arbitrary probability space. -/
theorem independent_interval {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : ι → Ω → ℝ) (hgm : ∀ i, Measurable (g i)) (hg : iIndepFun g μ)
    (hlaw : ∀ i, μ.map (g i) = gaussianReal 0 1)
    (a : ι → ℝ) (ha : ∀ i, -1 ≤ a i) (x : ℝ) (hx : -1 ≤ x) :
    μ.real {ω | (∑ i, a i*((g i ω)^2-1)) ∈ Icc x (x+1)} ≤
      2048/(1+sqrt (∑ i, a i^2)) := by
  let G := fun ω i => g i ω
  let E := {z : ι → ℝ | (∑ i, a i*((z i)^2-1)) ∈ Icc x (x+1)}
  have hE : MeasurableSet E := (show Measurable (fun z : ι → ℝ => ∑ i, a i*((z i)^2-1)) by fun_prop) measurableSet_Icc
  have hG : Measurable G := measurable_pi_iff.mpr hgm
  have hmap : μ.map G = normals ι := by
    rw [show μ.map G = _ from hg.map_fun_eq_pi_map (fun i => (hgm i).aemeasurable)]
    simp only [hlaw,normals]
  change (μ (G ⁻¹' E)).toReal ≤ _
  rw [← Measure.map_apply hG hE,hmap]
  exact one_sided_interval a ha x hx

/-- The literal real supremum over the allowed interval positions in C.2. -/
theorem one_sided_quadratic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : ι → Ω → ℝ) (hgm : ∀ i, Measurable (g i)) (hg : iIndepFun g μ)
    (hlaw : ∀ i, μ.map (g i) = gaussianReal 0 1)
    (a : ι → ℝ) (ha : ∀ i, -1 ≤ a i) :
    sSup ((fun x => μ.real {ω | (∑ i, a i*((g i ω)^2-1)) ∈ Icc x (x+1)}) '' Ici (-1)) ≤
      2048/(1+sqrt (∑ i, a i^2)) := by
  apply csSup_le ((nonempty_Ici (a := (-1:ℝ))).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact independent_interval μ g hgm hg hlaw a ha x hx

end MuonOutlier.QuadraticInterval
