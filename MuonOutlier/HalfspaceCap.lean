import MuonOutlier.Halfspace
import MuonOutlier.Geometry
import MuonOutlier.DensityBridge
import MuonOutlier.HalfspaceWitness
import MuonOutlier.MatrixTests
import MuonOutlier.SphereGain

/-! Joining closed convex separation with the bounded density constructed
from a split. The scalar support tests act on all coordinate pairs. -/
namespace MuonOutlier.Halfspace
open MeasureTheory Set
open scoped NNReal ENNReal

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [CompactSpace Ω]
variable {ι : Type*} [Fintype ι]

def products (v : Ω → ι → ℝ) (hv : ∀ i, Continuous (fun z => v z i)) :
    (ι × ι) → C(Ω, ℝ) := fun ij => ⟨fun z => v z ij.1 * v z ij.2, (hv _).mul (hv _)⟩

theorem cap_of_directional_witnesses (σ : FiniteMeasure Ω)
    [IsProbabilityMeasure (σ : Measure Ω)] (p : ℝ≥0) (hp : 0 < p)
    (v : Ω → ι → ℝ) (hv : ∀ i, Continuous (fun z => v z i)) (C : Matrix ι ι ℝ)
    (hw : ∀ f : ((ι × ι) → ℝ) →L[ℝ] ℝ,
      ∃ y ∈ splitMoments (products v hv) σ p, f (fun ij => C ij.1 ij.2) ≤ f y) :
    Moments.cap (σ : Measure Ω) v C ≤ ((p⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hx := Geometry.common_moment_of_directional_witness
    (convex_splitMoments (products v hv) σ p) (compact_splitMoments (products v hv) σ p).isClosed hw
  obtain ⟨⟨ν, η⟩, ⟨⟨hν, _⟩, hsplit⟩, heq⟩ := hx
  apply DensityBridge.cap_le_of_split ν η σ hsplit p hp hν v hv C
  intro i j
  exact congrFun heq (i, j)

/-- B.1 for continuous observations on any compact metric probability space,
with exactly the symmetric matrix halfspaces of the paper. -/
theorem cap_of_halfspace_mass {n : ℕ} (σ : FiniteMeasure Ω) [IsProbabilityMeasure (σ : Measure Ω)]
    (p : ℝ≥0) (hp : 0 < p) (v : Ω → Fin n → ℝ) (hv : ∀ i, Continuous (fun z => v z i))
    (C : Matrix (Fin n) (Fin n) ℝ) (hC : C.IsSymm)
    (hhalf : ∀ D : Matrix (Fin n) (Fin n) ℝ, D.IsSymm →
      (p : ℝ≥0∞) ≤ (σ : Measure Ω) {ω | Matrix.trace (D * C) ≤ dotProduct (v ω) (D.mulVec (v ω))}) :
    Moments.cap (σ : Measure Ω) v C ≤ ((p⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  apply cap_of_directional_witnesses σ p hp v hv C
  intro L
  apply HalfspaceWitness.moment_witness (products v hv) σ p hp (fun ij => C ij.1 ij.2) L
  have h := MatrixTests.halfspace_tests (σ : Measure Ω) v C hC p hhalf L
  have hh : (p : ℝ≥0∞) ≤ (σ {ω | L (MatrixTests.asTuple C) ≤
      L (MatrixTests.asTuple (MatrixTests.projector (v ω)))} : ℝ≥0∞) := by
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    exact h
  exact ENNReal.coe_le_coe.mp hh

/-- Lemma B.1, specialized to normalized Euclidean sphere measure. The
lower bound for the zero matrix test already forces p ≤ 1. -/
theorem uniform_halfspace_comparison (m : ℕ) (p : ℝ≥0) (hp : 0 < p)
    (C : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hC : C.IsSymm)
    (hhalf : ∀ D : Matrix (Fin (m+1)) (Fin (m+1)) ℝ, D.IsSymm →
      (p : ℝ≥0∞) ≤ SphereGain.uniformSphere (m+1) {z |
        Matrix.trace (D * C) ≤ dotProduct (fun i => SphereGain.coord i z)
          (D.mulVec (fun i => SphereGain.coord i z))}) :
    Moments.cap (SphereGain.uniformSphere (m+1)) (fun z i => SphereGain.coord i z) C ≤
      ((p⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  let σ : FiniteMeasure (SphereGain.Direction (m+1)) := ⟨SphereGain.uniformSphere (m+1), inferInstance⟩
  let _ : IsProbabilityMeasure (σ : Measure (SphereGain.Direction (m+1))) := by
    change IsProbabilityMeasure (SphereGain.uniformSphere (m+1))
    infer_instance
  exact cap_of_halfspace_mass σ p hp _ SphereGain.coord_continuous C hC hhalf

end MuonOutlier.Halfspace
