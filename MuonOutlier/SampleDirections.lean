import MuonOutlier.SampleCoordinates
import MuonOutlier.SampleHullMedian
import MuonOutlier.SphereRotation
import MuonOutlier.MatrixTests

/-! Product laws and rank-one projectors in Appendix K. -/
namespace MuonOutlier.SampleDirections
open SampleCoordinates SphereGain MeasureTheory Set SampleHull MatrixTests
open scoped BigOperators
noncomputable section

def proj {m : ℕ} (v : Direction (m+1)) : Mat m := projector (SphereRotation.coords (m+1) v)

def centered {m : ℕ} (C : Mat m) (v : Direction (m+1)) : Coords m := encode m (proj v-C)

def law {m : ℕ} (C : Mat m) := (uniformSphere (m+1)).map (centered C)

theorem proj_trace {m : ℕ} (v : Direction (m+1)) : (proj v).trace=1 := by
  simpa [proj,Matrix.trace,Matrix.diag,projector,SphereRotation.coords,pow_two] using coord_sq_sum v

theorem centered_inverse {m : ℕ} (C : Mat m) (hC : C.IsSymm) (hc : C.trace=1)
    (v : Direction (m+1)) : decode m (centered C v) = proj v-C :=
  decode_encode _ ((projector_isSymm _).sub hC) (by rw [Matrix.trace_sub,proj_trace,hc,sub_self])

theorem centered_measurable {m : ℕ} (C : Mat m) : Measurable (centered C) := by
  apply Continuous.measurable
  apply (encode m).continuous_of_finiteDimensional.comp
  apply Continuous.sub _ continuous_const
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (coord_continuous i).mul (coord_continuous j)

instance probability {m : ℕ} (C : Mat m) : IsProbabilityMeasure (law C) :=
  (Measure.isProbabilityMeasure_map_iff (centered_measurable C).aemeasurable).mpr inferInstance

def sampleProbability {m : ℕ} (C : Mat m) (N : ℕ) : ℝ :=
  (draws (uniformSphere (m+1)) N).real {v | C ∈ convexHull ℝ (range (fun i => proj (v i)))}

theorem sampleProbability_eq {m : ℕ} (C : Mat m) (hC : C.IsSymm) (hc : C.trace=1) (N : ℕ) :
    sampleProbability C N = (draws (law C) N).real (hit N) := by
  let f := fun (v : Fin N → Direction (m+1)) (i : Fin N) => centered C (v i)
  have hf : MeasurePreserving f (draws (uniformSphere (m+1)) N) (draws (law C) N) :=
    ⟨measurable_pi_iff.mpr (fun i => (centered_measurable C).comp (measurable_pi_apply i)),
      Measure.pi_map_pi (fun _ => (centered_measurable C).aemeasurable)⟩
  have he : f ⁻¹' hit N = {v | C ∈ convexHull ℝ (range (fun i => proj (v i)))} := by
    ext v
    exact affine_hull C (fun i => proj (v i)) (fun i => (projector_isSymm _).sub hC)
      (fun i => by rw [Matrix.trace_sub,proj_trace,hc,sub_self])
  have hm : MeasurableSet (hit (E:=Coords m) N) := by
    cases N with
    | zero => simp [hit,Set.range_eq_empty]
    | succ j => rw [hit_compl]; exact (measurable_miss _).compl
  rw [sampleProbability,← he]
  exact hf.measureReal_preimage hm.nullMeasurableSet

end
end MuonOutlier.SampleDirections
