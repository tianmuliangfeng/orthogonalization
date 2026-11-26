import MuonOutlier.SampleDirections
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Appendix K's dependent example. A single uniform direction copied
to every sample index has the correct marginals and a singleton hull. -/
namespace MuonOutlier.SampleDirections
open MeasureTheory Set SphereGain Matrix SampleCoordinates
noncomputable section

theorem repeated_direction {m N : ℕ} [Nonempty (Fin N)] (hm : 0<m) (C : Mat m) (hC : C.PosDef) :
    let μ := uniformSphere (m+1)
    let copy := fun (z : Direction (m+1)) (_ : Fin N)=>z
    (∀ i : Fin N,(μ.map copy).map (fun x=>x i)=μ) ∧
    (∀ z, convexHull ℝ (range (fun i=>proj (copy z i)))={proj z}) ∧
    (μ.map copy) {x | C∈convexHull ℝ (range (fun i=>proj (x i)))}=0 := by
  let μ := uniformSphere (m+1)
  let copy := fun (z : Direction (m+1)) (_ : Fin N)=>z
  have hcont : Continuous copy := continuous_pi fun _=>continuous_id
  have hmcopy : Measurable copy := hcont.measurable
  have hHull (z) : convexHull ℝ (range (fun i=>proj (copy z i)))={proj z} := by
    change convexHull ℝ (range (fun _ : Fin N=>proj z))={proj z}
    rw [range_const,convexHull_singleton]
  refine ⟨fun i=>?_,hHull,?_⟩
  · rw [Measure.map_map (measurable_pi_apply i) hmcopy]
    exact Measure.map_id
  · apply measure_mono_null (show {x | C∈convexHull ℝ (range (fun i=>proj (x i)))} ⊆
        (range copy)ᶜ from ?_) ?_
    · rintro x hx ⟨z,rfl⟩
      change C∈convexHull ℝ (range (fun i=>proj (copy z i))) at hx
      rw [hHull,mem_singleton_iff] at hx
      have hr : (proj z).rank≤1 := Matrix.rank_vecMulVec_le _ _
      rw [←hx,C.rank_of_isUnit hC.isUnit,Fintype.card_fin] at hr
      omega
    · have hr : IsCompact (range copy) := isCompact_range hcont
      rw [Measure.map_apply hmcopy hr.isClosed.measurableSet.compl]
      simp

end
end MuonOutlier.SampleDirections
