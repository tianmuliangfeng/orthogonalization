import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic

/-! Deterministic nearest-point certificates for the independent-sample hull. -/
namespace MuonOutlier.SampleHull
open Set Metric
open scoped BigOperators InnerProductSpace
noncomputable section
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

def distance (X : ι → E) : ℝ := infDist 0 (convexHull ℝ (range X))

theorem hull_eq_image (X : ι → E) :
    convexHull ℝ (range X) = (fun w : ι → ℝ => ∑ i, w i • X i) '' stdSimplex ℝ ι := by
  classical
  ext x
  constructor
  · intro h
    rw [convexHull_range_eq_exists_affineCombination] at h
    obtain ⟨s,w,hn,ho,hx⟩ := h
    rw [Finset.affineCombination_eq_linear_combination _ _ _ ho] at hx
    refine ⟨fun i => if i ∈ s then w i else 0, ⟨?_,?_⟩,?_⟩
    · intro i
      change 0 ≤ if i ∈ s then w i else 0
      split_ifs with hi
      · exact hn _ hi
      · rfl
    · simpa [Finset.sum_ite_mem] using ho
    · simpa [ite_smul,Finset.sum_ite_mem] using hx
  · rintro ⟨w,hw,rfl⟩
    exact mem_convexHull_of_exists_fintype w X hw.1 hw.2 (fun i => mem_range_self i) rfl

theorem continuous_distance : Continuous (distance (E:=E) (ι:=ι)) := by
  have H := (isCompact_stdSimplex ℝ ι).continuous_sInf
    (f:=fun (X : ι → E) (w : ι → ℝ) => dist (0:E) (∑ i, w i • X i)) (by fun_prop)
  convert H using 1
  funext X
  rw [distance,infDist_eq_iInf,← sInf_image',hull_eq_image,image_image]

theorem distance_pos_iff [Nonempty ι] (X : ι → E) :
    0 < distance X ↔ (0:E) ∉ convexHull ℝ (range X) := by
  have hne : (convexHull ℝ (range X)).Nonempty := convexHull_nonempty_iff.mpr (range_nonempty X)
  exact ((finite_range X).isCompact_convexHull ℝ).isClosed.notMem_iff_infDist_pos hne |>.symm

theorem improves_of_halfspace [Nonempty ι] (X : ι → E) (hmiss : 0 < distance X) :
    ∃ y : E, y ≠ 0 ∧ ∀ z, inner ℝ y z ≤ 0 →
      infDist (0:E) (convexHull ℝ (insert z (range X))) < distance X := by
  let S := convexHull ℝ (range X)
  have hS : S.Nonempty := convexHull_nonempty_iff.mpr (range_nonempty X)
  obtain ⟨y,hy,he⟩ := ((finite_range X).isCompact_convexHull ℝ).exists_infDist_eq_dist hS (0:E)
  change distance X = dist 0 y at he
  have hy0 : y ≠ 0 := by intro e; simp [e] at he; linarith
  refine ⟨y,hy0,?_⟩
  intro z hz
  let T := convexHull ℝ (insert z (range X))
  have hs : S ⊆ T := convexHull_mono (subset_insert z _)
  have hle : infDist (0:E) T ≤ distance X := infDist_le_infDist_of_subset hs hS
  apply lt_of_le_of_ne hle
  intro eq
  have heq : ‖(0:E)-y‖ = ⨅ w : T, ‖(0:E)-(w:E)‖ := by
    rw [← dist_eq_norm,← he,← eq,infDist_eq_iInf]
    simp_rw [dist_eq_norm]
  have hp := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) (hs hy)).mp heq z
    (subset_convexHull ℝ _ (mem_insert _ _))
  simp only [zero_sub,inner_neg_left,inner_sub_right,real_inner_self_eq_norm_sq] at hp
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hy0)]

/-- At most dim(E)+1 sample indices can be indispensable to the minimum distance. -/
theorem exists_certificate [Nonempty ι] [FiniteDimensional ℝ E] (X : ι → E) :
    ∃ I : Finset ι, I.card ≤ Module.finrank ℝ E + 1 ∧
      ∀ i ∉ I, infDist (0:E) (convexHull ℝ (X '' {i}ᶜ)) ≤ distance X := by
  classical
  have hS := convexHull_nonempty_iff (𝕜:=ℝ) |>.2 (range_nonempty X)
  obtain ⟨y,hy,he⟩ := ((finite_range X).isCompact_convexHull ℝ).exists_infDist_eq_dist hS (0:E)
  let t := Caratheodory.minCardFinsetOfMemConvexHull hy
  have ht := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hy
  let rep (z : t) : ι := (ht z.property).choose
  have hrep (z:t) : X (rep z) = z.val := (ht z.property).choose_spec
  let I := Finset.univ.image rep
  refine ⟨I, (Finset.card_image_le.trans ?_),?_⟩
  · simpa only [Finset.card_univ] using
      ((Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hy).card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1))
  intro i hi
  have hsub : (t:Set E) ⊆ X '' {i}ᶜ := by
    intro z hz
    refine ⟨rep ⟨z,hz⟩,?_,hrep ⟨z,hz⟩⟩
    intro e
    apply hi
    change rep ⟨z,hz⟩ = i at e
    exact e ▸ Finset.mem_image_of_mem rep (Finset.mem_univ (⟨z,hz⟩ : t))
  have hy' := convexHull_mono hsub (Caratheodory.mem_minCardFinsetOfMemConvexHull hy)
  exact (infDist_le_dist_of_mem hy').trans_eq he.symm

end
end MuonOutlier.SampleHull
