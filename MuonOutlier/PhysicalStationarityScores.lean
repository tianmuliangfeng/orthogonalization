import MuonOutlier.PhysicalStationarity
import MuonOutlier.SpectralMatrixLimit

/-! Identification of the physical matrix scores with the radial equations.
Interior nonnegative scales have the same first-order tests as unrestricted scales. -/
namespace MuonOutlier.FiniteStationarity
open Set Filter Real MeasureTheory ProbabilityTheory SphereGain MatrixBlockObjective ShellMatrix
open SpectralSequence SpectralMatrixLimit BlockSymmetry SpectralBlockLaw
open scoped Topology
noncomputable section
variable {J F : Type*} [Fintype J] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem interior_local {f : (J → ℝ) → ℝ} {x : J → ℝ} (hx : ∀ j,0<x j) :
    IsLocalMaxOn f {y | ∀ j,0≤y j} x ↔ IsLocalMax f x := by
  refine ⟨fun h => h.isLocalMax ?_,fun h => h.isLocalMaxOn _⟩
  have h j : ∀ᶠ y : J → ℝ in 𝓝 x, 0≤y j :=
    ((continuous_apply j).continuousAt.eventually (Ici_mem_nhds (hx j)))
  exact eventually_all.mpr h

theorem matrix_radius {m : ℕ} (L : Layout J (m+1)) (d : J → ℝ) (z : Direction (m+1)) :
    ‖squareAct (diagBy (tag L) d) z.val‖=radius (angularWeights L.index z) d := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [block_norm_sq]
  exact (radius_sq _ _ fun j => ((angularWeights_bounds L.index z).1 j).1).symm

theorem sphere_score_eq {m : ℕ} (L : Layout J (m+1)) (P : Fin (m+1) → F) (hP : Orthonormal ℝ P)
    (B : ℝ) (d : J → ℝ) :
    aligned (ambientSphere (m+1)) 1 B L P d =
      radialGain (uniformSphere (m+1)) (angularWeights L.index) (fun _ => 1) (share L) B d := by
  unfold aligned
  rw [rectLoss_block _ _ _ _ _ hP (tag L) d,squareLoss,trace_blocks,ambientSphere,
    integral_map measurable_subtype_coe.aemeasurable (by unfold hinge; fun_prop)]
  unfold radialGain BlockDual.gain
  simp_rw [matrix_radius,hinge,one_mul]
  ring

theorem coupled_score_eq {m : ℕ} (L : Layout J (m+1)) (P : Fin (m+1) → F) (hP : Orthonormal ℝ P)
    (ν : Measure (Pair (m+1))) (hr : ∀ᵐ w ∂ν,0≤w.1) (B : ℝ) (d : J → ℝ) :
    aligned (shellLaw ν) 1 B L P d =
      radialGain ν (fun w => angularWeights L.index w.2) Prod.fst (share L) B d := by
  unfold aligned
  rw [rectLoss_block _ _ _ _ _ hP (tag L) d,squareLoss,trace_blocks,shellLaw,inputLaw,
    integral_map (by fun_prop) (by unfold hinge; fun_prop)]
  have hc : (∫ w : Pair (m+1), hinge 1 ‖squareAct (diagBy (tag L) d) (w.1 • w.2.val)‖ ∂ν) =
      ∫ w, max (w.1*radius (angularWeights L.index w.2) d-1) 0 ∂ν := by
    apply integral_congr_ae
    filter_upwards [hr] with w hw
    have hs : squareAct (diagBy (tag L) d) (w.1 • w.2.val)=w.1 • squareAct (diagBy (tag L) d) w.2.val := by
      ext i
      simp only [squareAct_diag,PiLp.smul_apply,smul_eq_mul]
      ring
    rw [hs,norm_smul,Real.norm_eq_abs,abs_of_nonneg hw,matrix_radius,hinge,one_mul]
  rw [hc]
  unfold radialGain BlockDual.gain
  ring

end
end MuonOutlier.FiniteStationarity
