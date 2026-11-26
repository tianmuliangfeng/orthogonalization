import MuonOutlier.PowerSphere

/-! Exact finite-width power-hinge optimizer on the physical polar ray. -/
namespace MuonOutlier.PowerSphere
open Set Filter Real MeasureTheory ProbabilityTheory SphereGain MatrixBlockObjective SpectralSequence
open scoped Topology
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} [NeZero n]

theorem ray_score (p B : ℝ) (hp : 1≤p) (a : Fin n → ℝ) (ha : ∑ i,a i=1) (P : Fin n → F)
    (hP : Orthonormal ℝ P) (t : ℝ) (ht : 0≤t) :
    -ProfileMatrix.rect (ambientSphere n) (profile p) B a P (fun i => t • P i) = PowerRay.score p B t := by
  have hn (z : Direction n) : ‖act (fun i => t • P i) z.val‖=t := by
    apply (sq_eq_sq₀ (norm_nonneg _) ht).mp
    rw [frame_norm_sq P hP (fun _ => t),show t^2=(∑ i : Fin n,(z.val i)^2)*t^2 by
      rw [←EuclideanSpace.real_norm_sq_eq,mem_sphere_zero_iff_norm.mp z.property,one_pow,one_mul],Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_pow _ _ _
  unfold ProfileMatrix.rect PowerRay.score
  rw [ambientSphere,integral_map (f:=fun y => profile p ‖act (fun i => t • P i) y‖)
    measurable_subtype_coe.aemeasurable (((properties hp).1.comp (act_continuous _).norm).aestronglyMeasurable)]
  simp_rw [hn]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hP.norm_eq_one,one_pow,mul_one,←Finset.sum_mul,ha]
  rw [profile,max_comm]
  ring

theorem ray_maximum {J : Type*} (L : Layout J n) (hn : ∑ i,(L.level ∘ tag L) i=1)
    (P : Fin n → F) (hP : Orthonormal ℝ P) {p B : ℝ} (hp : 1<p) (hB : 0<B) :
    let z := PowerRay.displacement p B;
    -ProfileMatrix.rect (ambientSphere n) (profile p) B (L.level ∘ tag L) P (fun i => (1+z) • P i) =
      1+(1-1/p)*z ∧ polarValue p B L P=((1+(1-1/p)*z : ℝ):EReal) := by
  let z := PowerRay.displacement p B
  have ht : 0≤1+z := by dsimp only [z]; linarith [(PowerRay.displacement_identity hp hB).1]
  obtain ⟨hv,hall⟩ := PowerRay.optimal p B hp hB
  have hx := (ray_score p B hp.le _ hn P hP (1+z) ht).trans hv
  refine ⟨hx,le_antisymm (iSup_le fun t : Ici (0:ℝ) => ?_) ?_⟩
  · exact EReal.coe_le_coe_iff.mpr ((ray_score p B hp.le _ hn P hP t.val t.property).le.trans ((hall _).trans hv.le))
  · apply le_iSup_of_le (⟨1+z,ht⟩ : Ici (0:ℝ))
    exact EReal.coe_le_coe_iff.mpr hx.ge

end
end MuonOutlier.PowerSphere
