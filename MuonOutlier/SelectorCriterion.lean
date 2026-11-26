import MuonOutlier.SelectorDerivative
import MuonOutlier.SelectorPhysical
import MuonOutlier.PositiveSlopeMinimum

/-! Appendix A, with a pointwise measurable representative of the common
selector and all rectangular perturbations explicitly quantified. -/
namespace MuonOutlier.PolarSelector
open MeasureTheory Filter Set SphereGain PositiveSlope Selector
open scoped Topology
noncomputable section
variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem necessity (H : ℝ→ℝ) (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0))
    {c : ℝ} (hc : 0<c) (S : Mat n) (P : Fin n→F) (hP : Orthonormal ℝ P)
    (hopt : ∀ Q, loss H S P (fun i=>c • P i) ≤ loss H S P Q) :
    ∃ h, BoxMoment S (leftSlope H c) (rightSlope H c) h := by
  apply from_support (kink_order hH hm hc).2 S P hP
  intro D
  apply ge_of_tendsto (expected_right_derivative hH hm hc P D hP)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  have hx := hopt (fun i=>c • P i+t • D i)
  have hr (z : Direction n) : ‖action (fun i=>c • P i) z‖=c := by
    rw [action_scale,norm_smul,Real.norm_eq_abs,abs_of_pos hc,frame_action_norm P hP,mul_one]
  simp only [loss,action_perturb,hr,integral_const,probReal_univ,one_smul,pairing_perturb,base_pairing] at hx
  apply (le_div_iff₀ ht).mpr
  linarith

omit [NeZero n] in
theorem representative {S : Mat n} {a b : ℝ} (hab : a≤b) {h : Direction n→ℝ} (hf : BoxMoment S a b h) :
    ∃ h' : Direction n→ℝ, Measurable h' ∧ (∀ z, h' z∈Icc a b) ∧ BoxMoment S a b h' := by
  let μ := uniformSphere n
  let f := hf.1.aemeasurable.mk h
  have hm : Measurable f := hf.1.aemeasurable.measurable_mk
  let g := fun z=>max a (min b (f z))
  have he : h =ᵐ[μ] g := by
    filter_upwards [hf.1.aemeasurable.ae_eq_mk,hf.2.1] with z hz hb
    change h z=f z at hz
    simp [g,←hz,min_eq_right hb.2,max_eq_right hb.1]
  refine ⟨g,measurable_const.max (measurable_const.min hm),fun z=>⟨le_max_left ..,max_le hab (min_le_left ..)⟩,
    hf.1.congr he,?_,?_⟩
  · exact ae_of_all _ fun z=>⟨le_max_left ..,max_le hab (min_le_left ..)⟩
  · intro i j
    have hv := he.mono fun z hz=> congrArg (fun v : ℝ=>v*coord i z*coord j z) hz
    exact ⟨(hf.2.2 i j).1.congr hv,(integral_congr_ae hv).symm.trans (hf.2.2 i j).2⟩

/-- Equation (selector): the same measurable multiplier must match every
entry, with pointwise bounds on the complete sphere. -/
theorem kink_criterion (H : ℝ→ℝ) (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0))
    {c : ℝ} (hc : 0<c) (S : Mat n) (P : Fin n→F) (hP : Orthonormal ℝ P) :
    (∀ Q, loss H S P (fun i=>c • P i) ≤ loss H S P Q) ↔
    ∃ h : Direction n→ℝ, Measurable h ∧ (∀ z, h z∈Icc (leftSlope H c) (rightSlope H c)) ∧
      BoxMoment S (leftSlope H c) (rightSlope H c) h := by
  constructor
  · intro ho
    obtain ⟨h,hf⟩ := necessity H hH hm hc S P hP ho
    exact representative (kink_order hH hm hc).2 hf
  · rintro ⟨f,_,_,hf⟩ Q
    exact sufficient H hH hc (kink_order hH hm hc).1 S P hP hf Q (expected_integrable hH hm Q)

end
end MuonOutlier.PolarSelector
