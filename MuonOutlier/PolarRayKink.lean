import MuonOutlier.SelectorCriterion

/-! The scalar polar-ray optimum at a prescribed length, with the original
matrix objective evaluated on the whole ray. -/
namespace MuonOutlier.PolarSelector
open MeasureTheory Filter Set SphereGain PositiveSlope Selector Matrix
open scoped Topology
noncomputable section
variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem loss_on_ray (H : ℝ→ℝ) (S : Mat n) (P : Fin n→F) (hP : Orthonormal ℝ P)
    {t : ℝ} (ht : 0≤t) : loss H S P (fun i=>t • P i)=H t-t*S.trace := by
  have hp : pairing S P P = S.trace := by
    classical
    simp [pairing,orthonormal_iff_ite.mp hP,trace,diag]
  have hr (z : Direction n) : ‖action (fun i=>t • P i) z‖=t := by
    rw [action_scale,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,frame_action_norm P hP,mul_one]
  simp only [loss,hr,integral_const,probReal_univ,one_smul,base_pairing,hp]

theorem ray_at_kink (H : ℝ→ℝ) (hH : ConvexOn ℝ (Ici 0) H) (S : Mat n)
    (P : Fin n→F) (hP : Orthonormal ℝ P) {c : ℝ} (hc : 0<c) :
    (∀ t : ℝ, 0≤t → loss H S P (fun i=>c • P i)≤loss H S P (fun i=>t • P i)) ↔
      leftSlope H c≤S.trace ∧ S.trace≤rightSlope H c := by
  have hi : c∈interior (Ici (0:ℝ)) := by simpa using hc
  simp only [loss_on_ray H S P hP hc.le]
  constructor
  · intro ho
    have hh {t : ℝ} (ht : 0≤t) : H c-c*S.trace≤H t-t*S.trace := by
      simpa only [loss_on_ray H S P hP ht] using ho t ht
    constructor
    · apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show c∉Iio c by simp)).mp
        (hH.hasDerivWithinAt_leftDeriv_of_mem_interior hi))
      have hpos : ∀ᶠ t in 𝓝[<] c, 0<t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc)
      filter_upwards [hpos,show ∀ᶠ t in 𝓝[<] c, t<c from self_mem_nhdsWithin] with t ht htc
      rw [slope_def_field]
      apply (div_le_iff_of_neg (sub_neg.mpr htc)).mpr
      nlinarith [hh ht.le]
    · apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (show c∉Ioi c by simp)).mp
        (hH.hasDerivWithinAt_rightDeriv_of_mem_interior hi))
      filter_upwards [show ∀ᶠ t in 𝓝[>] c, c<t from self_mem_nhdsWithin] with t ht
      rw [slope_def_field]
      apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
      nlinarith [hh (hc.trans ht).le]
  · rintro ⟨hl,hu⟩ t ht
    rw [loss_on_ray H S P hP ht]
    nlinarith [kink_support hH hc ht hl hu]

end
end MuonOutlier.PolarSelector
