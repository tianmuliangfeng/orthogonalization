import MuonOutlier.SelectorCriterion

/-! Attainment of the directional support formula in Appendix A. -/
namespace MuonOutlier.PolarSelector
open Set Filter MeasureTheory Selector SphereGain PositiveSlope
open scoped Topology
noncomputable section
variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def pairDir (P D : Fin n→F) (z : Direction n) := inner ℝ (action P z) (action D z)

def supportValues (A B : ℝ) (S : Mat n) (P D : Fin n→F) : Set ℝ :=
  (fun f : Direction n→ℝ => (∫ z,f z*pairDir P D z ∂uniformSphere n)-pairing S P D) ''
    {f | Measurable f ∧ ∀ z,f z∈Icc A B}

theorem directional_support (H : ℝ→ℝ) (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0))
    {c : ℝ} (hc : 0<c) (S : Mat n) (P D : Fin n→F) (hP : Orthonormal ℝ P) :
    let A := leftSlope H c
    let B := rightSlope H c
    let v := (∫ z,max (A*pairDir P D z) (B*pairDir P D z) ∂uniformSphere n)-pairing S P D
    Tendsto (fun t:ℝ=>(loss H S P (fun i=>c • P i+t • D i)-loss H S P (fun i=>c • P i))/t) (𝓝[>] 0) (𝓝 v) ∧
    IsGreatest (supportValues A B S P D) v := by
  let A := leftSlope H c
  let B := rightSlope H c
  let d := pairDir P D
  let μ := uniformSphere n
  have hA : 0≤A := (kink_order hH hm hc).1
  have hAB : A≤B := (kink_order hH hm hc).2
  have hd : Continuous d := (action_continuous P).inner (action_continuous D)
  have hi : Integrable d μ := hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpay (z : Direction n) : ‖action (fun i=>c • P i) z‖=c := by
    rw [action_scale,norm_smul,Real.norm_eq_abs,abs_of_pos hc,frame_action_norm P hP,mul_one]
  constructor
  · apply ((expected_right_derivative hH hm hc P D hP).sub_const (pairing S P D)).congr'
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin] with t ht
    simp only [loss,action_perturb,hpay,integral_const,probReal_univ,one_smul,pairing_perturb,base_pairing]
    field_simp [ht.ne']
    ring
  · let f := fun z => if 0≤d z then B else A
    have hf : Measurable f := Measurable.ite (measurableSet_le measurable_const hd.measurable) measurable_const measurable_const
    have hp (z : Direction n) : f z*d z = max (A*d z) (B*d z) := by
      dsimp only [f]
      split_ifs with hz
      · exact (max_eq_right (mul_le_mul_of_nonneg_right hAB hz)).symm
      · exact (max_eq_left (mul_le_mul_of_nonpos_right hAB (le_of_not_ge hz))).symm
    constructor
    · refine ⟨f,⟨hf,fun z=>?_⟩,?_⟩
      · change A≤f z ∧ f z≤B
        dsimp only [f]
        split_ifs
        all_goals first | exact ⟨hAB,le_rfl⟩ | exact ⟨le_rfl,hAB⟩
      · change (∫ z, f z*d z ∂μ)-_=_
        simp only [hp,A,B,d,μ]
    · rintro _ ⟨g,⟨hgm,hg⟩,rfl⟩
      apply sub_le_sub_right
      have hgi := hi.bdd_mul hgm.aestronglyMeasurable (ae_of_all _ fun z=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (hA.trans (hg z).1)]
        exact (hg z).2)
      apply integral_mono hgi ((hi.const_mul A).sup (hi.const_mul B))
      intro z
      by_cases hz : 0≤d z
      · exact (mul_le_mul_of_nonneg_right (hg z).2 hz).trans (le_max_right ..)
      · exact (mul_le_mul_of_nonpos_right (hg z).1 (le_of_not_ge hz)).trans (le_max_left ..)

end
end MuonOutlier.PolarSelector
