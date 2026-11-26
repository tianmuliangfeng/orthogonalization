import MuonOutlier.PositiveSlope

/-! The least admissible right slope, with infinity for infeasible targets. -/
namespace MuonOutlier.PositiveSlope
open Set Filter MeasureTheory SphereGain SphereRotation Moments Matrix
open scoped ENNReal NNReal
noncomputable section
variable {n : ℕ} [NeZero n]
local notation "μ" => uniformSphere n

theorem minimum_formula (S : Mat n) (A τ : ℝ≥0) (ht : S.trace=(τ:ℝ)) (ha : A<τ) :
    minimum S A = A+((τ-A:ℝ≥0):ℝ≥0∞)*cap μ (coords n) (adjusted S A τ) := by
  let d := τ-A
  have hd : 0<d := tsub_pos_of_lt ha
  have hdr : (d:ℝ)=(τ:ℝ)-A := NNReal.coe_sub ha.le
  have hA : (A:ℝ)<τ := by exact_mod_cast ha
  have hde : (d:ℝ≥0∞)≠0 := by exact_mod_cast hd.ne'
  change minimum S A = A+(d:ℝ≥0∞)*cap μ (coords n) (adjusted S A τ)
  apply le_antisymm
  · unfold cap
    rw [sInf_eq_iInf',ENNReal.mul_iInf_of_ne hde ENNReal.coe_ne_top,ENNReal.add_iInf]
    apply le_iInf
    rintro ⟨_,K,f,rfl,H⟩
    unfold minimum
    apply sInf_le
    refine ⟨A+d*K,fun z=>(A:ℝ)+((τ:ℝ)-A)*f z,by simp,?_⟩
    simpa only [NNReal.coe_add,NNReal.coe_mul,hdr] using from_density hA K f H
  · unfold minimum
    apply le_sInf
    rintro _ ⟨B,h,rfl,H⟩
    have hr : A≤B := by exact_mod_cast (box_bounds H).1.trans (box_bounds H).2
    let K := (B-A)/d
    have hk : (K:ℝ)=((B:ℝ)-A)/((τ:ℝ)-A) := by simp [K,NNReal.coe_sub hr,hdr]
    have hc : cap μ (coords n) (adjusted S A τ)≤(K:ℝ≥0∞) := by
      unfold cap
      apply sInf_le
      exact ⟨K,_,rfl,to_density hA ht H hk⟩
    apply (add_le_add (le_rfl : (A:ℝ≥0∞)≤A) (mul_le_mul_of_nonneg_left hc (bot_le : 0≤(d:ℝ≥0∞)))).trans_eq
    have he : A+d*K=B := by
      dsimp only [K]
      rw [mul_comm d,div_mul_cancel₀ _ hd.ne',add_tsub_cancel_of_le hr]
    exact_mod_cast he

theorem cap_negative_eigenvalue (C : Mat n) (hC : C.IsHermitian) (i : Fin n) (hi : hC.eigenvalues i<0) :
    cap μ (coords n) C=⊤ := by
  rw [←cap_eigenbasis_eq C hC,cap]
  apply eq_top_iff.mpr
  apply le_sInf
  rintro _ ⟨K,f,rfl,H⟩
  have hn : 0≤∫ z,f z*coords n z i*coords n z i ∂μ := integral_nonneg_of_ae
    (H.2.1.mono (fun z hz=>by
      change 0≤f z*coords n z i*coords n z i
      nlinarith [mul_nonneg hz.1 (sq_nonneg (coords n z i))]))
  rw [(H.2.2.2 i i).2,diagonal_apply_eq] at hn
  exact (not_lt_of_ge hn hi).elim

theorem minimum_nonpositive (S : Mat n) (A τ : ℝ≥0) (ht : S.trace=(τ:ℝ)) (ha : A<τ)
    (hC : (adjusted S A τ).IsHermitian) (i : Fin n) (hi : hC.eigenvalues i≤0) :
    minimum S A=⊤ := by
  have hc : cap μ (coords n) (adjusted S A τ)=⊤ := by
    rcases hi.eq_or_lt with he | he
    · exact uniform_cap_top_of_zero_eigenvalue _ hC _ he
    · exact cap_negative_eigenvalue _ hC _ he
  rw [minimum_formula S A τ ht ha,hc,ENNReal.mul_top (by exact_mod_cast (tsub_pos_of_lt ha).ne'),add_top]

theorem boundary_iff {S : Mat n} {τ B : ℝ} (ht : S.trace=τ) (hb : τ≤B) :
    (∃ h,BoxMoment S τ B h) ↔ S=τ • reference n := by
  constructor
  · rintro ⟨h,H⟩
    have hz : (fun z=>h z-τ) =ᵐ[μ] 0 := by
      apply (integral_eq_zero_iff_of_nonneg_ae (H.2.1.mono (fun _ hz=>sub_nonneg.mpr hz.1))
        (H.1.sub (integrable_const τ))).mp
      rw [integral_sub H.1 (integrable_const τ),box_trace H,ht]
      simp
    ext i j
    rw [← (H.2.2 i j).2]
    have he : (fun z=>h z*coord i z*coord j z) =ᵐ[μ] fun z=>τ*(coord i z*coord j z) := by
      filter_upwards [hz] with z hz
      change h z-τ=0 at hz
      rw [sub_eq_zero.mp hz,mul_assoc]
    rw [integral_congr_ae he,integral_const_mul,coord_reference]
    rfl
  · rintro rfl
    refine ⟨fun _=>τ,integrable_const _,Eventually.of_forall fun _=>⟨le_rfl,hb⟩,?_⟩
    intro i j
    simp only [mul_assoc]
    exact ⟨(coord_int i j).const_mul τ,by rw [integral_const_mul,coord_reference]; rfl⟩

theorem above_trace {S : Mat n} {A B : ℝ} (ha : S.trace<A) : ¬∃ h,BoxMoment S A B h := by
  rintro ⟨h,H⟩
  exact (not_le_of_gt ha) (box_bounds H).1

end
end MuonOutlier.PositiveSlope
