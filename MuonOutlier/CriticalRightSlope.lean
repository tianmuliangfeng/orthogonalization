import MuonOutlier.CapAttainment
import MuonOutlier.PolarRayKink

/-! The extended-real critical slope equals the actual matrix optimality
threshold, with equality allowed. Every ordered nonnegative slope pair
is realized by a finite convex nondecreasing radial penalty. -/
namespace MuonOutlier.PolarSelector
open MeasureTheory Set Selector PositiveSlope SphereGain SphereRotation Moments
open scoped NNReal ENNReal
noncomputable section
variable {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem threshold_iff (S : Mat n) (P : Fin n→F) (hP : Orthonormal ℝ P)
    (H : ℝ→ℝ) (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0))
    {c : ℝ} (hc : 0<c) {A B τ : ℝ≥0} (ht : S.trace=(τ:ℝ)) (ha : A<τ)
    (hl : leftSlope H c=(A:ℝ)) (hr : rightSlope H c=(B:ℝ)) :
    (∀ Q, loss H S P (fun i=>c • P i)≤loss H S P Q) ↔
      (A:ℝ≥0∞)+((τ-A:ℝ≥0):ℝ≥0∞)*cap (uniformSphere n) (coords n) (adjusted S A τ)≤B := by
  rw [kink_criterion H hH hm hc S P hP,hl,hr,←minimum_formula S A τ ht ha]
  constructor
  · rintro ⟨h,_,_,hb⟩
    exact sInf_le ⟨B,h,rfl,hb⟩
  · intro hB
    have hfin : cap (uniformSphere n) (coords n) (adjusted S A τ)≠⊤ := by
      rintro hh
      rw [minimum_formula S A τ ht ha,hh,ENNReal.mul_top (by exact_mod_cast (tsub_pos_of_lt ha).ne'),add_top] at hB
      exact ENNReal.coe_ne_top (top_le_iff.mp hB)
    obtain ⟨he,f,hf,hall,hbox⟩ := CapAttainment.right_slope ht ha hfin
    have hle := ENNReal.coe_le_coe.mp (he ▸ hB)
    have hreal : ((A+(τ-A)*(cap (uniformSphere n) (coords n) (adjusted S A τ)).toNNReal : ℝ≥0):ℝ)≤B :=
      by exact_mod_cast hle
    exact ⟨f,hf,fun z=>⟨(hall z).1,(hall z).2.trans hreal⟩,hbox.1,
      hbox.2.1.mono (fun _ hz=>⟨hz.1,hz.2.trans hreal⟩),hbox.2.2⟩

def prescribedPenalty (a b c x : ℝ) := a*c+max (a*(x-c)) (b*(x-c))

theorem prescribed_slopes {a b : ℝ} (ha : 0≤a) (hab : a≤b) (c : ℝ) :
    ConvexOn ℝ (Ici 0) (prescribedPenalty a b c) ∧ MonotoneOn (prescribedPenalty a b c) (Ici 0) ∧
      leftSlope (prescribedPenalty a b c) c=a ∧ rightSlope (prescribedPenalty a b c) c=b := by
  have hlin (d : ℝ) : ConvexOn ℝ (Ici 0) (fun x=>d*(x-c)) := by
    refine ⟨convex_Ici _,?_⟩
    intro x _ y _ s t _ _ h
    simp only [smul_eq_mul]
    nlinarith only [congrArg (fun z : ℝ=>d*c*z) h]
  have hd (d : ℝ) : HasDerivAt (fun x=>a*c+d*(x-c)) d c := by
    simpa using ((((hasDerivAt_id c).sub_const c).const_mul d).const_add (a*c))
  have he (d : ℝ) : a*c+d*(c-c)=prescribedPenalty a b c c := by simp [prescribedPenalty]
  refine ⟨?_,?_,?_,?_⟩
  · exact (convexOn_const (a*c) (convex_Ici _)).add ((hlin a).sup (hlin b))
  · intro x _ y _ hxy
    exact add_le_add le_rfl (max_le_max (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy c) ha)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy c) (ha.trans hab)))
  · apply HasDerivWithinAt.derivWithin _ (uniqueDiffWithinAt_Iio c)
    apply (hd a).hasDerivWithinAt.congr _ (he a).symm
    intro x hx
    exact congrArg (a*c+·) (max_eq_left (mul_le_mul_of_nonpos_right hab (sub_nonpos.mpr (le_of_lt hx))))
  · apply HasDerivWithinAt.derivWithin _ (uniqueDiffWithinAt_Ioi c)
    apply (hd b).hasDerivWithinAt.congr _ (he b).symm
    intro x hx
    exact congrArg (a*c+·) (max_eq_right (mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr (le_of_lt hx))))

end
end MuonOutlier.PolarSelector
