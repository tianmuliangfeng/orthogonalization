import MuonOutlier.DirectionalCriterionPhysical

/-! The quarter-turn example on the circle. The quadratic form is the
rank-one projector onto (ζ + Tζ)/√2. -/
namespace MuonOutlier.DirectionalCriterion
open SphereGain PositiveSlope MeasureTheory Set Selector
noncomputable section
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Frame := Updates 2 Plane
def identityFrame : Frame := fun i => EuclideanSpace.single i 1
theorem identity_orthonormal : Orthonormal ℝ identityFrame := EuclideanSpace.orthonormal_single
def quarterTurn : Frame := ![identityFrame 1, -identityFrame 0]
private theorem frame_cross (z : Direction 2) :
    inner ℝ (action identityFrame z) (action quarterTurn z) = 0 := by
  simp [action,quarterTurn,Fin.sum_univ_two,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,orthonormal_iff_ite.mp identity_orthonormal,
    identity_orthonormal.norm_eq_one]
  ring
private theorem quarter_orthonormal : Orthonormal ℝ quarterTurn := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [quarterTurn,orthonormal_iff_ite.mp identity_orthonormal,identity_orthonormal.norm_eq_one]

def bisector (z : Direction 2) : Plane := action identityFrame z + action quarterTurn z
def projectorForm (z : Direction 2) : Form Plane :=
  LinearMap.mk₂ ℝ (fun u v => inner ℝ (bisector z) u * inner ℝ (bisector z) v / 2)
    (by intros; simp [inner_add_right]; ring)
    (by intros; simp [real_inner_smul_right]; ring)
    (by intros; simp [inner_add_right]; ring)
    (by intros; simp [real_inner_smul_right]; ring)
private theorem projector_entries : Entries projectorForm := by
  intro u v
  have h : Continuous (fun z => inner ℝ (bisector z) u * inner ℝ (bisector z) v / 2) := by
    unfold bisector
    fun_prop
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private theorem projector_sym (z : Direction 2) (u v : Plane) :
    projectorForm z u v = projectorForm z v u := by
  change inner ℝ (bisector z) u * inner ℝ (bisector z) v / 2 = inner ℝ (bisector z) v * inner ℝ (bisector z) u / 2
  ring
private theorem projector_pos (z : Direction 2) (u : Plane) : 0 ≤ projectorForm z u u := by
  change 0 ≤ inner ℝ (bisector z) u * inner ℝ (bisector z) u / 2
  exact div_nonneg (mul_self_nonneg _) (by norm_num)

private theorem self_frame (P : Frame) (h : Orthonormal ℝ P) (z : Direction 2) :
    inner ℝ (action P z) (action P z) = 1 := by
  rw [real_inner_self_eq_norm_sq,frame_action_norm P h,one_pow]
private theorem bisector_identity (z : Direction 2) : inner ℝ (bisector z) (action identityFrame z) = 1 := by
  rw [bisector,inner_add_left,self_frame _ identity_orthonormal,real_inner_comm,frame_cross,add_zero]
private theorem projector_cross (z : Direction 2) :
    projectorForm z (action identityFrame z) (action quarterTurn z) = 1/2 := by
  change inner ℝ (bisector z) _ * inner ℝ (bisector z) _ / 2 = _
  rw [bisector_identity,bisector,inner_add_left,frame_cross,self_frame _ quarter_orthonormal]
  norm_num

def halfIdentity := gradient (reference 2) identityFrame
private theorem halfIdentity_cross : halfIdentity quarterTurn = 0 := by
  simp [halfIdentity,gradient,PolarSelector.pairing,reference,quarterTurn,Fin.sum_univ_two,
    orthonormal_iff_ite.mp identity_orthonormal]

theorem quarter_turn_obstruction
    (H : ℝ → ℝ) (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0))
    {c ε : ℝ} (hc : 0<c) (he : 0<ε) :
    ¬ ∀ Q, objective H halfIdentity (integrated projectorForm projector_entries) ε (c • identityFrame) ≤
      objective H halfIdentity (integrated projectorForm projector_entries) ε Q := by
  intro ho
  obtain ⟨f,_,_,h⟩ := (prescribed H hH hm hc he.le _ identity_orthonormal halfIdentity projectorForm
    projector_entries projector_sym projector_pos).mp ho
  have hack := (h quarterTurn).2
  simp [test_apply,frame_cross,projector_cross,halfIdentity_cross] at hack
  exact hack.elim he.ne' hc.ne'

private theorem constant_moment {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b) :
    BoxMoment (reference 2) a b (fun _ => 1) := by
  refine ⟨integrable_const _,ae_of_all _ (fun _ => ⟨ha,hb⟩),fun i j => ?_⟩
  simp only [one_mul]
  exact ⟨coord_int i j,coord_reference i j⟩

/-- Pairing the added gradient with any matrix D gives one quarter of
the pairing with (I + T). The reference matrix is I/2. -/
theorem quarter_turn_gradient (D : Frame) :
    (∫ z, projectorForm z (action identityFrame z) (action D z) ∂uniformSphere 2) =
    (gradient (reference 2) identityFrame D + gradient (reference 2) quarterTurn D)/2 := by
  have hf : BoxMoment (reference 2) 1 1 (fun _ => 1) := constant_moment le_rfl le_rfl
  have hx := PolarSelector.expectation hf identityFrame D
  have hy := PolarSelector.expectation hf quarterTurn D
  simp only [one_mul] at hx hy
  have he (z : Direction 2) : projectorForm z (action identityFrame z) (action D z) =
      (inner ℝ (action identityFrame z) (action D z) + inner ℝ (action quarterTurn z) (action D z))/2 := by
    change (inner ℝ (bisector z) _)*(inner ℝ (bisector z) _)/2 = _
    rw [bisector_identity,one_mul,bisector,inner_add_left]
  simp only [he,integral_div,integral_add hx.1 hy.1,hx.2,hy.2]
  rfl

def normalizedBisector (z : Direction 2) : Plane := (Real.sqrt 2)⁻¹ • bisector z

theorem bisector_unit (z : Direction 2) : ‖normalizedBisector z‖ = 1 := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hn : ‖bisector z‖^2 = 2 := by
    rw [←real_inner_self_eq_norm_sq,bisector,inner_add_left,inner_add_right,inner_add_right,
      self_frame _ identity_orthonormal,self_frame _ quarter_orthonormal,frame_cross,
      real_inner_comm,frame_cross]
    norm_num
  have hn' : ‖bisector z‖ = Real.sqrt 2 := by
    nlinarith [norm_nonneg (bisector z), Real.sqrt_nonneg 2]
  rw [normalizedBisector,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hn',inv_mul_cancel₀ (by positivity)]

theorem projector_rank_one (z : Direction 2) (u v : Plane) :
    projectorForm z u v = inner ℝ (normalizedBisector z) u * inner ℝ (normalizedBisector z) v := by
  change inner ℝ (bisector z) u * inner ℝ (bisector z) v / 2 = _
  rw [normalizedBisector,real_inner_smul_left,real_inner_smul_left]
  field_simp
  rw [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]

theorem projector_norm_one (z : Direction 2) :
    (∀ u v : Plane, |projectorForm z u v| ≤ ‖u‖ * ‖v‖) ∧
    ∃ u : Plane, ‖u‖ = 1 ∧ projectorForm z u u = 1 := by
  constructor
  · intro u v
    rw [projector_rank_one,abs_mul]
    have hu := abs_real_inner_le_norm (normalizedBisector z) u
    have hv := abs_real_inner_le_norm (normalizedBisector z) v
    simp only [bisector_unit,one_mul] at hu hv
    exact mul_le_mul hu hv (abs_nonneg _) (norm_nonneg _)
  · refine ⟨_,bisector_unit z,?_⟩
    rw [projector_rank_one,real_inner_self_eq_norm_sq,bisector_unit]
    norm_num

theorem quarter_turn_zero_strength
    (H : ℝ → ℝ) (hH : ConvexOn ℝ (Ici 0) H) (hm : MonotoneOn H (Ici 0))
    {c : ℝ} (hc : 0<c) (hA : leftSlope H c = 0) (hB : 1 ≤ rightSlope H c) :
    ∀ Q, objective H halfIdentity (integrated projectorForm projector_entries) 0 (c • identityFrame) ≤
      objective H halfIdentity (integrated projectorForm projector_entries) 0 Q := by
  have hh := (PolarSelector.kink_criterion H hH hm hc (reference 2) identityFrame identity_orthonormal).2
    ⟨fun _ => 1,measurable_const,fun _ => ⟨by simp [hA],hB⟩,constant_moment (by simp [hA]) hB⟩
  simp only [objective,zero_div,zero_mul,add_zero]
  exact hh

end
end MuonOutlier.DirectionalCriterion
