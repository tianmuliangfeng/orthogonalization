import MuonOutlier.SelectorAffine
import MuonOutlier.PositiveSlope
import MuonOutlier.Selector

/-! The linear gain for a rectangular update and a gradient G=P S.
Column coordinates in the input identify a single multiplier for the
whole matrix, allowing arbitrary rotations of its right singular basis. -/
namespace MuonOutlier.PolarSelector
open MeasureTheory Filter Set SphereGain MatrixTests PositiveSlope
open scoped BigOperators
noncomputable section
variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def pairing (S : Mat n) (P Q : Fin n→F) := ∑ i, ∑ j, S i j * inner ℝ (P i) (Q j)

def loss (H : ℝ→ℝ) (S : Mat n) (P Q : Fin n→F) :=
  (∫ z, H ‖action Q z‖ ∂uniformSphere n) - pairing S P Q

def testDirection (L : Test n) (P : Fin n→F) (j : Fin n) : F :=
  ∑ i, coefficient L i j • P i

theorem test_coordinate (P : Fin n→F) (hP : Orthonormal ℝ P) (L : Test n) (i j : Fin n) :
    inner ℝ (P i) (testDirection L P j)=coefficient L i j := by
  classical
  simp [testDirection,inner_sum,real_inner_smul_right,orthonormal_iff_ite.mp hP]

theorem test_target (S : Mat n) (P : Fin n→F) (hP : Orthonormal ℝ P) (L : Test n) :
    pairing S P (testDirection L P)=L (asTuple S) := by
  rw [expand_functional]
  simp only [pairing,test_coordinate P hP,asTuple,mul_comm]

theorem action_pair (P D : Fin n→F) (z : Direction n) :
    inner ℝ (action P z) (action D z)=pairing (projector (fun i=>coord i z)) P D := by
  unfold action pairing
  rw [sum_inner]
  simp [projector,inner_sum,real_inner_smul_left,real_inner_smul_right,
    mul_assoc,mul_comm]

theorem from_support [NeZero n] {a b : ℝ} (hab : a≤b) (S : Mat n)
    (P : Fin n→F) (hP : Orthonormal ℝ P) (h : ∀ D : Fin n→F, pairing S P D ≤
      ∫ z, max (a*inner ℝ (action P z) (action D z)) (b*inner ℝ (action P z) (action D z)) ∂uniformSphere n) :
    ∃ f, BoxMoment S a b f := by
  let σ : FiniteMeasure (Direction n) := ⟨uniformSphere n,inferInstance⟩
  let _ : IsProbabilityMeasure (σ:Measure (Direction n)) := by change IsProbabilityMeasure (uniformSphere n); infer_instance
  let φ := Halfspace.products (fun (z : Direction n) i=>coord i z) coord_continuous
  have hw (L : Test n) : L (asTuple S) ≤
      ∫ z, max (a*L (fun i=>φ i z)) (b*L (fun i=>φ i z)) ∂(σ:Measure (Direction n)) := by
    have ht := h (testDirection L P)
    simp only [action_pair,test_target _ P hP] at ht
    exact ht
  obtain ⟨f,hfi,hb,hm⟩ := SelectorSet.affine_selector φ σ hab hw
  refine ⟨f,hfi,hb,fun i j => ?_⟩
  have hi := hm (i,j)
  change Integrable (fun z=>f z*(coord i z*coord j z)) (uniformSphere n) ∧
    (∫ z, f z*(coord i z*coord j z) ∂uniformSphere n)=S i j at hi
  simpa only [mul_assoc] using hi

theorem expectation {a b : ℝ} {S : Mat n} {h : Direction n→ℝ} (hf : BoxMoment S a b h)
    (P Q : Fin n→F) :
    Integrable (fun z=>h z*inner ℝ (action P z) (action Q z)) (uniformSphere n) ∧
    (∫ z,h z*inner ℝ (action P z) (action Q z) ∂uniformSphere n)=pairing S P Q := by
  let μ := uniformSphere n
  have hexp (z : Direction n) : h z * inner ℝ (action P z) (action Q z) =
      ∑ i, ∑ j, h z * coord i z * coord j z * inner ℝ (P i) (Q j) := by
    unfold action
    rw [sum_inner]
    simp [inner_sum,real_inner_smul_left,real_inner_smul_right,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]
  have ht i j := (hf.2.2 i j).1.mul_const (inner ℝ (P i) (Q j))
  simp_rw [hexp]
  refine ⟨integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>ht i j,?_⟩
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>ht i j))]
  simp_rw [integral_finsetSum _ (fun j _=>ht _ j),integral_mul_const]
  change (∑ i, ∑ j, (∫ z, h z*coord i z*coord j z ∂uniformSphere n)*_) = _
  simp only [fun i j=>(hf.2.2 i j).2,pairing]

theorem action_perturb (P D : Fin n→F) (z : Direction n) (c t : ℝ) :
    action (fun i=>c • P i+t • D i) z=c • action P z+t • action D z := by
  simp only [action,Finset.smul_sum,smul_add,smul_smul,Finset.sum_add_distrib,mul_comm (coord _ z)]

theorem action_scale (P : Fin n→F) (z : Direction n) (c : ℝ) :
    action (fun i=>c • P i) z=c • action P z := by
  simp only [action,Finset.smul_sum,smul_smul,mul_comm (coord _ z)]

theorem pairing_perturb (S : Mat n) (P D : Fin n→F) (c t : ℝ) :
    pairing S P (fun i=>c • P i+t • D i)=c*pairing S P P+t*pairing S P D := by
  simp [pairing,inner_add_right,real_inner_smul_right,Finset.sum_add_distrib,mul_add,
    Finset.mul_sum,mul_left_comm]

theorem base_pairing (S : Mat n) (P : Fin n→F) (c : ℝ) :
    pairing S P (fun i=>c • P i)=c*pairing S P P := by
  simpa using pairing_perturb S P P c 0

theorem sufficient [NeZero n] (H : ℝ→ℝ) (hH : ConvexOn ℝ (Ici 0) H)
    {c : ℝ} (hc : 0<c) (ha : 0≤derivWithin H (Iio c) c) (S : Mat n)
    (P : Fin n→F) (hP : Orthonormal ℝ P) {h : Direction n→ℝ}
    (hf : BoxMoment S (derivWithin H (Iio c) c) (derivWithin H (Ioi c) c) h)
    (Q : Fin n→F) (hi : Integrable (fun z=>H ‖action Q z‖) (uniformSphere n)) :
    loss H S P (fun i=>c • P i) ≤ loss H S P Q := by
  let μ := uniformSphere n
  obtain ⟨hiQ,heQ⟩ := expectation hf P Q
  obtain ⟨hiP,heP⟩ := expectation hf P P
  have hP1 (z : Direction n) : inner ℝ (action P z) (action P z)=1 := by
    rw [real_inner_self_eq_norm_sq,frame_action_norm P hP,one_pow]
  have hpay (z : Direction n) : ‖action (fun i=>c • P i) z‖=c := by
    rw [action_scale,norm_smul,Real.norm_eq_abs,abs_of_pos hc,frame_action_norm P hP,mul_one]
  simp only [hP1,mul_one] at heP
  have he (z) : h z*(inner ℝ (action P z) (action Q z)-c)=h z*inner ℝ (action P z) (action Q z)-h z*c := mul_sub _ _ _
  have hi' : Integrable (fun z=>h z*(inner ℝ (action P z) (action Q z)-c)) μ := by
    simp only [he]
    exact hiQ.sub (hf.1.mul_const c)
  have hsel := Selector.selector_sufficient μ hH hc h (action P) (action Q) (pairing S P Q)
    (c*pairing S P P) (hf.2.1.mono fun z hz => ⟨ha.trans hz.1,hz.1,hz.2,frame_action_norm P hP _⟩) hi' hi
  have hh : (∫ z, h z*(inner ℝ (action P z) (action Q z)-c) ∂μ)=pairing S P Q-c*pairing S P P := by
    simp only [he]
    change (∫ z, h z*inner ℝ (action P z) (action Q z)-h z*c ∂uniformSphere n) = _
    rw [integral_sub hiQ (hf.1.mul_const c),integral_mul_const,heQ,heP,mul_comm c]
  have ht := hsel hh
  simp only [loss,hpay,integral_const,probReal_univ,one_smul,base_pairing]
  linarith

end
end MuonOutlier.PolarSelector
