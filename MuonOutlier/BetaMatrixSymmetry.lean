import MuonOutlier.SphereRotation
import MuonOutlier.BetaCutoff

/-! Sign and within-block permutation symmetries of weighted surface averages. -/
namespace MuonOutlier.BetaMatrix
open MeasureTheory SphereGain SphereRotation Moments Set
open scoped BigOperators ENNReal NNReal
noncomputable section
variable {n : ℕ}

def energy (A : Finset (Fin n)) (z : Direction n) := ∑ i ∈ A, coord i z^2

@[fun_prop] theorem energy_continuous (A : Finset (Fin n)) : Continuous (energy A) := by unfold energy; fun_prop

theorem energy_compl (A : Finset (Fin n)) (z : Direction n) : energy Aᶜ z = 1-energy A z := by
  have h : energy A z+energy Aᶜ z = 1 := (Finset.sum_add_sum_compl A _).trans (coord_sq_sum z)
  linarith

def blockTarget (A : Finset (Fin n)) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i∈A then s/A.card else (1-s)/Aᶜ.card)

def weight (A : Finset (Fin n)) (w : ℝ → ℝ) := w ∘ energy A

def entry (A : Finset (Fin n)) (w : ℝ → ℝ) (i j : Fin n) :=
  ∫ z, weight A w z*coord i z*coord j z ∂uniformSphere n

private theorem entry_rotate (A : Finset (Fin n)) {w : ℝ → ℝ} (hw : Measurable w)
    (R : Ortho n) (i j : Fin n) : (∫ z, weight A w (rotate R z)*coord i (rotate R z)*coord j (rotate R z)
      ∂uniformSphere n) = entry A w i j := by
  have hm : Measurable (rotate R) := ((R.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hf : Measurable (fun z : Direction n => weight A w z*coord i z*coord j z) := by
    unfold weight
    fun_prop
  exact (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm.trans (by rw [uniformSphere_map_rotate];rfl)

theorem off_diagonal (A : Finset (Fin n)) {w : ℝ → ℝ} (hw : Measurable w)
    {i j : Fin n} (hij : i≠j) : entry A w i j=0 := by
  let flip (k : Fin n) : ℝ ≃ₗᵢ[ℝ] ℝ := if k=i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let R : Ortho n := LinearIsometryEquiv.piLpCongrRight 2 flip
  have hc (k : Fin n) (z : Direction n) : coord k (rotate R z) = if k=i then -coord k z else coord k z := by
    change flip k (coord k z) = _
    by_cases h : k=i <;> simp [flip,h]
  have hE (z : Direction n) : energy A (rotate R z)=energy A z := by
    unfold energy
    apply Finset.sum_congr rfl
    intro k _
    rw [hc]
    split <;> simp
  have h := entry_rotate A hw R i j
  simp only [weight,Function.comp_apply,hE,hc,ite_true,ite_false,eq_self,hij.symm,mul_neg,neg_mul,integral_neg] at h
  change -(entry A w i j)=entry A w i j at h
  linarith

theorem diagonal_equal (A : Finset (Fin n)) {w : ℝ → ℝ} (hw : Measurable w)
    {i j : Fin n} (hij : i∈A ↔ j∈A) : entry A w i i=entry A w j j := by
  let π := Equiv.swap i j
  let R : Ortho n := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π
  have hc (k : Fin n) (z : Direction n) : coord k (rotate R z) = coord (π k) z := by
    change z.val ((Equiv.swap i j).symm k) = z.val ((Equiv.swap i j) k)
    rw [Equiv.symm_swap]
  have hE (z : Direction n) : energy A (rotate R z)=energy A z := by
    apply Finset.sum_equiv π _ (fun k _ => by rw [hc])
    intro k
    rcases eq_or_ne k i with rfl | hki
    · simpa [π] using hij
    rcases eq_or_ne k j with rfl | hkj
    · simpa [π] using hij.symm
    · simp [π,Equiv.swap_apply_of_ne_of_ne hki hkj]
  have h := entry_rotate A hw R i i
  simp only [weight,Function.comp_apply,hE,hc,π,Equiv.swap_apply_left] at h
  exact h.symm

theorem weighted_moments (A : Finset (Fin n)) {w : ℝ → ℝ} (hw : Measurable w)
    (hi : ∀ i j, Integrable (fun z => weight A w z*coord i z*coord j z) (uniformSphere n))
    (hwi : Integrable (weight A w) (uniformSphere n)) (hm : (∫ z, weight A w z ∂uniformSphere n)=1)
    (s : ℝ) (hs : (∫ z, weight A w z*energy A z ∂uniformSphere n)=s) :
    ∀ i j, entry A w i j=blockTarget A s i j := by
  have hsum (S : Finset (Fin n)) : (∫ z, weight A w z*energy S z ∂uniformSphere n) =
      ∑ i ∈ S, entry A w i i := by
    unfold energy entry
    simp only [Finset.mul_sum,sq,← mul_assoc,integral_finsetSum _ (fun i _ => hi i i)]
  have hEi : Integrable (fun z => weight A w z*energy A z) (uniformSphere n) := by
    simp only [energy,Finset.mul_sum,sq,← mul_assoc]
    exact integrable_finsetSum _ fun i _ => hi i i
  have hsc : (∫ z, weight A w z*energy Aᶜ z ∂uniformSphere n)=1-s := by
    simp only [energy_compl,mul_sub,mul_one,integral_sub hwi hEi,hm,hs]
  intro i j
  by_cases hij : i=j
  · subst j
    rw [blockTarget,Matrix.diagonal_apply_eq]
    by_cases h : i∈A
    · rw [ite_eq_left h,eq_div_iff (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i,h⟩))]
      rw [hsum] at hs
      rw [← hs]
      calc _ = ∑ k ∈ A, entry A w i i := by simp [mul_comm]
           _ = _ := Finset.sum_congr rfl (fun k hk => diagonal_equal A hw ⟨fun _=>hk,fun _=>h⟩)
    · have hc := Finset.mem_compl.mpr h
      rw [ite_eq_right h,eq_div_iff (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i,hc⟩))]
      rw [hsum] at hsc
      rw [← hsc]
      calc _ = ∑ k ∈ Aᶜ, entry A w i i := by simp [mul_comm]
           _ = _ := Finset.sum_congr rfl (fun k hk => diagonal_equal A hw ⟨fun x => (h x).elim,fun x => (Finset.mem_compl.mp hk x).elim⟩)
  · rw [off_diagonal A hw hij,blockTarget,Matrix.diagonal_apply_ne _ hij]

end
end MuonOutlier.BetaMatrix

