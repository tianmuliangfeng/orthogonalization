import MuonOutlier.DirectionalLaws

/-! Finite-width comparison for an arbitrary bounded directional cost (Appendix A).
The pointwise quadratic form may depend on the entire input. -/
namespace MuonOutlier.DirectionalArbitrary
open Set MeasureTheory MatrixBlockObjective DirectionalProjection DirectionalLaws
  SpectralSequence BlockSymmetry
open scoped BigOperators
noncomputable section
variable {n : ℕ} {J F : Type*} [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def perturbed (μ : Measure (Input (Fin n))) (B : ℝ) (L : Layout J n) (P : Fin n → F)
    (M : Input (Fin n) → F →L[ℝ] F) (ε : ℝ) (Q : Fin n → F) : ℝ :=
  -rectLoss μ 1 B (L.level ∘ tag L) P Q -
    ε/2 * ∫ x, inner ℝ (act Q x) (M x (act Q x)) ∂μ

def best (μ : Measure (Input (Fin n))) (B : ℝ) (L : Layout J n) (P : Fin n → F)
    (M : Input (Fin n) → F →L[ℝ] F) (ε : ℝ) (ray : Bool) : EReal :=
  if ray then ⨆ t : Ici (0:ℝ), ((perturbed μ B L P M ε (fun i => t.val • P i) : ℝ):EReal)
  else ⨆ Q, ((perturbed μ B L P M ε Q : ℝ):EReal)

/-- The scalar amplitude is the inner product with the normalized output-block
direction from the manuscript, also when the input block vanishes. -/
theorem amplitude_inner (L : Layout J n) (P Q : Fin n → F) (j : J) (x : Input (Fin n)) :
    amplitude (tag L) j (compress P Q) x =
      inner ℝ ((Real.sqrt (mass (tag L) j x))⁻¹ •
        (∑ i, if tag L i=j then x i • P i else 0)) (act Q x) := by
  rw [real_inner_smul_left, sum_inner]
  unfold amplitude
  rw [div_eq_inv_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : tag L i=j
  · simp [h,real_inner_smul_left,act,squareAct,compress,inner_sum,real_inner_smul_right,Finset.mul_sum,mul_comm,mul_assoc,mul_left_comm]
  · simp [h]

theorem aligned_energy {μ : Measure (Input (Fin n))} (hm : ∀ i, Integrable (fun x : Input (Fin n) => (x i)^2) μ)
    (hcov : ∀ i, (∫ x : Input (Fin n), (x i)^2 ∂μ) = (n:ℝ)⁻¹)
    (L : Layout J n) (P : Fin n → F) (hP : Orthonormal ℝ P) (d : J → ℝ) :
    let Q := fun i => d (tag L i) • P i
    Integrable (fun x => ‖act Q x‖^2) μ ∧
      (∫ x, ‖act Q x‖^2 ∂μ) = ∑ j, (d j)^2 * fraction L j := by
  simp_rw [frame_norm_sq P hP,mul_pow]
  have hint i : Integrable (fun x : Input (Fin n) => (x i)^2 * (d (tag L i))^2) μ :=
    (hm i).mul_const _
  refine ⟨integrable_finsetSum _ fun i _ => hint i,?_⟩
  rw [integral_finsetSum _ fun i _ => hint i]
  simp_rw [integral_mul_const,hcov]
  rw [← L.index.sum_comp (fun i => (n:ℝ)⁻¹ * (d (tag L i))^2),Fintype.sum_sigma]
  simp [tag,fraction,div_eq_mul_inv,nsmul_eq_mul,mul_assoc,mul_comm,mul_left_comm]

theorem bracket [NeZero n] {μ : Measure (Input (Fin n))} [IsProbabilityMeasure μ]
    (hi : Invariant μ) (hm : ∀ i, (∫ x : Input (Fin n), (x i)^2 ∂μ) = (n:ℝ)⁻¹)
    (L : Layout J n) (P : Fin n → F) (hP : Orthonormal ℝ P)
    (M : Input (Fin n) → F →L[ℝ] F)
    (hmM : ∀ Q, AEStronglyMeasurable (fun x => inner ℝ (act Q x) (M x (act Q x))) μ)
    (hM : ∀ x y, 0≤ inner ℝ y (M x y) ∧ inner ℝ y (M x y) ≤ ‖y‖^2)
    {B ε : ℝ} (hB : 0≤B) (hε : 0≤ε) (ray : Bool) :
    value μ B L P (fun _ => ε/2) ray ≤ best μ B L P M ε ray ∧
      best μ B L P M ε ray ≤ value μ B L P (fun _ => 0) ray := by
  have upper (Q : Fin n → F) : perturbed μ B L P M ε Q ≤
      -loss μ 1 B (tag L) L.level (fun _ => 0) P Q := by
    simp only [perturbed,loss,charge,zero_mul,Finset.sum_const_zero,add_zero]
    exact sub_le_self _ (mul_nonneg (by positivity) (integral_nonneg fun x => (hM x _).1))
  have lower (d : J → ℝ) :
      -squareLoss μ 1 B (L.level ∘ tag L) (diagBy (tag L) d) - coeff L (fun _ => ε/2) d ≤
      perturbed μ B L P M ε (fun i => d (tag L i) • P i) := by
    let Q := fun i => d (tag L i) • P i
    obtain ⟨hint,he⟩ := aligned_energy (finite_inputs hm).2 hm L P hP d
    have hqi : Integrable (fun x => inner ℝ (act Q x) (M x (act Q x))) μ := by
      apply hint.mono' (hmM Q)
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (hM x _).1]
      exact (hM x _).2
    have hle := integral_mono hqi hint (fun x => (hM x (act Q x)).2)
    rw [he] at hle
    simp only [perturbed,rectLoss_block μ 1 B (L.level ∘ tag L) P hP (tag L) d]
    apply sub_le_sub_left
    have heq : coeff L (fun _ => ε/2) d = ε/2 * ∑ j, d j^2 * fraction L j := by
      simp [coeff,Finset.mul_sum,mul_assoc]
    rw [heq]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  constructor
  · rw [finite_values hi hm hB L P hP _ (fun _ => by positivity) ray]
    apply iSup_le
    intro d
    cases ray with
    | false =>
      exact le_iSup_of_le (fun i => d.val (tag L i) • P i) (EReal.coe_le_coe_iff.mpr (lower d.val))
    | true =>
      let j := tag L (⟨0,Nat.pos_of_ne_zero (NeZero.ne n)⟩ : Fin n)
      let t : Ici (0:ℝ) := ⟨d.val j,d.property.2 j⟩
      apply le_iSup_of_le t
      have he (i : Fin n) : d.val (tag L i) = t.val := d.property.1 (tag L i) j
      exact EReal.coe_le_coe_iff.mpr (by simpa only [he] using lower d.val)
  · cases ray <;> apply iSup_mono <;> intro q <;> exact EReal.coe_le_coe_iff.mpr (upper _)

end
end MuonOutlier.DirectionalArbitrary
