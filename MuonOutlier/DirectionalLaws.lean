import MuonOutlier.DirectionalProjection
import MuonOutlier.MatchedMatrixInputs
import MuonOutlier.SpectralMatrixComparison

/-! The unit sphere and the two product radial laws in Proposition A.2. -/
namespace MuonOutlier.DirectionalLaws
open MeasureTheory ProbabilityTheory SphereGain MatrixBlockObjective MatchedMatrix ShellMatrix
  SpectralSequence SpectralMatrixLimit DirectionalProjection BlockSymmetry Set
open scoped BigOperators
noncomputable section

variable {n : ℕ} [NeZero n] {J F : Type*} [Fintype J] [DecidableEq J]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem sphere_moment (i : Fin n) :
    (∫ x : Input (Fin n), (x i)^2 ∂ambientSphere n) = (n:ℝ)⁻¹ := by
  rw [ambientSphere,integral_map measurable_subtype_coe.aemeasurable (by fun_prop)]
  simpa [coord,sq] using isotropic_of_rotationInvariant _ uniformSphere_rotationInvariant i i

theorem product_moment (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (h : (∫ r, r^2 ∂ρ) = 1) (i : Fin n) :
    (∫ x : Input (Fin n), (x i)^2 ∂shellLaw (ρ.prod (uniformSphere n))) = (n:ℝ)⁻¹ := by
  rw [shellLaw,inputLaw,integral_map (by fun_prop) (by fun_prop)]
  change (∫ w : Pair n, (w.1 * coord i w.2)^2 ∂_) = _
  simp_rw [mul_pow]
  rw [integral_prod_mul (fun r : ℝ => r^2) (fun z => coord i z ^ 2),h,one_mul]
  simpa [sq] using isotropic_of_rotationInvariant _ uniformSphere_rotationInvariant i i

theorem product_invariant (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Invariant (shellLaw (ρ.prod (uniformSphere n))) := by
  intro e
  let f : Pair n → Input (Fin n) := fun w => w.1 • w.2.val
  let g := Prod.map (id : ℝ → ℝ) (rotate e)
  have hr : Measurable (rotate e) := ((e.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  have hg : Measurable g := measurable_id.prodMap hr
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hrot : (ρ.prod (uniformSphere n)).map g = ρ.prod (uniformSphere n) := by
    rw [show g = Prod.map id (rotate e) from rfl,←Measure.map_prod_map ρ _ measurable_id hr,
      Measure.map_id,uniformSphere_map_rotate]
  change (((ρ.prod (uniformSphere n)).map f).map e) = _
  rw [Measure.map_map e.continuous.measurable hf]
  have he : e ∘ f = f ∘ g := by funext w; exact e.map_smul _ _
  rw [he,←Measure.map_map hf hg,hrot]
  rfl

theorem finite_inputs {μ : Measure (Input (Fin n))} [IsProbabilityMeasure μ]
    (h : ∀ i, (∫ x : Input (Fin n), (x i)^2 ∂μ) = (n:ℝ)⁻¹) :
    Integrable id μ ∧ ∀ i, Integrable (fun x : Input (Fin n) => (x i)^2) μ := by
  have h2 i : Integrable (fun x : Input (Fin n) => (x i)^2) μ :=
    Integrable.of_integral_ne_zero (by rw [h i]; exact inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)))
  have hn : Integrable (fun x : Input (Fin n) => ∑ i, (x i)^2) μ :=
    integrable_finsetSum _ fun i _ => h2 i
  refine ⟨((integrable_const (μ := μ) (1:ℝ)).add hn).mono' aestronglyMeasurable_id ?_,h2⟩
  filter_upwards with x
  change ‖x‖ ≤ 1 + ∑ i, (x i)^2
  rw [←EuclideanSpace.real_norm_sq_eq]
  nlinarith [sq_nonneg (‖x‖-1)]

omit [NeZero n] in
theorem fraction_sum (L : Layout J n) (j : J) :
    (∑ i, if tag L i = j then (n:ℝ)⁻¹ else 0) = fraction L j := by
  rw [← L.index.sum_comp (fun i => if tag L i = j then (n:ℝ)⁻¹ else 0), Fintype.sum_sigma]
  simp [tag,fraction,div_eq_mul_inv,nsmul_eq_mul,Finset.sum_ite_irrel]

/-- Finite-width values over all rectangular matrices and over the common-step ray. -/
def value (μ : Measure (Input (Fin n))) (B : ℝ) (L : Layout J n) (P : Fin n → F) (w : J → ℝ)
    (ray : Bool) : EReal :=
  if ray then ⨆ t : Ici (0:ℝ), ((-loss μ 1 B (tag L) L.level w P (fun i => t.val • P i) : ℝ):EReal)
  else ⨆ Q, ((-loss μ 1 B (tag L) L.level w P Q : ℝ):EReal)

def coeff (L : Layout J n) (w : J → ℝ) (d : J → ℝ) : ℝ :=
  ∑ j, w j * (d j)^2 * fraction L j

theorem finite_values {μ : Measure (Input (Fin n))} [IsProbabilityMeasure μ]
    (hi : Invariant μ) (hm : ∀ i, (∫ x : Input (Fin n), (x i)^2 ∂μ) = (n:ℝ)⁻¹)
    {B : ℝ} (hB : 0≤B) (L : Layout J n) (P : Fin n → F) (hP : Orthonormal ℝ P)
    (w : J → ℝ) (hw : ∀ j, 0≤w j) (ray : Bool) :
    value μ B L P w ray =
      ⨆ d : GaussianOptimum.allowed (if ray then GaussianOptimum.common else univ),
        ((-squareLoss μ 1 B (L.level ∘ tag L) (diagBy (tag L) d.val) - coeff L w d.val : ℝ):EReal) := by
  obtain ⟨hint,h2⟩ := finite_inputs hm
  cases ray with
  | false =>
    unfold value
    simp only [Bool.false_eq_true,ite_false]
    rw [block_reduction hint h2 hi 1 B zero_le_one hB _ _ w L.level_nonneg hw P hP]
    simp_rw [hm,fraction_sum,neg_add']
    exact free_block_sup (fun y => -squareLoss μ 1 B (L.level ∘ tag L) (diagBy (tag L) y) - coeff L w y)
  | true =>
    unfold value
    simp only [ite_true]
    have h (t : Ici (0:ℝ)) :
        -loss μ 1 B (tag L) L.level w P (fun i => t.val • P i) =
        -squareLoss μ 1 B (L.level ∘ tag L) (diagBy (tag L) (fun _ => t.val)) - coeff L w (fun _ => t.val) := by
      have he : compress P (fun i => t.val • P i) = diagBy (tag L) (fun _ => t.val) := by
        funext i j
        unfold compress diagBy
        rw [real_inner_smul_right,orthonormal_iff_ite.mp hP]
        by_cases hi : i=j <;> simp [hi]
      unfold loss coeff
      rw [he,charge_aligned h2]
      simp_rw [hm,fraction_sum]
      rw [show (fun i => t.val • P i) = (fun i => (fun _ : J => t.val) (tag L i) • P i) from rfl,
        rectLoss_block μ 1 B (L.level ∘ tag L) P hP (tag L) (fun _ : J => t.val)]
      ring
    simp_rw [h]
    letI : Nonempty J := ⟨tag L (⟨0,Nat.pos_of_ne_zero (NeZero.ne n)⟩ : Fin n)⟩
    exact constant_sup (fun y => -squareLoss μ 1 B (L.level ∘ tag L) (diagBy (tag L) y) - coeff L w y)

end
end MuonOutlier.DirectionalLaws
