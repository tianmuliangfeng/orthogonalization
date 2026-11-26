import MuonOutlier.QuadraticSign
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Invariance of two independent standard Gaussian vectors under simultaneous
coordinate-plane rotations. -/
namespace MuonOutlier.QuadraticSmallBall
open MeasureTheory ProbabilityTheory Real WithLp
open scoped BigOperators
noncomputable section

abbrev white (ι : Type*) [Fintype ι] := Measure.pi (fun _ : ι => gaussianReal 0 1)

def rotatePair {ι : Type*} (t : ℝ) (p : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  (fun i => cos t * p.1 i + sin t * p.2 i, fun i => -sin t * p.1 i + cos t * p.2 i)

private def liftPair {ι : Type*} (t : ℝ) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    EuclideanSpace ℝ (ι ⊕ ι) :=
  toLp 2 (Sum.elim (fun i => cos t * x (.inl i) + sin t * x (.inr i))
    (fun i => -sin t * x (.inl i) + cos t * x (.inr i)))

private theorem lift_inverse {ι : Type*} (t : ℝ) (x : EuclideanSpace ℝ (ι ⊕ ι)) :
    liftPair (-t) (liftPair t x) = x := by
  ext i
  cases i with
  | inl j =>
    simp only [liftPair, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, cos_neg, sin_neg]
    nlinarith [congrArg (fun z : ℝ => z * x (Sum.inl j)) (sin_sq_add_cos_sq t)]
  | inr j =>
    simp only [liftPair, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr, cos_neg, sin_neg]
    nlinarith [congrArg (fun z : ℝ => z * x (Sum.inr j)) (sin_sq_add_cos_sq t)]

private def rotationIsometry (ι : Type*) [Fintype ι] (t : ℝ) :
    EuclideanSpace ℝ (ι ⊕ ι) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun := liftPair t
  invFun := liftPair (-t)
  left_inv := lift_inverse t
  right_inv x := by simpa only [neg_neg] using lift_inverse (-t) x
  map_add' x y := by
    ext i
    cases i <;> simp [liftPair, mul_add] <;> ring
  map_smul' c x := by
    ext i
    cases i <;> simp [liftPair] <;> ring
  norm_map' x := by
    change ‖liftPair t x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fintype.sum_sum_type, liftPair, PiLp.toLp_apply, Sum.elim_inl, Sum.elim_inr,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    nlinarith [congrArg (fun z : ℝ => z*(x (Sum.inl i)^2+x (Sum.inr i)^2)) (sin_sq_add_cos_sq t)]

/-- Plane rotation preserves the joint product law, including independence
of the two rotated vectors. -/
theorem rotatePair_preserves {ι : Type*} [Fintype ι] (t : ℝ) :
    MeasurePreserving (@rotatePair ι t) ((white ι).prod (white ι)) ((white ι).prod (white ι)) := by
  let idx := ι ⊕ ι
  let p := (MeasurableEquiv.toLp 2 (idx → ℝ))
  have hto : MeasurePreserving p (white idx) (stdGaussian (EuclideanSpace ℝ idx)) :=
    ⟨p.measurable, map_pi_eq_stdGaussian⟩
  have hr : MeasurePreserving (rotationIsometry ι t) (stdGaussian (EuclideanSpace ℝ idx))
      (stdGaussian (EuclideanSpace ℝ idx)) :=
    ⟨(rotationIsometry ι t).continuous.measurable, stdGaussian_map _⟩
  have hsplit := measurePreserving_sumPiEquivProdPi (fun _ : idx => gaussianReal 0 1)
  have hjoin := measurePreserving_sumPiEquivProdPi_symm (fun _ : idx => gaussianReal 0 1)
  exact hsplit.comp (hto.symm.comp (hr.comp (hto.comp hjoin)))

/-- The diagonal quadratic form divided by two, using the paper's scale. -/
def halfQuad {ι : Type*} [Fintype ι] (a : ι → ℝ) (g : ι → ℝ) : ℝ :=
  ∑ i, (a i/2) * (g i)^2

def diffQuad {ι : Type*} [Fintype ι] (a : ι → ℝ) (g : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  halfQuad a g.1 - halfQuad a g.2

def mixedQuad {ι : Type*} [Fintype ι] (a : ι → ℝ) (g : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  ∑ i, a i * g.1 i * g.2 i

/-- The scalar paths have exactly one double-angle harmonic. -/
theorem rotate_halfQuad {ι : Type*} [Fintype ι] (a : ι → ℝ) (g : (ι → ℝ) × (ι → ℝ)) (t : ℝ) :
    halfQuad a (rotatePair t g).1 =
      (halfQuad a g.1 + halfQuad a g.2)/2 +
      (diffQuad a g*cos (2*t)+mixedQuad a g*sin (2*t))/2 := by
  rw [Real.cos_two_mul, Real.sin_two_mul]
  simp only [halfQuad, diffQuad, mixedQuad, rotatePair, ← Finset.sum_sub_distrib, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  nlinarith [congrArg (fun z : ℝ => a i * g.2 i^2 * z) (Real.sin_sq_add_cos_sq t)]

theorem mixed_eq_rotated_diff {ι : Type*} [Fintype ι] (a : ι → ℝ) (g : (ι → ℝ) × (ι → ℝ)) :
    mixedQuad a g = diffQuad a (rotatePair (π/4) g) := by
  simp only [diffQuad, mixedQuad, halfQuad, rotatePair, ← Finset.sum_sub_distrib,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Finset.sum_congr rfl
  intro i _
  nlinarith [congrArg (fun z : ℝ => a i*g.1 i*g.2 i*z) (Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)))]

theorem halfQuad_memLp {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    MemLp (halfQuad a) 2 (white ι) := by
  let X := fun (i : ι) (g : ι → ℝ) => (a i/2)*(g i)^2
  have hi (i : ι) : MemLp (X i) 2 (white ι) :=
    (RadialMoments.squareGaussian_memLp.const_mul (a i/2)).comp_measurePreserving
      (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i)
  convert! memLp_finsetSum Finset.univ (fun i _ => hi i) using 1

/-- The variance is half the squared Frobenius norm in an eigenbasis. -/
theorem variance_halfQuad {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    variance (halfQuad a) (white ι) = (∑ i, (a i)^2)/2 := by
  have h := variance_sum_pi (Ω := fun _ : ι => ℝ) (μ := fun _ => gaussianReal 0 1)
    (X := fun i (x : ℝ) => (a i/2)*x^2)
    (fun i => RadialMoments.squareGaussian_memLp.const_mul (a i/2))
  have hs : (∑ i, fun ω : ι → ℝ => (a i/2)*(ω i)^2) = halfQuad a := by
    ext w
    simp [halfQuad]
  rw [hs] at h
  rw [h, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance_const_mul, show variance (fun x : ℝ => x^2) (gaussianReal 0 1) = 2 from
    RadialMoments.squareVariance_eq_two]
  ring

/-- For independent copies the squared difference has mean twice the variance. -/
theorem diff_second {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Integrable (fun g => (diffQuad a g)^2) ((white ι).prod (white ι)) ∧
    (∫ g, (diffQuad a g)^2 ∂(white ι).prod (white ι)) = ∑ i, (a i)^2 := by
  let μ := white ι
  let q := halfQuad a
  have hq : MemLp q 2 μ := halfQuad_memLp a
  have h₁ : Integrable q μ := hq.integrable one_le_two
  have h₂ : Integrable (fun g => q g ^ 2) μ := hq.integrable_sq
  have hL := h₂.comp_fst (ν := μ)
  have hR := h₂.comp_snd (μ := μ)
  have hP := h₁.mul_prod h₁
  have hEq (g : (ι → ℝ) × (ι → ℝ)) : diffQuad a g ^ 2 =
      q g.1^2 + q g.2^2 - 2*(q g.1*q g.2) := by dsimp [diffQuad, q]; ring
  simp_rw [hEq]
  refine ⟨(hL.add hR).sub (hP.const_mul 2), ?_⟩
  rw [integral_sub (f := fun g => q g.1^2 + q g.2^2) (hL.add hR) (hP.const_mul 2),
    integral_add hL hR, integral_const_mul, integral_prod_mul, integral_fun_fst (fun g => q g^2), integral_fun_snd (fun g => q g^2)]
  have hv := variance_eq_sub hq
  change variance q μ = (∫ g, q g^2 ∂μ) - (∫ g, q g ∂μ)^2 at hv
  have hv' := variance_halfQuad a
  change variance q μ = _ at hv'
  simp
  nlinarith

/-- The squared maximum angular speed has mean twice the Frobenius energy. -/
theorem speed_second {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    let μ := (white ι).prod (white ι)
    let R2 := fun g => (diffQuad a g)^2 + (mixedQuad a g)^2
    Integrable R2 μ ∧ (∫ g, R2 g ∂μ) = 2 * ∑ i, (a i)^2 := by
  obtain ⟨h1,hE⟩ := diff_second a
  have hp := rotatePair_preserves (ι := ι) (π/4)
  have h2 : Integrable (fun g => (mixedQuad a g)^2) ((white ι).prod (white ι)) := by
    convert! hp.integrable_comp_of_integrable h1 using 1
    ext g
    exact congrArg (fun x : ℝ => x^2) (mixed_eq_rotated_diff a g)
  have hE' : (∫ g, (mixedQuad a g)^2 ∂(white ι).prod (white ι)) = ∑ i, (a i)^2 := by
    simp_rw [mixed_eq_rotated_diff]
    exact (integral_map hp.measurable.aemeasurable
      (by rw [hp.map_eq]; exact h1.aestronglyMeasurable)).symm.trans (by rw [hp.map_eq, hE])
  refine ⟨h1.add h2, ?_⟩
  dsimp only
  rw [integral_add h1 h2, hE, hE']
  ring

end
end MuonOutlier.QuadraticSmallBall

